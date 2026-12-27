import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s17646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214730806) (lf 57349) (lf 57349)) (node (lf 1564735) (lf 1098993765584617484) (lf 1564735) (lf 1564735)) (lf 66528037642341) (lf 3342691)) (node (node (lf 5033517067) (lf 981896874993287244) (lf 5033517067) (lf 5033517067)) (node (lf 1044945627757707400) (lf 7748515307749944885286) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16712130791) (lf 918841536568459288)) (node (node (lf 31337759285257) (lf 1004418177570586674) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734814781461) (lf 891820485607211076) (lf 46734814781461) (lf 46734814781461)) (lf 17249018081) (lf 123158389325888)) (node (node (lf 417827) (lf 9127149576) (lf 417827) (lf 417827)) (lf 794719) (lf 3506487) (lf 83567179055128))) (node (node (node (lf 1597579) (lf 119860189937736) (lf 1597579) (lf 1597579)) (node (lf 1630403) (lf 81371108671508) (lf 1630403) (lf 1630403)) (lf 62129722712141) (lf 3178869)) (node (node (lf 5301985295) (lf 9127583752) (lf 5301985295) (lf 5301985295)) (node (lf 8634058124478159274122) (lf 1044942872669356074) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712114409) (lf 113262784528412)) (node (node (lf 6107389979) (lf 13288333382) (lf 6107389979) (lf 6107389979)) (node (lf 15101255881) (lf 127556637229126) (lf 15101255881) (lf 15101255881)) (lf 3326221) (lf 1008919579315667022)) (node (node (lf 15503646887) (lf 108860778528776) (lf 15503646887) (lf 15503646887)) (lf 876647) (lf 3260741) (lf 524316))) (node (node (node (lf 13221666949) (lf 100059853570102) (lf 13221666949) (lf 13221666949)) (node (lf 1026932878448541828) (lf 909824986230177828) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7852679251) (lf 3441023)) (node (node (lf 12013723795) (lf 1826828) (lf 12013723795) (lf 12013723795)) (node (lf 120960038027460) (lf 8560199075189475590194) (lf 120960038027460) (lf 120960038027460)) (lf 2105589) (lf 117660831105070)) (node (node (lf 188431) (lf 1564780) (lf 188431) (lf 188431)) (node (lf 67626206978123) (lf 14764834908) (lf 67626206978123) (lf 67626206978123)) (lf 3391773) (lf 83564762955792)) (node (node (lf 11289668611578869858322) (lf 945837291111350284) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 8929278100447367282850) (lf 3539279) (lf 1117002666804314140))) (node (node (node (lf 13745036271623) (lf 112155823800384) (lf 13745036271623) (lf 13745036271623)) (node (lf 7896134315035445444742) (lf 14093533220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66528306159701) (lf 13086703632)) (node (node (lf 10201768082) (lf 1826852) (lf 10201768082) (lf 10201768082)) (node (lf 47834460741651) (lf 1098987168514752568) (lf 47834460741651) (lf 47834460741651)) (lf 2056415) (lf 900827140072210486)) (node (node (lf 2214830105) (lf 666607515399782408) (lf 2214830105) (lf 2214830105)) (lf 53332555817037) (lf 3211559) (lf 918834384642424848)) (node (node (lf 1107989974220161174) (lf 13153894412) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7047274567) (lf 3244381) (lf 16643981358)))) (node (node (node (node (lf 155655) (lf 16643981370) (lf 155655) (lf 155655)) (node (lf 516143) (lf 1099005860212703244) (lf 516143) (lf 516143)) (lf 13282196222757368004680) (lf 3342697)) (node (node (lf 15944059559947) (lf 981902372551442516) (lf 15944059559947) (lf 15944059559947)) (node (lf 50033081278475) (lf 8117459196424061763622) (lf 50033081278475) (lf 50033081278475)) (lf 16577781943) (lf 1008913529116033048)) (node (node (lf 84122774184073) (lf 115461539381304) (lf 84122774184073) (lf 84122774184073)) (node (lf 64327672045589) (lf 909834884116725828) (lf 64327672045589) (lf 64327672045589)) (lf 3219847) (lf 963880284506996808)) (node (node (lf 160535408844834) (lf 891787497708126216) (lf 160535408844834) (lf 160535408844834)) (lf 1843423) (lf 3391803) (lf 112160387203096))) (node (node (node (lf 872488965) (lf 123158993305676) (lf 872488965) (lf 872488965)) (node (lf 46734412161093) (lf 115458653700116) (lf 46734412161093) (lf 46734412161093)) (lf 1639370194860933196) (lf 3252619)) (node (node (lf 18143082815497) (lf 105013292728332) (lf 18143082815497) (lf 18143082815497)) (node (lf 42336231399437) (lf 1044943972181000234) (lf 42336231399437) (lf 42336231399437)) (lf 8255332443) (lf 123156241842204)) (node (node (lf 15944730714125) (lf 13557555274) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430052505) (lf 115462277578826) (lf 14430052505) (lf 14430052505)) (lf 3490065) (lf 123158389325908)) (node (node (lf 15637733513) (lf 111059801817096) (lf 15637733513) (lf 15637733513)) (lf 106994141370981130044981282) (lf 3211591) (lf 14630469660))) (node (node (node (lf 2617319431) (lf 9150485880549023481910) (lf 2617319431) (lf 2617319431)) (node (lf 98530627489893313900199942) (lf 458788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8255332403) (lf 13086515216)) (node (node (lf 14161436819) (lf 134153237331980) (lf 14161436819) (lf 14161436819)) (node (lf 12322920488879339913230) (lf 11946262578) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1056891) (lf 136352529055790)) (node (node (lf 1319063) (lf 16375513183) (lf 1319063) (lf 1319063)) (node (lf 121510733439179) (lf 16375513196) (lf 121510733439179) (lf 121510733439179)) (lf 3359007) (lf 229392)) (node (node (lf 1089971177395601554) (lf 107756703219724) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7047258181) (lf 3342675) (lf 1008918473160097820))) (node (node (node (lf 40133852209157) (lf 136347495596096) (lf 40133852209157) (lf 40133852209157)) (node (lf 1646665) (lf 16375513124) (lf 1646665) (lf 1646665)) (lf 1675405039932047444) (lf 13086916624)) (node (node (lf 1237015) (lf 12819152934) (lf 1237015) (lf 1237015)) (node (lf 102158438002440724053245970) (lf 15570108472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023615) (lf 963877534855512118)) (node (node (lf 2214797329) (lf 747672307484622856) (lf 2214797329) (lf 2214797329)) (lf 51133398229021) (lf 3326247) (lf 109955995140112)) (node (node (lf 66524816023607) (lf 107759387836428) (lf 66524816023607) (lf 66524816023607)) (lf 16040927463) (lf 3375457) (lf 109955995140142)))) (node (node (node (node (lf 1138821) (lf 688192) (lf 1138821) (lf 1138821)) (node (lf 1441222253865320480) (lf 945837291111481364) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1117020816129425608) (lf 3342701)) (node (node (lf 42332338626565) (lf 1564767) (lf 42332338626565) (lf 42332338626565)) (node (lf 99740291233317385788735498) (lf 9002956955159259398182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 70926621024313) (lf 1335324)) (node (node (lf 10268876937) (lf 13154902084) (lf 10268876937) (lf 10268876937)) (node (lf 1761367) (lf 13154222148) (lf 1761367) (lf 1761367)) (lf 3350935) (lf 963882483530252364)) (node (node (lf 1368103) (lf 1098953083654176776) (lf 1368103) (lf 1368103)) (lf 1843297) (lf 3440961) (lf 10201464856))) (node (node (node (lf 1409392645) (lf 14630469716) (lf 1409392645) (lf 1409392645)) (node (lf 97926681115943859833552900) (lf 134150351650836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449927727) (lf 3506553)) (node (node (lf 3422724115) (lf 12818251788) (lf 3422724115) (lf 3422724115)) (node (lf 59929625468997) (lf 16375513130) (lf 59929625468997) (lf 59929625468997)) (lf 2056435) (lf 1335342)) (node (node (lf 10478164980977407000588) (lf 14093639762) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711950489) (lf 134153975529546) (lf 16711950489) (lf 16711950489)) (lf 3277077) (lf 1008923977362178134)) (node (node (lf 58827831894059) (lf 9127690248) (lf 58827831894059) (lf 58827831894059)) (lf 1876163) (lf 3162443) (lf 109955995140124))) (node (node (node (lf 10134560903) (lf 5637668922) (lf 10134560903) (lf 10134560903)) (node (lf 118211393167559) (lf 945863679390810148) (lf 118211393167559) (lf 118211393167559)) (lf 16443662547) (lf 117660831105059)) (node (node (lf 46731190542357) (lf 14966489108) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071978770998051014) (lf 945863679390810168) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 115457138689183988937637950) (lf 1335360)) (node (node (lf 1269911) (lf 74769206706184) (lf 1269911) (lf 1269911)) (lf 121510733373595) (lf 3522847) (lf 524304)) (node (node (lf 31339772796967) (lf 344076) (lf 31339772796967) (lf 31339772796967)) (lf 7315693605) (lf 3424599) (lf 136347495596060))) (node (node (node (lf 9740205143286557491204) (lf 8043699260418551283784) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 57729259970569) (lf 1099005860212703268) (lf 57729259970569) (lf 57729259970569)) (lf 2023543) (lf 13087146000)) (node (node (lf 5838921751) (lf 12818251818) (lf 5838921751) (lf 5838921751)) (node (lf 981902380672499858) (lf 1098993765584617528) (lf 981902380672499858) (lf 981902380672499858)) (lf 8658034801) (lf 1116999922186387510)) (node (node (lf 6509830161) (lf 945830694041714696) (lf 6509830161) (lf 6509830161)) (lf 51132995575837) (lf 3359023) (lf 109956800512016)) (node (node (lf 1405189058732695606) (lf 13556596748) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 16040911047) (lf 3490145) (lf 112157702848558)))) (node (node (node (node (lf 1138823) (lf 917568) (lf 1138823) (lf 1138823)) (node (lf 581699) (lf 9002758786880050085908) (lf 581699) (lf 581699)) (lf 7315742763) (lf 3457393)) (node (node (lf 9887797112474035109892) (lf 860285394489851912) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8634058124478226456770) (lf 120952453529642) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16712130805) (lf 109964249595932)) (node (node (lf 3959660571) (lf 122608700719172) (lf 3959660571) (lf 3959660571)) (node (lf 16577650887) (lf 1044942872938086468) (lf 16577650887) (lf 16577650887)) (lf 3211529) (lf 1117004870861127756)) (node (node (lf 10847144912193109418018) (lf 7748515291257270468616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 12987084341976450695200) (lf 3547567) (lf 1008889885857677336))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (node (lf 125907840311429) (lf 11140382756) (lf 125907840311429) (lf 125907840311429)) (lf 131407344877774) (lf 3416479)) (node (node (lf 10134659219) (lf 122608834625548) (lf 10134659219) (lf 10134659219)) (node (lf 121509793849541) (lf 7453376416366379712562) (lf 121509793849541) (lf 121509793849541)) (lf 16846250203) (lf 109964249595950)) (node (node (lf 270351) (lf 14967079004) (lf 270351) (lf 270351)) (node (lf 136354475983000) (lf 127557442535506) (lf 136354475983000) (lf 136354475983000)) (lf 3424537) (lf 1117012567442522202)) (node (node (lf 11142328850567594852390) (lf 81366276538380) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1892515) (lf 3408207) (lf 927851479636181020))) (node (node (node (lf 11208417415) (lf 1117002666804314170) (lf 11208417415) (lf 11208417415)) (node (lf 127008023109831) (lf 13288128548) (lf 127008023109831) (lf 127008023109831)) (lf 16846315731) (lf 13086605328)) (node (node (lf 10182981046450943836164) (lf 12818251812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8781650092016033906830) (lf 1098986069003108408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105567) (lf 15033983072)) (node (node (lf 1826967) (lf 9126903816) (lf 1826967) (lf 1826967)) (lf 9224371956933029609626) (lf 3260709) (lf 15033171984)) (node (node (lf 93696104730989123407757334) (lf 120952453529612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443580645) (lf 3359067) (lf 524334))) (node (node (node (lf 900803497552822404) (lf 9150548940839411433544) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15638012101) (lf 97867675353126) (lf 15638012101) (lf 15638012101)) (lf 8121147447) (lf 878301993096364056)) (node (node (lf 12282159239) (lf 1004410480989077554) (lf 12282159239) (lf 12282159239)) (node (lf 51132995625029) (lf 7453376426261984362564) (lf 51132995625029) (lf 51132995625029)) (lf 8657969217) (lf 112163272884288)) (node (node (lf 1335331) (lf 7748380183268449107976) (lf 1335331) (lf 1335331)) (lf 15101305051) (lf 3522863) (lf 83567178907672)) (node (node (lf 67623924949019) (lf 14764703756) (lf 67623924949019) (lf 67623924949019)) (lf 15503777959) (lf 3195235) (lf 113261912113206))))) (node (node (node (node (node (lf 155653) (lf 136351656640566) (lf 155653) (lf 155653)) (node (lf 532543) (lf 1044956066809085964) (lf 532543) (lf 532543)) (lf 66528037642313) (lf 3178857)) (node (node (lf 13624270987) (lf 1008918473160163404) (lf 13624270987) (lf 13624270987)) (node (lf 1663051) (lf 9002893904764476096550) (lf 1663051) (lf 1663051)) (lf 16712130775) (lf 927848735823216664)) (node (node (lf 31338296188937) (lf 108864469516344) (lf 31338296188937) (lf 31338296188937)) (node (lf 64327135158293) (lf 111063828348996) (lf 64327135158293) (lf 64327135158293)) (lf 3162371) (lf 13087146048)) (node (node (lf 1368227) (lf 1044909887320309768) (lf 1368227) (lf 1368227)) (lf 778331) (lf 3211577) (lf 100065759117336))) (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (node (lf 1663171) (lf 107762072190996) (lf 1663171) (lf 1663171)) (lf 62129722662989) (lf 3277173)) (node (node (lf 13892706443) (lf 14966390792) (lf 13892706443) (lf 13892706443)) (node (lf 1679437) (lf 1098986069003108394) (lf 1679437) (lf 1679437)) (lf 17249018089) (lf 13086916636)) (node (node (lf 14698111123) (lf 14966898758) (lf 14698111123) (lf 14698111123)) (node (lf 16711950551) (lf 13288439878) (lf 16711950551) (lf 16711950551)) (lf 3375377) (lf 113262784806990)) (node (node (lf 1035927981061849222) (lf 7748524298456525225992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 942183) (lf 3293509) (lf 13422362652))) (node (node (node (lf 107762072748165) (lf 900819985864589366) (lf 107762072748165) (lf 107762072748165)) (node (lf 47834058006599) (lf 11945787428) (lf 47834058006599) (lf 47834058006599)) (lf 7852679219) (lf 3473791)) (node (node (lf 14161207443) (lf 115461539381260) (lf 14161207443) (lf 14161207443)) (node (lf 14765629636) (lf 115460666966066) (lf 14765629636) (lf 14765629636)) (lf 2105565) (lf 119859854393390)) (node (node (lf 778263) (lf 884831) (lf 778263) (lf 778263)) (node (lf 51133398212635) (lf 134155183489116) (lf 51133398212635) (lf 51133398212635)) (lf 3473693) (lf 10200743952)) (node (node (lf 11289920813158002606098) (lf 990873288056143884) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1876069) (lf 3162451) (lf 112155823800348))) (node (node (node (lf 40133852209159) (lf 112157702848576) (lf 40133852209159) (lf 40133852209159)) (node (lf 8486430125394151096454) (lf 14764703780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1675405039932162148) (lf 13086752784)) (node (node (lf 83572884127876) (lf 115461539381284) (lf 83572884127876) (lf 83572884127876)) (node (lf 63228026200147) (lf 13556596792) (lf 63228026200147) (lf 63228026200147)) (lf 2056383) (lf 918841538581725238)) (node (node (lf 2214830097) (lf 81372987424776) (lf 2214830097) (lf 2214830097)) (lf 53332555816989) (lf 3227943) (lf 4295442448)) (node (node (lf 1107989974220062870) (lf 945863679390810124) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047274535) (lf 3277149) (lf 100059853537326)))) (node (node (node (node (lf 155659) (lf 13422362688) (lf 155659) (lf 155659)) (node (lf 1564855) (lf 81367618846740) (lf 1564855) (lf 1564855)) (lf 16712016103) (lf 3178861)) (node (node (lf 42332338626571) (lf 1008926169741606996) (lf 42332338626571) (lf 42332338626571)) (node (lf 99739700883462732043010058) (lf 9002902911963730853926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577650871) (lf 107212585173016)) (node (node (lf 10268893333) (lf 12818677816) (lf 10268893333) (lf 10268893333)) (node (lf 64327135043605) (lf 115461874925636) (lf 64327135043605) (lf 64327135043605)) (lf 3285391) (lf 1008916280780783688)) (node (node (lf 1315106069256880132) (lf 9127264264) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1827035) (lf 3350935) (lf 113259898847256))) (node (node (node (lf 1409359877) (lf 13691125836) (lf 1409359877) (lf 1409359877)) (node (lf 46734143692805) (lf 120956211920916) (lf 46734143692805) (lf 46734143692805)) (lf 1957999) (lf 3375481)) (node (node (lf 1224996691971784716) (lf 122606686879756) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 59929625469003) (lf 1098987168514752554) (lf 59929625469003) (lf 59929625469003)) (lf 8255332411) (lf 123158389325852)) (node (node (lf 51129237020685) (lf 13556768842) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711868569) (lf 120959835799626) (lf 16711868569) (lf 16711868569)) (lf 3522833) (lf 13087146068)) (node (node (lf 1908873) (lf 115457848393736) (lf 1908873) (lf 1908873)) (lf 1892581) (lf 3260743) (lf 15033171996))) (node (node (node (lf 4764803079) (lf 918834387058524214) (lf 4764803079) (lf 4764803079)) (node (lf 98531217785703672605851654) (lf 120952453529636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7718199347) (lf 13086515228)) (node (node (lf 7748434236364146507923) (lf 105013292859412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131405532717255) (lf 134152364916786) (lf 131405532717255) (lf 131405532717255)) (lf 1056863) (lf 12215148598)) (node (node (lf 1319055) (lf 16376389748) (lf 1319055) (lf 1319055)) (node (lf 138003542139091) (lf 1044956067077619804) (lf 138003542139091) (lf 138003542139091)) (lf 3408159) (lf 4295196688)) (node (node (lf 133052920774802) (lf 294924) (lf 133052920774802) (lf 133052920774802)) (lf 7047258149) (lf 3391829) (lf 1008919572671741980))) (node (node (node (lf 40133852274697) (lf 123152819290176) (lf 40133852274697) (lf 40133852274697)) (node (lf 57729259987013) (lf 990907372917112868) (lf 57729259987013) (lf 57729259987013)) (lf 16712114419) (lf 117660831105040)) (node (node (lf 3691192343) (lf 11140849702) (lf 3691192343) (lf 3691192343)) (node (lf 102158438020455122562727954) (lf 884792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1958111) (lf 981891933365026870)) (node (node (lf 4362346521) (lf 882780298319003656) (lf 4362346521) (lf 4362346521)) (lf 53332555767885) (lf 3162411) (lf 5637668880)) (node (node (lf 66524279136281) (lf 1098986069003108364) (lf 66524279136281) (lf 66524279136281)) (lf 16577798375) (lf 3408225) (lf 112155286831150)))) (node (node (node (node (lf 1204357) (lf 14362001472) (lf 1204357) (lf 1204357)) (node (lf 11806492703664705568800) (lf 990873288056274964) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7449976939) (lf 3285391)) (node (node (lf 42333143965709) (lf 105012487356424) (lf 42333143965709) (lf 42333143965709)) (node (lf 120410416455883) (lf 9003056034351061729318) (lf 120410416455883) (lf 120410416455883)) (lf 13872528070710259515496) (lf 107214597963804)) (node (node (lf 10805780617) (lf 13154115652) (lf 10805780617) (lf 10805780617)) (node (lf 12618104422856248672278) (lf 134153572876356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3482023) (lf 981896882039767116)) (node (node (lf 30239724199943) (lf 7305793433487435923464) (lf 30239724199943) (lf 30239724199943)) (lf 1585337444088922204) (lf 3473729) (lf 136349643374616))) (node (node (node (lf 2483134469) (lf 15033172052) (lf 2483134469) (lf 2483134469)) (node (lf 125907840344261) (lf 8560235087493820203028) (lf 125907840344261) (lf 125907840344261)) (lf 7449731119) (lf 3539321)) (node (node (lf 5570207763) (lf 107764957872140) (lf 5570207763) (lf 5570207763)) (node (lf 51132458639373) (lf 1099005860212703274) (lf 51132458639373) (lf 51132458639373)) (lf 2056427) (lf 107214597963822)) (node (node (lf 10478164982626875768844) (lf 14966997074) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16711753881) (lf 8117513259410799607882) (lf 16711753881) (lf 16711753881)) (lf 3293461) (lf 117660831318102)) (node (node (lf 10994736874783047434250) (lf 134149546344456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1925351) (lf 3244363) (lf 5637668892))) (node (node (node (lf 13355786375) (lf 123151745286202) (lf 13355786375) (lf 13355786375)) (node (lf 127007486189767) (lf 990899676335603748) (lf 127007486189767) (lf 127007486189767)) (lf 16443662515) (lf 119859854393379)) (node (node (lf 10182728842672787832836) (lf 1004418175557320724) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 999912930287337614) (lf 990899676335603768) (lf 999912930287337614) (lf 999912930287337614)) (lf 2105595) (lf 548928)) (node (node (lf 1269903) (lf 882780298318807048) (lf 1269903) (lf 1269903)) (lf 120410684874907) (lf 3178789) (lf 13422362640)) (node (node (lf 31339772698647) (lf 11945787404) (lf 31339772698647) (lf 31339772698647)) (lf 7852564549) (lf 3473751) (lf 1008923970718318620))) (node (node (node (lf 10268778631) (lf 8265060189303468556360) (lf 10268778631) (lf 10268778631)) (node (lf 13490512069) (lf 134148204101668) (lf 13490512069) (lf 13490512069)) (lf 8121147507) (lf 136352529055760)) (node (node (lf 12282175639) (lf 1564714) (lf 12282175639) (lf 12282175639)) (node (lf 1089988771729391762) (lf 120953527566392) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8658034785) (lf 109964249595962)) (node (node (lf 6510092321) (lf 1044909887320260616) (lf 6510092321) (lf 6510092321)) (lf 12839366271999406669900) (lf 3440943) (lf 1117002666804314128)) (node (node (lf 1405189058262908952) (lf 990902974870536204) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 16040911015) (lf 3514795) (lf 12214337590)))) (node (node (node (node (lf 1204359) (lf 16643981376) (lf 1204359) (lf 1204359)) (node (lf 614467) (lf 81367618895892) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3482023)) (node (node (lf 1171471) (lf 105012487716872) (lf 1171471) (lf 1171471)) (node (lf 8043708269824413548682) (lf 134148203675690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130793) (lf 112161125400604)) (node (node (lf 6107144219) (lf 1098986074036666436) (lf 6107144219) (lf 6107144219)) (node (lf 14430036119) (lf 111063962566726) (lf 14430036119) (lf 14430036119)) (lf 3293449) (lf 113262784577614)) (node (node (lf 10847144907794593103878) (lf 8117450172732132589576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1585337444088922144) (lf 3178821) (lf 918817892505059352))) (node (node (node (lf 4630814725) (lf 15033303136) (lf 4630814725) (lf 4630814725)) (node (lf 1026932878649893058) (lf 107756703268900) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1657395039200723052) (lf 3359103)) (node (node (lf 10403094675) (lf 111063492804620) (lf 10403094675) (lf 10403094675)) (node (lf 120960038027460) (lf 108863597101106) (lf 120960038027460) (lf 120960038027460)) (lf 16846332125) (lf 112163272884270)) (node (node (lf 778273) (lf 15570821224) (lf 778273) (lf 778273)) (node (lf 136353804779672) (lf 14093746258) (lf 136353804779672) (lf 136353804779672)) (lf 3490073) (lf 123158389456992)) (node (node (lf 11142328850567594852366) (lf 81367618715660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990891) (lf 3440975) (lf 109956800512028))) (node (node (node (lf 13355901063) (lf 918844280247222336) (lf 13355901063) (lf 13355901063)) (node (lf 118211393151111) (lf 1044943972181000228) (lf 118211393151111) (lf 118211393151111)) (lf 16846315699) (lf 1335312)) (node (node (lf 10182981046451145187332) (lf 108864469516324) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1728595) (lf 13288128568) (lf 1728595) (lf 1728595)) (lf 2105535) (lf 1335408)) (node (node (lf 1564815) (lf 1044909887320064008) (lf 1564815) (lf 1564815)) (lf 9224371956382669815962) (lf 3309861) (lf 16643981328)) (node (node (lf 135801968418983) (lf 134148203675660) (lf 135801968418983) (lf 135801968418983)) (lf 15638241477) (lf 3391835) (lf 13690830894))) (node (node (node (lf 2885787659) (lf 9150566955237920948296) (lf 2885787659) (lf 2885787659)) (node (lf 13490495625) (lf 11140530214) (lf 13490495625) (lf 13490495625)) (lf 7986798679) (lf 107212584779800)) (node (node (lf 14429905047) (lf 12819251250) (lf 14429905047) (lf 14429905047)) (node (lf 64327672045651) (lf 108864805060676) (lf 64327672045651) (lf 64327672045651)) (lf 8657838145) (lf 113260637044800)) (node (node (lf 303139) (lf 9002758780282980319240) (lf 303139) (lf 303139)) (lf 14832853197) (lf 3162419) (lf 900803493189877784)) (node (node (lf 67623924883483) (lf 15570108428) (lf 67623924883483) (lf 67623924883483)) (lf 1908841) (lf 3228003) (lf 12214501430))))) (node (node (node (node (node (lf 286725) (lf 524346) (lf 286725) (lf 286725)) (node (lf 516155) (lf 120953527566348) (lf 516155) (lf 516155)) (lf 13282196226605860044900) (lf 3211625)) (node (node (lf 13624369291) (lf 1117004865827668044) (lf 13624369291) (lf 13624369291)) (node (lf 50033081294923) (lf 108862791794726) (lf 50033081294923) (lf 50033081294923)) (lf 16712130743) (lf 963859940656201752)) (node (node (lf 10330428900450345598996) (lf 1564728) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 64327672045637) (lf 7748542345840383574084) (lf 64327672045637) (lf 64327672045637)) (lf 3187075) (lf 136352529055808)) (node (node (lf 1466531) (lf 97865662087176) (lf 1466531) (lf 1466531)) (lf 778327) (lf 3277113) (lf 10201071640))) (node (node (node (lf 7158066364012550996100) (lf 113263388508236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1728707) (lf 108861583835156) (lf 1728707) (lf 1728707)) (lf 1639371844329750628) (lf 3309941)) (node (node (lf 13892706439) (lf 105012488142856) (lf 13892706439) (lf 13892706439)) (node (lf 51132458688581) (lf 13288128554) (lf 51132458688581) (lf 51132458688581)) (lf 1153058410315284712) (lf 117660831105052)) (node (node (lf 14698111115) (lf 1004418178912763974) (lf 14698111115) (lf 14698111115)) (node (lf 15101255833) (lf 134153707094086) (lf 15101255833) (lf 15101255833)) (lf 3440913) (lf 117660831105108)) (node (node (lf 1368201) (lf 891787500258377736) (lf 1368201) (lf 1368201)) (lf 942187) (lf 3342661) (lf 13690830876))) (node (node (node (lf 1105927) (lf 918834384642506806) (lf 1105927) (lf 1105927)) (node (lf 56630687899719) (lf 990889780730806308) (lf 56630687899719) (lf 56630687899719)) (lf 7986896947) (lf 3506559)) (node (node (lf 12013756563) (lf 120959097602060) (lf 12013756563) (lf 12013756563)) (node (lf 1695823) (lf 120958225186866) (lf 1695823) (lf 1695823)) (lf 2007261) (lf 123158389325870)) (node (node (lf 86441664369572614215221262) (lf 1826924) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 104576584825608357357961242) (lf 15570141288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490077) (lf 83567178874896)) (node (node (lf 100067571941522) (lf 1098959680723648524) (lf 100067571941522) (lf 100067571941522)) (lf 7315726437) (lf 3227987) (lf 963882476215304220))) (node (node (node (lf 13745036271621) (lf 1117004865827602496) (lf 13745036271621) (lf 13745036271621)) (node (lf 8486466154191170060422) (lf 15570108452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13724918087124272316500) (lf 109964249595920)) (node (node (lf 10000416900) (lf 12818677796) (lf 10000416900) (lf 10000416900)) (node (lf 63227757748243) (lf 14093533240) (lf 63227757748243) (lf 63227757748243)) (lf 2023663) (lf 927848737836482614)) (node (node (lf 4362346525) (lf 666607518889443336) (lf 4362346525) (lf 4362346525)) (lf 51133398294605) (lf 3260711) (lf 109955995090960)) (node (node (lf 9076653868811560468630) (lf 990899676335603724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986798631) (lf 3342685) (lf 918834384642424878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1441187619047669792) (lf 882786895388770324) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16712016101) (lf 3195245)) (node (node (lf 42333143932939) (lf 1117015860944044116) (lf 42333143932939) (lf 42333143932939)) (node (lf 99740291179273090748661770) (lf 127554489745446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2039929) (lf 1116999920173121560)) (node (node (lf 10268893321) (lf 134153237332024) (lf 10268893321) (lf 10268893321)) (node (lf 12544200348022960848916) (lf 120959433146436) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3293443) (lf 109964249923656)) (node (node (lf 1315106069256880132) (lf 945830694041878536) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1827031) (lf 3375425) (lf 10201235480))) (node (node (node (lf 2483101701) (lf 136353133035596) (lf 2483101701) (lf 2483101701)) (node (lf 97926681079912863791333380) (lf 127553281785876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211023) (lf 3424633)) (node (node (lf 1224996691971784712) (lf 12818137100) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 51132458688525) (lf 15570108458) (lf 51132458688525) (lf 51132458688525)) (lf 8255266875) (lf 13087146012)) (node (node (lf 10478164982626875818004) (lf 14966931530) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711950537) (lf 127556905664586) (lf 16711950537) (lf 16711950537)) (lf 3391763) (lf 136352529055828)) (node (node (lf 15570616456) (lf 120955406614536) (lf 15570616456) (lf 15570616456)) (lf 1925349) (lf 3293511) (lf 16643981340))) (node (node (node (lf 4765048839) (lf 109955995140154) (lf 4765048839) (lf 4765048839)) (node (lf 98531217821732469624815622) (lf 891820483057057828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577896691) (lf 13086752803)) (node (node (lf 1220629) (lf 12819005460) (lf 1220629) (lf 1220629)) (node (lf 113813078204559) (lf 891820483057057848) (lf 113813078204559) (lf 113813078204559)) (lf 1007735) (lf 1335354)) (node (node (lf 1564833) (lf 1099000918718709842) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 1099005860212736104) (lf 121510733439131) (lf 121510733439131)) (lf 3473695) (lf 123151744991248)) (node (node (lf 1089971177395601554) (lf 120952453365772) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7852630117) (lf 3424597) (lf 119852807913500))) (node (node (node (lf 9739988966106397196292) (lf 136347495825472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 40136939708425) (lf 120953527566372) (lf 40136939708425) (lf 40136939708425)) (lf 16712114405) (lf 119859854393360)) (node (node (lf 5838675991) (lf 14966636582) (lf 5838675991) (lf 5838675991)) (node (lf 102158438020456222074355730) (lf 16375513144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1958079) (lf 1008913531129298998)) (node (node (lf 6509830169) (lf 891787497707962376) (lf 6509830169) (lf 6509830169)) (lf 53332555767837) (lf 3244331) (lf 123151745286160)) (node (node (lf 66524816023577) (lf 13288128524) (lf 66524816023577) (lf 66524816023577)) (lf 15638257863) (lf 3440993) (lf 123151745286190)))) (node (node (node (node (lf 1335429) (lf 14630469696) (lf 1335429) (lf 1335429)) (node (lf 1597507) (lf 7231871355800711905300) (lf 1597507) (lf 1597507)) (lf 8255283307) (lf 3375473)) (node (node (lf 9887580933094851559428) (lf 105012487553032) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 113813212455051) (lf 111055640920106) (lf 113813212455051) (lf 113813212455051)) (lf 13872528070710259515448) (lf 10939269148)) (node (node (lf 720660063086346376) (lf 14966882372) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12618104422856248573974) (lf 8560280149878373056580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3383707) (lf 1008918479804039244)) (node (node (lf 56628540137479) (lf 7453367386077380771848) (lf 56628540137479) (lf 56628540137479)) (lf 1585320401457348640) (lf 3506497) (lf 819738699360550936))) (node (node (node (lf 4630618117) (lf 917588) (lf 4630618117) (lf 4630618117)) (node (lf 112713432342661) (lf 882796790993436708) (lf 112713432342661) (lf 112713432342661)) (lf 16040943823) (lf 3187075)) (node (node (lf 5570453523) (lf 122608700391436) (lf 5570453523) (lf 5570453523)) (node (lf 59928551661581) (lf 11945836594) (lf 59928551661581) (lf 59928551661581)) (lf 2056411) (lf 13086703662)) (node (node (lf 270363) (lf 14765514844) (lf 270363) (lf 270363)) (node (lf 136354475983048) (lf 990902975944425546) (lf 136354475983048) (lf 136354475983048)) (lf 3326229) (lf 1008926176385433690)) (node (node (lf 10994736881380117200906) (lf 1044909887589253128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1990887) (lf 3342667) (lf 123151745286172))) (node (node (node (lf 11208351879) (lf 7516717114) (lf 11208351879) (lf 11208351879)) (node (lf 127008023060679) (lf 1044942872669356068) (lf 127008023060679) (lf 127008023060679)) (lf 16577880275) (lf 107212584452112)) (node (node (lf 10182981046451145187346) (lf 105013293449236) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1071978770998050958) (lf 1044942872669356088) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2105591) (lf 13691543628)) (node (node (lf 1237135) (lf 891787497707765768) (lf 1237135) (lf 1237135)) (lf 9224371956933029675210) (lf 3195173) (lf 13690830864)) (node (node (lf 65424633258023) (lf 107756703383564) (lf 65424633258023) (lf 65424633258023)) (lf 7852564517) (lf 3490135) (lf 1008926169741606940))) (node (node (node (lf 10268778629) (lf 981894675970031688) (lf 10268778629) (lf 10268778629)) (node (lf 15638012103) (lf 882796790993469478) (lf 15638012103) (lf 15638012103)) (lf 8121147495) (lf 107212584484888)) (node (node (lf 14429659287) (lf 1826858) (lf 14429659287) (lf 14429659287)) (node (lf 1089990970752647314) (lf 1099005860212703288) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034753) (lf 112163272884282)) (node (node (lf 15100813465) (lf 1098953083654012936) (lf 15100813465) (lf 15100813465)) (lf 105180088500219139439820828) (lf 3457327) (lf 112155823800336)) (node (node (lf 1405189058732695576) (lf 111057922768908) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 16577781959) (lf 3539297) (lf 109963377180726)))) (node (node (node (node (lf 1597575) (lf 112163608428616) (lf 1597575) (lf 1597575)) (node (lf 680003) (lf 97866467393556) (lf 680003) (lf 680003)) (lf 16040943819) (lf 3506545)) (node (node (lf 3154255887) (lf 882810539452432392) (lf 3154255887) (lf 3154255887)) (node (lf 8634004080183119200394) (lf 891820483057057834) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 141303956283625) (lf 112163272884252)) (node (node (lf 3959644179) (lf 1099000917779185732) (lf 3959644179) (lf 3959644179)) (node (lf 118211661586583) (lf 115462009143366) (lf 118211661586583) (lf 118211661586583)) (lf 3244301) (lf 963883583041880142)) (node (node (lf 10847144912192639614982) (lf 882780301003620360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15101304993) (lf 3195205) (lf 981868287690965016))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (node (lf 918844288368394372) (lf 108856349114404) (lf 918844288368394372) (lf 918844288368394372)) (lf 1657395039200723048) (lf 3383707)) (node (node (lf 12013707411) (lf 1564684) (lf 12013707411) (lf 12013707411)) (node (lf 13758972100) (lf 8117459203021131530290) (lf 13758972100) (lf 13758972100)) (lf 2056437) (lf 113262784528430)) (node (node (lf 221207) (lf 15570108511) (lf 221207) (lf 221207)) (node (lf 136354475868312) (lf 134154512400466) (lf 136354475868312) (lf 136354475868312)) (lf 3522841) (lf 1117015865977405536)) (node (node (lf 11142328850567594819598) (lf 882786895388639244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1925315) (lf 3457359) (lf 981894675969933340))) (node (node (node (lf 13356032135) (lf 109956800512064) (lf 13356032135) (lf 13356032135)) (node (lf 127007486173319) (lf 1098987168514752548) (lf 127007486173319) (lf 127007486173319)) (lf 16309182643) (lf 1597456)) (node (node (lf 83572884127876) (lf 1564708) (lf 83572884127876) (lf 83572884127876)) (node (lf 50033618231379) (lf 945864778902454328) (lf 50033618231379) (lf 50033618231379)) (lf 2056439) (lf 107214597996598)) (node (node (lf 8191210140627507527822) (lf 74774038544392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1810525) (lf 3326245) (lf 100059853537296)) (node (node (lf 855784546461073558) (lf 891820483057057804) (lf 855784546461073558) (lf 855784546461073558)) (lf 16443547845) (lf 3473755) (lf 688174))) (node (node (node (lf 5033271307) (lf 1117002666804641864) (lf 5033271307) (lf 5033271307)) (node (lf 128106595131529) (lf 7305793449980110340134) (lf 128106595131529) (lf 128106595131529)) (lf 7986667575) (lf 900827138058944536)) (node (node (lf 1253401) (lf 11946156082) (lf 1253401) (lf 1253401)) (node (lf 51132995624981) (lf 7748524331441874059332) (lf 51132995624981) (lf 51132995624981)) (lf 2105593) (lf 13086916672)) (node (node (lf 319523) (lf 882780298319052808) (lf 319523) (lf 319523)) (lf 15101305037) (lf 3195187) (lf 83568521084952)) (node (node (lf 11585104751532957909018) (lf 884748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 66528037642343) (lf 3260771) (lf 117659958689846))))) (node (node (node (node (node (lf 90119) (lf 688186) (lf 90119) (lf 90119)) (node (lf 516151) (lf 127550597431308) (lf 516151) (lf 516151)) (lf 13282160193960349040712) (lf 3309929)) (node (node (lf 111061010333835) (lf 8265123241897275113548) (lf 111061010333835) (lf 111061010333835)) (node (lf 58829979639883) (lf 7748524314949199642662) (lf 58829979639883) (lf 58829979639883)) (lf 16577880247) (lf 963877532842246168)) (node (node (lf 10330428900450345598984) (lf 1826872) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 51132995510293) (lf 8117477227315245695044) (lf 51132995510293) (lf 51132995510293)) (lf 3195139) (lf 109964249694280)) (node (node (lf 160531180961796) (lf 882780298319167496) (lf 160531180961796) (lf 160531180961796)) (lf 778319) (lf 3359035) (lf 109961363914776))) (node (node (node (lf 1089541) (lf 13690896460) (lf 1089541) (lf 1089541)) (node (lf 1613893) (lf 111060607123476) (lf 1613893) (lf 1613893)) (lf 13429734148749317144652) (lf 3342709)) (node (node (lf 113259295359110) (lf 1099000913752653832) (lf 113259295359110) (lf 113259295359110)) (node (lf 59928551710789) (lf 945864778902454314) (lf 59928551710789) (lf 59928551710789)) (lf 2056315) (lf 119859854393372)) (node (node (lf 119857170497674) (lf 1099000917913403462) (lf 119857170497674) (lf 119857170497674)) (node (lf 16711868617) (lf 1044943972449714246) (lf 16711868617) (lf 16711868617)) (lf 3457297) (lf 119859854393428)) (node (node (lf 1908903) (lf 9002902895471056437256) (lf 1908903) (lf 1908903)) (lf 942115) (lf 3162439) (lf 688156))) (node (node (node (lf 1543577607) (lf 100061195796534) (lf 1543577607) (lf 1543577607)) (node (lf 98531217821735768226848834) (lf 108856349229092) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8255332435) (lf 3539327)) (node (node (lf 14161240211) (lf 14966161420) (lf 14161240211) (lf 14161240211)) (node (lf 12322920488879339945998) (lf 127555295051826) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140754267570396) (lf 13087146030)) (node (node (lf 1319067) (lf 16376127604) (lf 1319067) (lf 1319067)) (node (lf 104576584825608357357895706) (lf 134155988795496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522845) (lf 1008889885857349648)) (node (node (lf 133053122240674) (lf 3758391308) (lf 133053122240674) (lf 133053122240674)) (lf 7852597349) (lf 3277139) (lf 981896874993221660))) (node (node (node (lf 40133315338245) (lf 7516880960) (lf 40133315338245) (lf 40133315338245)) (node (lf 8486466157489704943750) (lf 884772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1675403390463279188) (lf 112163272884240)) (node (node (lf 10201768068) (lf 134153237332004) (lf 10201768068) (lf 10201768068)) (node (lf 102158438020456222141603906) (lf 14764703800) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2023647) (lf 107214598209590)) (node (node (lf 6509830173) (lf 9002677715489687502856) (lf 6509830173) (lf 6509830173)) (lf 51133398294557) (lf 3309863) (lf 123151745237008)) (node (node (lf 35737953558553) (lf 1044942872669356044) (lf 35737953558553) (lf 35737953558553)) (lf 6912794663) (lf 3318163) (lf 4295442478)))) (node (node (node (node (lf 1106053) (lf 13825065024) (lf 1106053) (lf 1106053)) (node (lf 11806492703664705568800) (lf 9932406804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16712016073) (lf 3244397)) (node (node (lf 15944059559941) (lf 1117015860944175200) (lf 15944059559941) (lf 15944059559941)) (node (lf 99740291233316286277107722) (lf 11140956198) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 66528306077753) (lf 13086605340)) (node (node (lf 10805780629) (lf 1004411581708681284) (lf 10805780629) (lf 10805780629)) (node (lf 12544308438262509764628) (lf 127556503011396) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3318163) (lf 112163272949836)) (node (node (lf 1315106069256880132) (lf 1044909887320424456) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1827023) (lf 3408193) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 13825114190) (lf 4630585349) (lf 4630585349)) (node (lf 97926681115941660810297348) (lf 9932996628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584210991) (lf 3449251)) (node (node (lf 1204243) (lf 105015306240012) (lf 1204243) (lf 1204243)) (node (lf 59928551710733) (lf 884778) (lf 59928551710733) (lf 59928551710733)) (lf 8255135803) (lf 136352529055772)) (node (node (lf 10478164982626875817996) (lf 14094426194) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15101141145) (lf 13556875338) (lf 15101141145) (lf 15101141145)) (lf 3178773) (lf 981902379597906006)) (node (node (lf 32438747488267) (lf 127552476479496) (lf 32438747488267) (lf 32438747488267)) (lf 1990885) (lf 3342663) (lf 900819985864507420))) (node (node (node (lf 9597689991) (lf 112155286831162) (lf 9597689991) (lf 9597689991)) (node (lf 98531217821735768159698950) (lf 13153894436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846332147) (lf 109964249595939)) (node (node (lf 46731190509587) (lf 9932890132) (lf 46731190509587) (lf 46731190509587)) (node (lf 131405532684431) (lf 13153894456) (lf 131405532684431) (lf 131405532684431)) (lf 974959) (lf 524323)) (node (node (lf 1826977) (lf 666607512983797768) (lf 1826977) (lf 1826977)) (lf 138003542139083) (lf 3490079) (lf 12214255632)) (node (node (lf 1499191) (lf 11140382732) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3408215) (lf 123151745450012))) (node (node (node (lf 9740205138888510980100) (lf 918844280784126024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57729259986953) (lf 127550597431332) (lf 57729259986953) (lf 57729259986953)) (lf 136355885498596) (lf 123158389325840)) (node (node (lf 5838659603) (lf 105015306240042) (lf 5838659603) (lf 5838659603)) (node (lf 1089990970954113218) (lf 115455969345592) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9445859000902036996286) (lf 107214598438966)) (node (node (lf 4362346513) (lf 9127100424) (lf 4362346513) (lf 4362346513)) (lf 53332555702301) (lf 3309867) (lf 136347495432208)) (node (node (lf 1405158271937331224) (lf 1044943972181000204) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 15638257831) (lf 3473761) (lf 136347495432238)))) (node (node (node (node (lf 1597573) (lf 15033172032) (lf 1597573) (lf 1597573)) (node (lf 565315) (lf 7748380189865518874644) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3441009)) (node (node (lf 9887797105876965343236) (lf 105012487602184) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129207314784459) (lf 458794) (lf 129207314784459) (lf 129207314784459)) (lf 13872528070710259417144) (lf 13086752796)) (node (node (lf 1269787) (lf 1004418178778546244) (lf 1269787) (lf 1269787)) (node (lf 14430134471) (lf 990899677409542212) (lf 14430134471) (lf 14430134471)) (lf 3178761) (lf 112163273179212)) (node (node (lf 10846928735012479320070) (lf 107761266884616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12987084341976450695200) (lf 3522881) (lf 83568521379864))) (node (node (node (lf 2483200005) (lf 16643981396) (lf 2483200005) (lf 2483200005)) (node (lf 125907571875973) (lf 891803990382395428) (lf 125907571875973) (lf 125907571875973)) (lf 16040911055) (lf 3219847)) (node (node (lf 82814444134824463330082835) (lf 108864469516300) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 59929625468941) (lf 107764085456946) (lf 59929625468941) (lf 59929625468941)) (lf 16846315739) (lf 13086752814)) (node (node (lf 270359) (lf 14764728412) (lf 270359) (lf 270359)) (node (lf 123159665246360) (lf 120960372670546) (lf 123159665246360) (lf 123159665246360)) (lf 3375385) (lf 119859854573658)) (node (node (lf 25841409253391) (lf 9003056017858387312648) (lf 25841409253391) (lf 25841409253391)) (lf 1892547) (lf 3359055) (lf 918844280247222300))) (node (node (node (lf 13355835527) (lf 109956800512058) (lf 13355835527) (lf 13355835527)) (node (lf 118210990497927) (lf 107759387836452) (lf 118210990497927) (lf 118210990497927)) (lf 16577880243) (lf 13086457872)) (node (node (lf 10182981044251920580612) (lf 105015306240036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1071978770998018190) (lf 107759387836472) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105583) (lf 14631067738)) (node (node (lf 1564823) (lf 909801896485683208) (lf 1564823) (lf 1564823)) (lf 9224371956933029675162) (lf 3227941) (lf 688144)) (node (node (lf 65424633159703) (lf 458764) (lf 65424633159703) (lf 65424633159703)) (lf 6778560549) (lf 3539287) (lf 12214255662))) (node (node (node (lf 13490135177) (lf 1117002666804412488) (lf 13490135177) (lf 13490135177)) (node (lf 13490512009) (lf 891803990382428198) (lf 13490512009) (lf 13490512009)) (lf 8121147479) (lf 107212584632344)) (node (node (lf 12282159251) (lf 882810542271004722) (lf 12282159251) (lf 12282159251)) (node (lf 8929206034056095482002) (lf 134148204101688) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8657969249) (lf 112161125400640)) (node (node (lf 15033704600) (lf 7231871349203642138632) (lf 15033704600) (lf 15033704600)) (lf 123709890977997) (lf 3506479) (lf 10200776728)) (node (node (lf 32439015923739) (lf 14093533196) (lf 32439015923739) (lf 32439015923739)) (lf 16577781927) (lf 3162467) (lf 112162400469046)))) (node (node (node (node (lf 1204363) (lf 13422461000) (lf 1204363) (lf 1204363)) (node (lf 1614019) (lf 9932570644) (lf 1614019) (lf 1614019)) (lf 16846250187) (lf 3539313)) (node (node (lf 5301739535) (lf 12818907144) (lf 5301739535) (lf 5301739535)) (node (lf 8634058123378647646346) (lf 13153894442) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17249018101) (lf 113260637044764)) (node (node (lf 3959644171) (lf 13289119814) (lf 3959644171) (lf 3959644171)) (node (lf 9076798001593970114710) (lf 120959567364166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293453) (lf 981897981551394894)) (node (node (lf 12282290311) (lf 9002893888271801679880) (lf 12282290311) (lf 12282290311)) (lf 1153045214564941984) (lf 3227973) (lf 12214255644))) (node (node (node (lf 13221568645) (lf 16643981424) (lf 13221568645) (lf 13221568645)) (node (lf 1026930679425286276) (lf 344100) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1990771) (lf 3408255)) (node (node (lf 14161191059) (lf 778252) (lf 14161191059) (lf 14161191059)) (node (lf 14765629642) (lf 111062620389426) (lf 14765629642) (lf 14765629642)) (lf 2056413) (lf 13086916654)) (node (node (lf 221199) (lf 15571083368) (lf 221199) (lf 221199)) (node (lf 1794139) (lf 127558113624156) (lf 1794139) (lf 1794139)) (lf 3375389) (lf 136352529055856)) (node (node (lf 1466419) (lf 9932275724) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 3490127) (lf 1008916274136809500))) (node (node (node (lf 1122313) (lf 1117002666804314176) (lf 1122313) (lf 1122313)) (node (lf 8486466157489772093634) (lf 13556596772) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2007157) (lf 107214597963792)) (node (node (lf 83572884127876) (lf 778276) (lf 83572884127876) (lf 83572884127876)) (node (lf 63227757764691) (lf 1044943972181000248) (lf 63227757764691) (lf 63227757764691)) (lf 2056431) (lf 107214598045750)) (node (node (lf 1318945) (lf 666607514057605128) (lf 1318945) (lf 1318945)) (lf 53332555817045) (lf 3162407) (lf 900819985864507408)) (node (node (lf 1107989974220161190) (lf 909834881834975244) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1892455) (lf 3490139) (lf 15033172014))) (node (node (node (lf 2885902347) (lf 963882476215369804) (lf 2885902347) (lf 2885902347)) (node (lf 15638012041) (lf 107763280150566) (lf 15638012041) (lf 15638012041)) (lf 16712130803) (lf 918823944382414872)) (node (node (lf 31337759301641) (lf 14966734898) (lf 31337759301641) (lf 31337759301641)) (node (lf 64327135158341) (lf 8117459212916736180292) (lf 64327135158341) (lf 64327135158341)) (lf 2105569) (lf 119859854393408)) (node (node (lf 352291) (lf 891787497708011528) (lf 352291) (lf 352291)) (lf 123160135155916) (lf 3359031) (lf 10200924184)) (node (node (lf 11585104751532957843482) (lf 16375513100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 62129454243913) (lf 3309923) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p17646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17622dbc63d0b6d161e31e85868c27184c31145e38c26178a2c2c6130b09178631485e08b6718a42d9451d8c5214722c1c6370b05154631a85508a0718d428145c38c6a170a268c64309a118ee32384d08c0318fc26845ff8c8a13422fec64109a117ee31d84d0875317f41d445f98bf60ea22fbc5f9075115462fb83a88a9f18041d4454d8bfe0ea20a2c54f028915262a681448a5b15440a2450d8a92051205bc52d016d0036286800c8a0f141c00645038a0600325f2c0410b4d07f610281fc83ff08140ff434587060d12189c38506250c561c2831485930e1c164428b84360a2a147c21b051d0bae10e82ea97c70e041cb439387020e4a1cac38107292f260b98bc8847f087c11f40e78716039a508c22514210e660b88398842713ec10942f788ba0bda5b9c21716e52f861e8818e971f08145c74b8b84322e2a5efc3db16d10b661c782d886ab0e2c1aa423b843e08ea150c22305410a6e111829a8533088c14c42d3871e0b4a168c38f05a10b5e1c782d683bf082c0ef41e38416078a0f2c20b03c90bbe11282ee8347060c0d141c5830a0712178c22505e109961108264863f0e3418f41e1841607820e6c1850399071e0c281c6839706140e542678442099a131c22104c5097e110825e84c30884130429d84460a7214fc223053d0bd611282f486b70e2c1ad435787160d5a1acc38b06b10e7e1c4839e979b08845e649f5844a27d20e4c18503912dd61058b7497bb01045ad4bdb820a2f662f685398c5e14e22a5c54b02892f5e01c822e97ab02cc54845d58be617525e9c46517a308bc2d18624943302c45484a15942a28625e7c5330c492f3602e83f904cd08be10b822e9797082c24280f303c12f261c084fb072d285e27d836d01a22d945d285ce85e708941794a15942a285c1858a80942b0c0c17f8a14978f0db45e045cf82ca0464096413789e60e1452882dd0bb2176c31e86390bd2173c09b8396978b04641c28a5105ba17642ed863d0c7214fc2e7812d026f04dc1894bc389e60db45b2854782ce17d409685990a8d2f060b98a6a94a3048425782dd068927a64f48a51141a0bf4529439b87020e6a11fc03f047d2efe1c683890669077610580f303b92ede2f6862d8c5e18b25b2c38102ce0db41cb4b1789aa13742634a91842e00e406b8bb7045d0bce22e82f294332864548830115050bce06482f294d70e0427d839717220842120c2b90481284e0a781590229284605f82f4940b0e341c4833893eb0e2c1c682ee87e70fdc1f984ee838706040e149f3844a02fc17949e993d2284417c8a1293d30c1c1808a6a93cb0894179460787c2012c20480710c0e146e2f3851a8ae32d942b843e5813a06f20eac3e5088a07541d4819d0a2218024efc3c908110a9e0bf807b03690a964ef82a513ca0a9c50242a593be27cc15289e893e70aac4efc9f513e60ac44ef4803962e2efc3f981ed10052efe0f381eb10352c5e3c9878303d21e12156c2ad05522c5a5dec03517770f3c11845a38bce168a5dcc0b3006e0c0c5b7853101ad14ce2f38532976f169429ac58b0a692ed62178209013a06ea1ccc38109ee0e625d9c3cd085106ce1e8841902fe01ec0c781b3176315ac2a9452f8af614ba5d7cb9f09fa13ba2bdc6350af52eb65d68b1107a62d225d6c3cd079e2c4a17bc0c905ed2eae28c859c8427080c1094ba9805e08b25d3c63d0ae12e962f585418c7215025d1c43d17432d942db4b9f896612c41e04b9d883a10e25cdcb2f16222e5c5814b2f965e0aa415389fc965f2cbc15a89f0827f04fc0554b9982360d1a5cbc2af054e27825cac99713620ad44ac4b9397262c4415989fc97270ac415b89e0968327e45a082b516192e462ca85f18be617c2109c17304252e3e257812103f9072622e80c903912e3622683c1090211ba5bfc3a916fe10a20c6c3cb03192e2e1f3804d049901be0378b898aaa146631b8518970f05ec2a9818c970b183c2ab4b83856e10a25c0c5050b352dfe30586350bed2df61848466831305ec0c4418f82f600cc0c74b7b8832109a307c6290c1d2de621084068a1f168c2878b778ab6062a285c50b0c46119a5bac48b01f607822d8c5b10c6a166a5b9c3d300720c2c1184b71860602cc06c4b6f87aa063a318c0d90a63156430985308c57125c29d85f30c6115fe10380eb08f2076424b857f0c7a18aa073c4b506ad0386073801301c12db624d84a309dd2dae20b82ab08512da610f8279047d0016002800316d102e605d80b902b908f610f823c96a306145a84b698886070a2b4c0f302290b561c782d48a2314442b44b678ace16b62f385ac96cb18f430a4b638c6a16c22d3c21f0481141628285a68c07169c31a860296b7087c5ad456b8c6a15aa5b0c41916c1171e28585c68c0b0f8412545098a1218122d4c5090b5115f610f823e8ac3158431b857c96c3182c2144b5f885216c431a860a96bb18dc2b04b5b87ba09025acc0bd01c9157e31a855e8adb18a42b64b5787c610225aac0bf01c92d4e2f785278c36149a07bc0f901ee009228ac09d0159084610182108a2710bc27b8383013a05c41cc85e90bde145428985d90a4e18641a380ab055e10ea5a8c0bd08a607220c5c17b03152d3e38982dd0e21016602a805902b925464a88b4f005200b44dc4b4f92a2257c019894e92a300ac018803712a1) (ReplayFast.packedGroup 6 0x2642908b6a995b003c2be456f8ade147c6384b6988a2279242fc3d916d1210e42181eb10bd238e250841091af02c405988d70fde238a655c5ad0a99320e2de85d28c13320c3044ca9816a140a653c20b194b02f40e64ca386920bba274c4db09d2129250cc30b1431246e01d891b031532860258070993f00dc0808c4e9237155428489de884310842a848f78416246c63988f6993b01ec04b4c9b990a153a287c50f04593266646891e889300b42a9818c888b0f8402581810832062c2a9855b0aaa14142a8851b0a12177c126844b089211140388407081210b462184f10baa17fa64bc02d031930a66148408992b20b42034c9388321542648c1a711d1323e00985a6926b24d409588cc906f0f2c41b818c8a6302c4298408d8aa6156c2818533011a0362646c20b19170fe402e81a2991300dc0808530990f143c1184c858aba062a641c55d0311306660c812c99030f6c5f24c7f8ab6147c04c424787c2091a63ec31718f7014c1324c798102106c14747e38ab2184c231478184161f8c0f5878098ef09e411d4c7584f22f7e1ed823a8fdf082c0e4476f80822f7a212c60f084906e621781b90af218ea3aec20101fe040c3ae81eb0fde31d43b7475d8402082c3f1875d18eb02745da85750a912f3e06b8bcf08c931ce22981c698e301ec04c4c6f88320a9a28ec51d0aad14c606b8531031931b613783e100960932635c3dd047d31a601b80d718cf14c40c549df84d60f844ef4c65862e27ca631c31704ea31861f6826498bf02fc0714c5d87ba316e13d823e8feb1fd43c381e7101531560c584650c26156213ec27d18a93166221846498af010408a4c5587b608fa5fec42f08752cce27c816f17f920fe16e828506ca2cca22dc45b107d04be0498163025d314e217843c975302845d44c3582e2027c61a839a98a300b41ea8c4f80e22e265c4818a989b05d460fc4ff183d2f9e5f3820e989712240f24b2b850a2caa624c4fb1889311e0b88c16988b05c41cd4c4381da11dc1894c418aba153a0ecc1eb01d611e40ec4b3581f60c7a583c2a5055a2c1c15a8b34982b031c061815c8b1f01ac60a45898b12163a2cec59d04592f4e0b98bd2987f114c2374c3d82de2ed461dc4f9174e16341074b5396a602aa607cc0f015919161c080ed0c8a0e6a61cc0490339160603581068a77041c29d8580986f00f403c4c35858e30ce2de85ee985f02f40e240dd803603723d6c293185d16ee3d685ba9863017c0564c2f89a6135c1ac815305a930b608d83449857054c1ac4c298a1217da2cec4090a121672613c03f0479309629c8591041d308e1d683bb08dd30861ec846e983f0df41cf4c1d8bb617aa60dc211025e30662a28594982f027c0554c11982208ba60ac0eb020d16e62ed85b897f70f742374513824212bc28945218a4218425ecc285175310cc163483f88ae13ba41ec433037520de204882d8a12155240dc4430aa120262818b868fc30f742be47ad8ba20c523c9c06b01591d6e5d4843a8c1b05c4035839b17b2041a09fc83f0eb61eb40b1881b17d6165429485450c1a20b40498837027d183660a883d09fe0df43d6881b09f22fac2ca85290b2618641cf81750f260a8c2c68ba710121f842178bfb0a2a2ed41f2843d00d606c41f183c508521024284860c982b20fc3d684f702ce206c5f58c138b2a17c41cd4c118aba1692607cb53073530365d385229817055408a4c09895e0a141a34c07841e2e640834c0581420b22601c0d1020903ce07981e0978b10b45e24c01813e0b24137843c97ff02745fec21117ce02aa5fdc42f17d62ee421d4bf9825e2dbe5b780aa97ef04841a34bf581e6078a09fc13f025d2fce21682c697e30fe41324bef87a22f845f6cb8508512fae0b28be989f208425f3c5290b292f4e27d8210978b027c1634bbd8c3210f25d2c12f174a2f8a5ddc4b506b12ee62cb861e906f0dc441b4ba997060e6a5ccc53b0b292e4e5f18b838be218725bec64301592dbe29385429683171c2d04a5187322d4c056464781da0412322c50d0bd1190e295861e8c830f4c5e9463f819211740e5463d801e006c072463986ce2f12289c3610a2504de23b813683ab05f40ea460784de181a1cbc4f3072d15fe0f5857e8c6f0f345be4635879a2e0a317cb93168118a61c18a50855b0abc1564623856a2ef2120c22304810f9610483e48c3705ec5dc4605842e2eea2f9c2171751179e1c18b988bbf08643024599806e2dba0c6c17b031907060c081c0830f05ec0c341bb841206ea0dac17f03690a4610d82908a2b05bc28a42478432091a126c2190499076610381d8833b05f40ce419982fa06620cdc17d0335065e0be8196837b08240de428d84360a320dcc2090371083e101820e841b080c106422d842e08b2118c21704610ba610e82e884930864124424b8432092a127c219049d0b9e10e82e685db0874176434787060d1a163c387058d14b62cc852c8b2f16642cb45798b3215e229ec5990a7914ae2cc852a828b17cc0a245458be615122dfc5f30b7d162e2f985de8a5317cc294453b8be614ea2aec58b0ab914862c58520801b179c006451f8bce147a30cc61b0c3116f630d85bc8aeb186c2ba45cd8c5e17322e8c62f0ba102de31c80b68bb718e42ed45cb8c72172a2c4c6390b1117ee31e85fa8a1b18f428645d98c7a)) (q (ReplayFast.packedGroup 6 0x2ec66568260970732540c54b77871a0e3c139825e96e30bfc4924b4d84d20cda47ac389071a0cda2e4c3e307c20fec47a85c8966b13641c4838d09ce129419c45c9871a0e3c2e44af5805a012462748c191ea2302559c11114092a4e0bf83c5192523d647a88e092af110423248f5928a23d4549893f15660adc15a893912ae2452559c033079607e60fc8c8c9527251449f83c5125a105c1578bed11c224fc4a28a93078a062a549c03311c129c623c85fa941305cc27d820f17222f2245dc38d071e22ea4dbc38907160d9c1b6888692cf114c316c0bd0395124e249862d0bf9259602683e7049525865db849692bf0aa411848b380260bc22d2c8b30b49257622981ca92af0ae44a7c38b071e0a6c14c8011075a169a17bc38d07160bda464c03b190d23161598230907b028441e48bb84ee14d245cc1670eea2f8a455c4f707321dd65c1843c8ee32ef42c94631871a0e2c30d462588a227d230dc0bf05e10bde11282f68b9322e45e688aa8a6b014c130450b80ba2fc20cdc04d0335133628f8b7687ff18c45f042e9807e01044b1803f05d20ffc4b74427896a0d521ffc3d502f60c0c22088c485d300fc4d9424d81fa0ce211bc03f0082009c1ee8239046e0f6c04682e9060626cc01382e9049a0c0c4ff424d804e0ba41818a69004e0ba41818b49004e0ba417e830307fe0f0c1d5818b0aa6156c2aa85050a36142421384cd07c209bc0258b5d194222ec12644cd804e062c2a98b63001e2cc41d48b25058a098a213c0270786062c2ab860f0ab6146c29985530b86141418183ad07560044007829f053a0b1406b84cd084e0cfc0598b2504ca0c4417683a501a6024c21444cd875a004414e829f07160c0c17e83ab004e003c213806d009206e45a18b25069e09941658319098613ba213c10115d90ffe1e183ab169a29c450489b717c2154c0bd80b3004e08741ff8a930092140c03d8ab287ff003c5f085590b0a156c29985530b8605ec0598027043a068c0e78af5020207bc06981f302ca13d409482110b221654316858b0926133423b847308ea0bb42a88417068d0ba65168a310786283c22082e885d70cf4241833685d3062c2ac861308c6123c50f408d804e0044007861b011a0ba44df8a2f075a0f0c1d58a0f1462062c2ab860f0aa605ec10e844105d6289c20b82af0aa2109c1ff886e85d711040c585530b86141414f829d067e0b1417582e700120c44132877514490ea603e841711910ba61e1896512be259c4a7844117c215643098465091e2582046c3ad07860eac0138011001e2cd4046896f088202cc10e817b0a6a25742e482e905d60c4419f8265053e25544ab83e1082e142c1d445c98eba172229ac9b1088232645f0408d8786023429a40d787c209bc025824a811b0eac1e1808d088202cc5d886210c4a170c29982e916e2035c1888771020209941378a4697630f0c046844108ca123c524477190de024c3b8408d8166023229ac4410a6a32640c545358a6a11043138465091e271a29ac0b30a6a035c08089c696bf0f8c61c45118a22153a59acb3513fd2d761f0826f08112cd64d983c314d202cc013808d843a05ec046818a91930abc146477584de177a046c55b0a66035c046806100c61dc2046c55b0a6603642a9808d0a0602243ba461b945a186c5a348c59932166230dc3c30c35230e06b846505d222ee07e88ba8c37186c53248b781fa22da30dc441016605ec30d859901fa154c2ac85c30c260ba423288bb862222de246833a854f10640c58bb1054d22ce29a80d6915f0ad411648ad89162cd2454c07d082e0abc5af828c9127062c0ce880796ba1552148c451039b0d245084193832622ca0e0c3d50886062c0e181998af6154a0c9c8dd039a22bc45488ad016206640dc820b0ff6201c0c987dc833302c41eb803b06020c1c18588c3118a232422888b1037207440c585530abe15ec5b181c303820e941d18199033a06bc0228049009a224c45b8277062e098417782c5067e0d2414888ba9837059460d4193835e0f5c01d821702fa064c4044c6798ce036265dc3d7197300ec0c54cb783a207ca65acbed0315125627a84950c66165c1074cb385621812297c0b10072035c29781c2839b073446e4ca78c42118a47bc55f033507360df81cd07ae0f5447b41cd8fde082c49a88b30076230c45480b30602329c4648453039a22c4009801b0316156c29985a301ae08bc07e810104d201e44494ca7916624d445487ef118600ec6534cb1876a0ebc2084ca7831611041818c998a161562648c049020201b2646c41908512e161818780926b082c617491f990a189a484c1b9032206b2474c2ff121122460c8884180be06b23c0c44108cd1d762ae818c8c6b106431a4611926a31c2248c3b5034506e64a088e9191a247c4798419037111165c28426837323a40dc88fb19220f8410c88dd079605ec0c485530ab6154428d843f194e23340d28037120a227c080840784de3282100c42703f3321430841b9928232c446e8c91079623a4100820b034a062c2a9855b0aaa141428d8509193208641f08891113e2414137804b00e211142048407049a03f40f681eb091a11dc24887810eba21040fc81b8993332644744cb191d2069446e802d113d3246648893a913b227401780291165227644e8035112532be1f0840696d7) (ReplayFast.packedGroup 6 0x1f4145424980960922176c44b05d915ae2b5807f036a04742814d398896070a147c417051d34de2d7855d192d34d62af8c38917310b41b688b89a6711ac2368bda98ab082c24284ee9543017462a405980b2068a52dca9d154209bc4be497392e633bc52d4c5587f2098a4b9c97312d609ac4b6445b88b6071a22ac3d518a9113e22c845509dd1136227844d09dd2e4627d8b909a63133c24b4d2f890211fc1e0464389f214543218c52984b083c0a085910a7216022c7c16f03ce30942c74d2d885e0f925f3c16f17ce02b2109c591042533d60768cf48b0305a42c04d2b973219ea622c4f7188934a618e805b04c9349e1ed857c9a4b097c6828ae187ea13ba4c8c99115c1348e0b7895a9a430eac2be4d1f885e1a3268ec16f042130060b784f9180208422b8c42f037a15c4346c4f10d19090e21684f1080610f430b861d0ba2090a68dc21f04423322687cd0f1459090e2df82429a330eac02bc2d104ca015c16a489383ce224a68bc04104790a6620f829897a713c45e94bcd834a04525c8c1731721036e1eb83011799035606d800301a9335e0bd804919ad22e627b88b89a1f288c1358a24992300ac648413786be04da537c3d714dd1d2e0b4874a90d713c443540fb891603ea2f0caeb13ae0ad4567459f86e617842cf4bd186d20dbc4454353810a0d4c09349e38606278a234c3d300720c2c5e8846897732ce458e826f13552e4e27b8b9308752e964568338952b105c20c8a94820b0344082495b974a2fa24aac95504d6256a5d2cbb91749304665d83d7007630425eac3d317a92a460598301152129be1e783c914dd2bc61e583d107ae2c6256ccad906160c045784ad995b20c0c568406d809201b207ac33d066a03d418f4cf9959e262c1388ae8930333e44c0464180720c2c320445d88ba343a68ac3d103151dc627c877117d522061b18880982730541784bd399e6100c3ba468d880610f233cc6790d1919ee27c820e8a1f0f5c28746798cf207b433d4ba589f210ea5c8cc13042527be13689ee8eb713dc3ad4b0982e60e6e27d839b17222f4a583c3e3106d1bc65dc8be88d1b1bc434642ad82e22e92152c2a5160e0ab415b82b316112e96049836f1749344e026819c9a230d94656474b82d605843a54d0f81920bd2686c379098d26464c8826d15b1342e09f875103da1d0a684cb13164a09b44d94d0783d21f5a674c751027e07a43a74705809a33a233cc67b03d219e2378c70503ce1bc2435c4f309ea21aa682c3f104bd300e0f6878690fb13d427c887c8ffb11dc3fe44eb89da137c27584d71805340e0078011014d33c606281c4848711dc1218cf10629300e1f981a28dbf0584601467b8cf607ac36f4c0584860e6c6198c04995b0e1c53584af195904160b0820f0b22165429c8545020904f60c1818503bd041609e8104995b176c300406f805a01bc64b4bdb886e32b25b2c16d01a22f6c5b24a5b94b609b452a4d0188a211ba67dc9e506b516e653585b917b10b260b680eb19f5028605080f10591301e0768c068593090c23e82c899ff2ba456d826b159d33f600f801b014d33ee5ed839499f32ab41388a9e99ef03c418945478a8e2f8a663c9fb091e27fa2ddc95913f609c44f042c98b760b2228cc51914c92a96552826b153d33166628b128a33331c52745078a32141a1aac35906aa048c4f24cf588ee0c52679c4f7073533c60a082c899df09c41378a4c99db25bc527827114c933ae1f08836846300ec1184ce987ce093a673c02d192e09bc025806e81f703ec0f148f791ee154a672c01b00f12c9e4d88b4504de2c8a4dac9b5163209b4593450f8076143a212c4250aad13361368b2283370f9c0cd4135818a072a099c033099a3272098c131026a04ca671c119178504f609e812c99c30c2c4644c0782d6301a4b0c4f312c1337e1bd84c68c5711e4315858e8637016c18d826499bb13cc0b6839a99b7004466d4b0184de09c4580496192c20e6a5d5cbab0be5336e00c807881b3014c131409981b2002c04c4c8781622fc2036c02d00d90ffe01983fe8c8b05b43224bff86be321a298c0370a61246e1e4891a8b1f05a42c74b8982de2ffa4d0cb8913411a1e0b3868696a705c45a948c987ae2322604c0370315257e01a895e918b00d44624bd981422f62535c12118110e5e0b88a6a833f0e041cb40f981f2067a4dbc371136d188e10b86228b3305ec2cc4cd987c20f8c54243eb86920a7a05cc0b901c9038e01e811101c50fa61f483eb09dd335e2818553030d33565f18c330591334e1db83b10821334602d8260999f10741504ccd87e2098a665c05702b9067e0cf81e2999333246658b8904de2c3a665c9a1132d332666489a1132533265c48afa998f09ac52c4cc5964a09ac5a34b8984e209b459049a1935e09ac4d0406d971201b2661c45b039533060b58104997f060c11083f9173d1a1e1b18be28d0b1a1434383c08e8305940b7816b0e8117162f085c4997b1e8440880d10f093006216809f0b2a164c29485bf0c3230040564cad886a0f023d6c37705261eb41cf814702960d6426f82d496a702745a983989933027c21682c8992b02141a8829e9927135c26f84c6991f10b44554c878c5230741ca4c6785e20ebc6474bf18886070a5e4c12b17912f360598c68979300dc6334bbd866611ba2d6c5ad0ab5))) (q (q (ReplayFast.packedGroup 6 0x2bc410f85b9085a04e439387350cda0dac0b88c35172e2e4a357cbc7054916e639d87370b721b1a339c221044a11dc23c86ea8cc722b42f48a710dc504e633183610271198e102842316f23444394460395e20814211871b0e421c8c38f8381026e0d7c25786e5072611e42f885ff085e1af2211c6c90ce6108c357873d18ee1c64396836b02e20e542f78619054a13ec5fe873e884719cc39f86af0e7a198c63b87190e5a0dac36488ab084613dc0b883950bde149c10f822104462d4c04e82b5055e02b461a8af901ae180c5ae4c77843e088c15e4c6f94620bfc51146af843e088c3578b9b0e311ce617f89fe8d5f0df410f822305761cb438c8bdd0e721abc3398365180b024c4fc483f8446089441f46e18dc201ac32f46b5840a082435a468f813a1a3a33bc42f0ced2d3e2198c0489272de45a788090806124a5bcc221044a11dc23c8b788e3b027436246e58442089437288ad0e3919ae11082250cd5306611082250d6622b4360472f8442089423b847915951bae39788ad0dd52eae21582d0969f082436248a989f210f2404c42f0d891c0e04d82d28e03306468e46ff81262d4a37ec48503bd1be65ee832506fa2d3a35dc17b006601f440446b782f60f4420b8c9a8d2f073c0d1420187a20802340c42f0d75198e21786c88c9b2eac03845e787ce344a2dcc3610b7116a61bd8426854b198c2d487010bce0a941be86808bcf16a438082a517ba1bfc35b8663013a0d7434b816302362fe22d4c7030cc61adc152835d16a6198c2d486ff06f61a022d4c6630e0605c435b842f06ba2e4c2d4839911560f1445485e9174e0f941f18bb50832176432682150df20a8c5bf86970952179a37cc33f07220dfa340c6f901261a5a2d4c66302e21c0c27b86b7085e02743268023003a008410a801706ba2e4c1cc88ab19aa17a42f783c507c22e9c2db85d90a4e2ed45f980ad00f6106c157802916fe1a04214837b0c161a5c37f86fd089216a2615c223044a30aa5eec379084d0a9610f822305820a9437c4b8f8442089407580ed16f31bb445687308cd7197c456866a95ff13cc1c94af195e21cf427b873e95e313c4279873a95971a4c45686a4884f088c1128426894f10b43ad435b894e0d6a562c175073d2b0e2508c2093372c544cd826f15fd20f66238c0d10792b0637388ad0e4916262c48b8e957b257431f80c501cd2ae622c82ee94df078c1fa848b18f5295e518830116791f361b0836f06d61f3252ac3f5090631ea146c2c5051929161bd80e6948320043c881e7103128765788a6f14ae0f1452a498588d611b41e045f79a9a27ea11bc23d046e08ea2d4c4a918590b1e23b80ed085a027c1638c83062515be1a4845c8a9b15bc637444980960874282850305ca31b21ffc04b07c2087401483c502fe01ec20c85f70a9a16a400682e118d90d3e1fc8b750345023615a808d156d0a7620f834f053d0a6622782f4839b0d3c14c408d811a073450e82a31a2d073614e8219011a0abc15b82a304d22b1450e8abf17ca2f7464083c3075e2b2c56381cd14860f84561817b088209ec4c28c97089215542a8850916f10a76151808d053a09cc55d429d9a2e287206ac09301a9023615782b705460234009801f0b4e0eb414e82db1ac10a76151808d0026169c1ed823d015e35741398a43158e2aec5228ce701260ffa046c29d1aba017c15180cd055e0adc55e8c7514822ae411d8d45047a02345614ab9856e0abc6ae829d14820a8c63a803104e6290c5618ab9158d2af614e8d5d055e0adc5208a459aba0a8c0188a45047631dc1398a4315862ae655d817b192e0874059804b19ce154c0458502948b0f7456583031585290615189e5062e29045628d5718ea2b02520c9e5062229046ab8abd148929065208d6315712af655e8d639a6e31b214ecd5d05460eec1d785a70476004414e4d61958a2afc1f58ac2853b0abc1518c7714862afc64b829d04e6154c1628abb0a0a035a6afc2c501ad31de63b8ac69abb26146adc2a30ded35662288d5786920bd2462c48517e91776134823a8b7b0c1446241958af605f422180b10aa2140c0ca8bf082730a14257812114d630742ee81390b7a0b1a5e7c44101662f3a2e5c20701d614b2187cbe3061e172c2f54d55813e2cca60ecbe3183a0d1a14bc29706a9354e217877589ee1dd4622434b86960bba56bca2106022b5a6a7cd4f13fd1bde13d8c268d031be437b80248cff1a0433f80249aa304fc0f687889a7302d469c4199816a066469c4d4f96260ad45a44d4d961e0ad45a24d4b881610341e0451d856a299a04ac0330316147404a4d49890a0782222c3d1088a2f823a3c16b02de1d1a050c43301412e1e0bf807b0a05247e1ea8b868f030f5448f8780905b0f2c64b882d16b923de47b818a985b0d9c616412587da097a091c1250245351e1398d4587ba08ea091c123004918ae0f5862a9a87024c60d4d4185a20b4c2728155063d30ae25a835a89730b4416984df185512de25b84b9078134fe020857c9a7b1394165831e9a770c5c1a483eb07760bba2f1c5e306e931f613b8c7c97db15745f04b4184ee171601e811100f116b620c8bec86e716b4123428b870e0e0c14542e787060e1422082fb06e61714173437387060e0417d837288970e0c1c282ff088218145a082e6848f0e1c1c282468517) (ReplayFast.packedGroup 6 0x842468221044a0f4c081811d08ca0e8c2208979134625c4026819d023f201c65d411d87a6088411282ff045625e44d18971009a0f9c44982a482071884313855f0aba32e44b485e712d903fe110821f003a005c07e8079199102de2c1855480c7018c32c806b0d71018e031806b0cb901a61388aa880c7018c0c880ff0206088411280ef115a1ad437986650e120e14386809d085e06f42bb814500cb046434c406381fe040c080802101de088411288ad039e1ad400e801701fa01e437e81bf00c601ac03080650de61ae43278709013a0e140d684a1023a1c343838069023e06bc05b82ad0549047e10f8221044a2a9c54e82ff1555047604e864f0042123410a83fb09421c3421780690bce159c2b2858503e222a430e8145023a047c00640698e0e008c10f8017044a037c50a4063804203bc37e81bf01fe040c08081cf0d6a007400b80fd00f2085410f82250cc219ac32486650cb201a403181ad054a0fec2508671036e04e40d8819f04da09145408a351506061c22083d51881067e010848d043e08841128a87146e29f40cf8a8a836f0e1410a8205035e06dc10780b7055b30e423d83150bae165c5f440b7870a00842468215043e08842b385650abe00343098553023a061c2a580b7149a297417282e107a61192107c42f0bce159c454800d0c3a04740a24205843e08142f3826d0abe28ec48f8aa2840b0084246821f044208945538a9d147a2aac0cfc44105fe115209cc21f044204e2077c0ef054904e653a826d14ed03be35a81e70dba1b8432f86b301de14540b580210a46149c2f78c490dda0c8c374838501da143408c8692820b06440de40ef8d66027432f4091890a078a023c02f0c990086023802118ee1bd2023c21f04462e6a010c021084e0d7461581170b522f741028423020a1aac34e86a30cae13cc0b88be30bea1a3c04886ad008e108c10f82690452334c2018b0e81230e0411082250c8a172c5654047820a008434c86570d1e2f743558171084613cc213835d17c617bc29385e90b521a741c0864b1856045c10282150cea0ca4352850d015a02ac023808b012203bc09bc50700e1041601085a917ba041409b86af0e2904de0108bdd15e20084615811717ba1b64156865c820b008461581170b522f7421187290e1e19a427982ac81d713c4201862a804304e407584ff0442088c09b819f073e0a940a5817505a6008408286a30d420d94595410586d204146028668820b0a941b48423077e0ec41de83b7041e0414342883f0d05041627a81048043108c27a8023003a008400b870f0d3a19fc1b3810583da04120cfc0eb026e067c38b819f0d5a067c1ae813905c6108a107c2a502ca108c27a81210442089445683250cf2083c2ca85450b1604b453580d10d050b8e15284f502420a946a18670833f0d7407581370272108c110822309e2067c1c982e3085610b4168871a8727108c110822507250b8e38784af0706081410f85ff0bf6162c30a8bf70d7e2e5c5fe419f884613c41ae80eb026e04e42578383040a08841118225033e1a7439782e30bfe32b42c586a10c52350435242e38442088c215842d05a21a820cfc19f05490b764f0873913ed067e21184f101d604dc09c8121095e087c1118b9b02ca0d74011801d0042005c3338d1d0e021654068858b0cfe1be4616413981d6108c393873709e21a9c09b871306e204641528d430cd904de10f822306fa0aea075c4230442088c1128af101d61cac39d8737026e1ccc09c86c70866350439141398442089409b8733115a1bbc23c84af07020d7c10285fb0bd2067c0b8867081d704e41518af1040a108c10a80eb0ca61cd433983810d8619b42178171188a354c2f4875b07fa10042fd84ab095a2dfa075caf1040a108c1108225070612bc1718b790e5220242ff858b01d61bb4456873105ba0ffa075c38315e220242118b790bfe17542fd85370e520d8439884750d56124c194868903d603ac36f44938e522bc4211821f19a61c2c201849305fe2c3a23ac38310122de42ff858b07ff30b4355436185ba33da171caf105c60d821c9c47708f22b021b0c4af070608142118669026e0d7c335847906c217ec2f48afe86c310bc32c42e3824212bc1c18205084605c462285e905c611dc5ff836085c731142f483830846088411282e30e4a22b4373847906c317ec21786be85c731142f485d902e20e0c151835f183a0d1417183610ca20e4c23c85fb085e1b021c9cc450bde18642f48215072617ec21d88ab08ea105c2008b7e86c331142fa85e902e208841128361072617ec238831f01d214b404e8c18872710bc60c4361988a17a423c85fb085a10bc1108223044a350435e413995e208142118221044a04e438787150e2e1a043898667026e0e041af84af0732198c38841398846088411182250272180c1b0872b0e761cdc09b8d410e650d8609c860315e2081421183ff070612bc1b08b790e521b14404866f09a218041b2809d0a4e18642ed843b0d1a2fdc31482af0e161cc4055832902d21a221b0c4af07062bc410284230442088c1b083930be2144c5d585fe8a2711dc23c8c190a2619aa1ffc2050846087c1108223044a1c9c39a86c30ce619b41b58381072602746a9842f02e22d4c2f485ef17262e9c2fd8527055e0ad40dd84ab015a2be41ff8b048273)) (q (ReplayFast.packedGroup 6 0xe2c0a28287850e0db444042878f8e0d7c3e141e58882110c48b82f711f105ae0b58945055624b20b5c94f02d6246415b88b482d70ac415988c6828b0e241c581450f9e1f241b287d4828b0e241c589b7033e220a090c23d0476003c1d5826280cb019432d40e98aa63452032c6b1013a019436886910d9a05bc36d842f09f22fac14385950b1a165c36a8ba707ca03a414486d681d312bc3588209030a060c1c181210bf605140b5847101d20794365416b82d618ea16cc4b519bd0a26149837b057d0a1e27c86b101262e22046c08d0b5a2f820bcc4f70879040e04e82d880cb1b6c171865b02062c2403241038b6e17a462240658db6196c37d82e302e21ac42178bc519320ca45ec875b0d620d3c1438289043602740bc806507320b645a98c8f0bd200a402583c507c217642148b7f0c1612a42b5844906890196358834f02e20d8c1a0834300ca311c29385ef19e5019610d81710d62027427b8381085e08246a98cf300ca0f142f4802900962e9c2c385fb0a9a040c0de434f851205c404e84f7085e2ed441e8577174e17c4294861517c61a1c0568bfd087a00a41e28b6a8653196c36d86fb178a0b8c35884f7085e0ca42bb861d176a2ff421e83c5062a0aac1578b5286970dbc37f43298be2311218acc7916c62d82171c2e30d521a7c358865b013a1b6c171842f0d2a13e46918b331a3a16542df8bc505060abc34d82e586fa0afa171c65b0d621b6c21781830da21dc427c8d1d07f6165429488410a29016e02d8cca85c3029401242d982e22942125ccab049502863ec880b101e1fcc0508812855b139426b84a4854b05a40358b7d0d1909161f88ae083372d9c0cd4017802e2612115c0171a95089600b84b68247005c0914223802e34ba110c0171a65087e00b8bda842b005c5d74213802e2e32107c017173d03de00b80f6804b005c0124205802e0f020ffc42f115107f602e834e83af11641a541d587a616f20d8c3cb181106be0b9874682cf059c2a3419f86e22f420b5c1d70289040e0fe810303fd041e280839e820b00d463841038362075207fc09f17cd019e13d81ac80c70dbc5e0402f862e142a011c499093e13ba010c3e30796102200ec7410419005e01182a509f206bc08380630042085410f8221002e202438586c50cde30f438e816f0cf62f9c2ca858d0b26017c033806b0a522e9c30c868901560f9421e832b020601ec67787310e520b8466b4017854a041c01180630042007410f8017044a0c8c198807901fe067c250802f0cfa1c24383816b01da2b64107402f80c60084246821f0442040c4c88441040a2b34523802f020a1152102c063043e08120cfc107003a005c03c80630042123410f8221035a0644109819f12e62b544168acc84270a94083802300c619f435c866502d610bc61d83e4820f06bc010832d0cde0a940108333065a1a240b58b8f00462024031871d0cf616442c68539174e041c02f840f035a06440de86c4841f34ac660420584da2b3a08ec4f90b1d037e1378acc8047037c07e801d002e008c03c811d0ce201ac07f40df854a0084345833101be1cea08ec0230e190416031821f0442264417f810280470084196873b00420ccc082802300c61bbc399872b0d1603c415284fb16ca1ab207fc0631315037e0318b90804704743458221044a22b439980ed054a05ac0108063003a005c338802300be01e4083832d0a72084c39d4023823a1a2c1108225115a1ccc07682a500c6008410f80230e7613ec30680ff0e19008e08e868b00c60084011821f002e0cb4386872b020601ac4c3830101be287a101c98904d6263a0cfc063044204e6136827115bd04760108bcb077e008c0e5410380c6087c110822515ba2b44136898c80c70084246821f0442018c08182a502720cc40cf873b0d8e19c462485ef0a4e145402f806704061bbc46281a712e604740c342038442067c08182a5004204e4198873b09f605cc19587330d8e2d3c3918223040610ac16c8153099e19c462485ed0ba21cac1b08c2b0e6d080e01081390662067c39d82a50ce231242f48ba70bda1744363809d09f605cc112832b0e660e14395820304460f940c888c50dde03c423e83610a1a17ec39b811706b5067e0cf81af96120a920cfc1af004204e419882a509f21b140cf8c52836f11f41b041af8206087c11083fb1992008409c83310cde1c74152816f09f2017c05685270b2634720cfc61f0b2e008409c83310e760a945f586aa8273040c134801d002e01e409c83fb00c61a2c33b82a509f210f430f85971a3a195209ccd1b0205047e0c4811d816e07ca081c063020619f4152802106621c2c33281710735040e01083330042103c10f82210502018c081868900be018c32a868b02e2088411184f7188a17bc03285270d061c0c0564103865a0082031c02100c6040c152832d03ce047436e86e70dda285c349411d804206941df802303961bf2082c3270041040e0318221043e008407fc40f050103be217810480cb027c60740638442089435a80ef115a018c07f86f30cca1ae4384806502d202741c280ed0a1a148c05640ff80c6088411280ef039e007400b80fd00f2008410a821f044603fc25081a7020625dc4cc8993132a25f44b5899f02fa01341f3819d0882106c1ea85108207088408189a712ea25ec08f85e68207) (ReplayFast.packedGroup 6 0x1f52063c0c706a519565b385e68ca700d44e545a58a261692328c13f0f1607b4407448990462c24405447588ea12244f189ea8c9f054c0ad83588c9b1ebc0f487c08c9704fc40b81e90ffd192609f881103d21fea322c1750ad1190620b8bee8407113425582b7056a266a09cc32304c1037e06f8139040518ee4d982ff135518c659d8301145d18ae4fb8301137d18a625e80228c4f096419b46259016300c09f419b8336259206fcad501be261a310c083053d021e0aa80868c1b2b5c577460b959e180e2878a488c032b4c2878a4a85570aac17745fb801e09922f7caeb15ce0adc4eb41f5855e2b8a05bc1f5016e062a2eacaa10ba9176e1f6805a8873053c0f28438840b08140f145d581f6097c66883f503c5037600780dc87130e240e445cb8082349a2e4c0c5039516f610f82d08b7321ac44745b79222064c15a89408b5b2aec55b826b158d16a61e583e317051696586850f14c5067e0cf87ce89e713cc5214357844a0d5a062c0c10189165e13b88ac87d70fac1dd8d568b23107414f40ff89f203fa28eca4f0a3a272a20fc4fd0949107620e841e8b1f0efc66782148b1720cc504881085e30d2417845899626143c534458783da04fa2c1c8b1056a242a2bbc03b0aed10ce27e8432830f32ec2bb81868a0f00d42834577806600dc4de456b843e0b5a2b3c861110a1e6c43f84f503da301a2b2c3d1191915361a482b9075a0a7c00f83af05e905760c8815c8a97086c35d444986062f3a1d3c3a70891151e5678a1f06162bb207bc1e1027a03da29cca4918222b3a29bc8170f1e079c3ff40c5818a025a297c08505351096212818a82bb06e40ae4359848a016a12bc21b0d6d0956137896e82a3095412b8358810f054404380f68a270a1c443888306ce1f22143c7cd050d14461b4836310e5143654c812b1435141e01c89b889f70cac1998d0489172c8c588826b16890ce6245833889e7110c53444ef901a2c2441444e790e62f0442d44e19086079c0f6884889b3081407944d786062bf2269c11902cd0ca61858328892f13c424b40db8202036a261cacf091e2c4a25bc10d19b50a5614a82d480b7016c13244af803e029a234c4bf08d112ae255895504e227ba256c3b513c912ae4ee89e704de254a249c7510e86079c3a7416d82da1d12244c3010616280223dc1a913c911d64de89c505fe2702234c4c3029d119e4ed89bb06122762232c48f164a09bc4d9445b93162ba41378ada840b1224243820486b308940918358883f107c0a7445993da278413589fa869f0d3c065444f954a2ab2226c9b51602267413589a480d3296c226806912fd1136135826d130510ce11184a48853042c0878096884f331c4eb442395ee2bcc1848a2087ff137426984a4821b0434089809687e71d5c3a180d10e91083e10784c687e31d7c3b981e90ed10fa60f4813e8133156c01885330a3e02621f2cc7f030d0efe20f82a0877b271c525812b14150e4e0a58c0a871f0c0c4d9438d84e600ba118c3d704610e2e1e38b56871303ec179437f87a62f5a07ac3d10311016e07a805a848b03d4122402381ea008a1a7c0f508b50a6607a8298868303d45b642f781ea304a171c0f519850aae07a844e851303d4226424d81ea349202cc0f500b1085607a8c54817303d405c41e581ea0fa20d4c0f51829057607a83f282b303d410a414f81ea13ba04bc0f502b9000e0058003012d04960198031141503d6460812502b2234407a82ab12960c2c1e98039120e053c1348389071a0cdc5df80fd091a2f3c49982f711fe0a2429781a903a223b20acc14f04d203d41c4838d02220cda0a7c159091a053c07a827f127e22ec4918125123623820acc125029e03d413f893f07920e241c68ab311a209341df414f87120e3419a88f501fa049411380f5029e04440ac82db11a20c041de415981ea23d40a78111091a0e341c5815905de10fc46881250c82252a0acc125129a11a4469414f91ea03f409280f5094224fc1e4811107c9049648a812501ea13641c4838d09ce09ec19a827d094905161f38550824b0d0448a40f59146051413480f511c200b426c8389071a139c19a8337091a129450981250c621dbc1c983d503161564309814f08ca05641a7890e82b309b45b8414f83ca11041368924828b051449c838907160dfc47082a30a1e245407a838f02b2053c4a5415987120e3407e833704f22cd20a7c8e1005a0f540c5855b0a36328449140f587160e240a2893906fe0a8c470814f02b22304312838909ce049425080f504d2143c48a41598082217c460414f82b2053c08a83f1029e056408a88e10556281449f88d1091a172417143f187120e345a643e591a20efe54889330c4a0bdc4a583bf11fd0f062aa8509195d0efe1e98a18877b23444a5893317aa24521dbc44115250ec61da846e871f0e341c78b7704e60eac5d8439b856a143a1c9c8a7123a09b44934361805a1e021adc1d11a710d3e48a826d11450d165f685ae824b0e341c7827502490d0e0c485590aae184c3078467074a2eca194cb73007216920a2c14506520d061a0827911810d0662e83dd02b20e241c6814f0afa315c19b4145828a0d74161432989b213841ae84c6841b162410642e3806e20da155c159029e12845028bbf04fe0452144c43f0882110c4fa890082d73544406414582d6)))) (q (q (q (ReplayFast.packedGroup 6 0x227c466800312520ae45ef400387a206e40248c9f17c2156c28f85530af6157c157854b000602cc47d87ef125d065e13e800a82c3002c13c827b121103760b0874b0cfd02a615c8254811b01cc03a80248017002c49d890501ba02a448888bd11ba00d407e83c9031a15642ab85850c1e250447982b507362dec08886b3080602341058c72811b06e465b808c81bb002c07080dc820b10645f740dd9222082c40184e9117a31cc0dc85b7119a237447988fb119201ec1f281d101a21e0a06ac3c90b3902a6005890880db03742e2400b922223741eb803b01aa06ac0c585570c1e250449a83fb00da22f4046800b0152225a005c91107ae00ec0c5855b07360ad42ab860f0a3e154c2bd855f000602a447840038372012410581d11872065c1d083a3086211140e1800b00060f9403587710f2901b649a806c81530ad4646406d81fa24441eb81b9117a0ad4054806d0266225a054c2b507ae00ec0c5855b0a3e0fec0548897113622640828163065102a61cd826907ae00ec0c5855b0b46188c34483fb04da02a404683290d06240c31e8c62811b023447743298372074410587d70fe607fc400419388a2319206ac0d5032606ac48881b91196225446b88d90092040447283cf056a011c194826904da239c35688da81ab24441eb8193031e156c28d85330356227406a88f311920f5c0c785570c1e156c28f8553042e04142b28501037103561eb81b90b060ad445288d50092040464f8c9104520352280c8a511aa01240678b86896b0c5c5b444af8a0a357a21bc31705e2007c69d43eb8a22258a0a2c219028906f621781bc8723316c1d58c7c84ab15342d3801100260faa10ec21d0d6105c627f825482db089c283413d82e20e440b64087827a021a219c2b50c610d3e15a862a84bb19544b24259938e143c4ea4255896a343211fc09d0126046433d420580822d520b0c16102c605943a2415b94ca095452c402b860600aa051c43705a20fb412e8259047e0eac0ad82d507660fe40aa83b9040a028c0a984af00ea0444219802509fa2eec1a7443387720ecc1d584330976008a257c43705a20b540a583ed047e0fd40ad8501095e10dc31382d08a0314040a784a509760e7a11fc23f086e0b4412c84af066908fe21b82d50296307c21b84af05a20fb41d5823f173604fc415881d0eaa1f6c2b8880c8d73105c1578bee8d6f1d742da469192b21a444fd46b5963609bc4d446b3919a33844a346b1830232a226ec2711355084e26a84dd09ca084a347c68f10511abe51283031649048e09182f48c8700cc64e41f595d607d44eb45718806027432188910ae10dfe185837e83fb07f428546ad87da0f6447143a5806619841d28bee805700ac3c046ab96ba32bc06b8c6d058e3282353c03d0222317a1e0c3cb192e09bc1e046a5879609bc02586928d47121420f46a18c1e323225bc085096d1a7e64285ae8427053c0118c2304251a7669b80d68d37203434d878883db1e3409f81ed1021182e134860a835f06bc1e88b44884b0f4421245fb847608f41d585fa875b0ecc1d68c23041d08ae263822b09650d3e155834e8b93038c08882e089670ffc263422b896612c4115452198e2148464643b7843a0eda027c5c90396007c0274285850a2f12152c09d085e0a9227ac16900d613d40f68c2517cd10e620e84388a0f15dc28341ff8de207fa074c55f01d11a6e0f387f68d332e845d4469598c21a02349c02d189d013e02780a681d721a442388670ed603ac3cb4667899e258219ec28106790bee17d86668d2309bc4f6419d87c60672344c4a10d111a3e5e0880c89af0c2c26b468b848a0992344ccb11841125e5db84968d0f0eac69f425f84c2097c0078d208d0b0f7469f468391d22432297c0fb118a0cd21d8c3ab07610d5625a83548a2309b451243e987d220021a8c3510a5d139e27387b70a2221c2158c68313ce281c1588a028d071a0c58c82b316951a0e15b82b516291a0628581ac835f0f2c1e383c514e505b60d7816c82e306bc0b881690ed905c60d7879902db05c40b6467f8e821de229ccae5159e14e41808a1e8cef05740d1466f8cee205a304c66f027d094e129856a88130f2c30484088cfb2c7c4d68a63105a2cfa33dc16317f1092e10c824a811b0f440464343879a0d0a1f2c03307c9021e04381e08cf3179c57d438b891e0e2a338c671027d19de0b887508ceb1f44434888d00c62212261c4c3161d19ce04987a68ce31f640f6877e8cdf1e840f6877689db322c0d642e985d226aa0adc15b09da0b52257c253086e0b421a5c7d90ea20d2c40c42d385aa0b4c21b826485f712bc18482fb145119b627b886c8cd719ac01bc031006e272a335ca0f006626fa334ca0f14c20c0c5344667895e2cdc1818a2a895f28c459e82fd168511e64d58a61163a20b459c42e18026339214ac02505c20a5221dc4790ff90d9e5118a2d04e2258a1b2c4f108750d4e1a987b710de0d9c438435386a621d41b487ba86a70d941b887bc850f18f405c84af01c9067e1438353033d199618b82f28bff10bc2ff4663809a2e1a170c0a305c1193e5a38b1304e226ca1acc1d70c9e0d641a682f68cc30f543f1818a8cbf2c3c59c82ff168d197610b821d1615196e27f8ac48cb30c5c1554657885e1f62289c4b51571067e143819f0a250d4e289836506e2) (ReplayFast.packedGroup 6 0x63c2a9820f0b860764148893083b30e0c1c282ec83ab250c49b812b02a2233c09d81d905f224c42288c6512420754561893c83b304ac113893704a622fc1c183810b3e188a0a8c8bf025600d41c1838112860ad40a88937060e096c65941d5917e04ac01a826b04650546262813a825722fc09d815104d2244c34283dd03aa0764467893d18d615f445088df002609bc49084b5126204ac109893682570bf409582a307060e041ba85e50aba2f844a141d98276244c1ee85dd02a10756489815104d222fc13e813b07ba250c45081d5070e0e140d3841111d60f7c1f680491242237c1a2824e83ab128409d4151840a22fc09d8913119e076449b812b02a2351445f8937025605440ea88bf126e04ac1c283210f8a0adc4a141d5825604ec1ee8387070a0e043e587d304a224842d3803f1142237c0ea85af0aba09e464b893c82a304ec1ee838707060e141c08247046a000c3e586a90faa1f4c14981510971091e1c3838307021ee43df87ad0f7907660ec821385460ae4495828b0b6a1574159894283b304ec62e88a118ea351c46f81d91279081609d8205122609cc34242059242244c3b7893d048e16ac2e3804107060e141028b5901ca24c447e80af05d907561c38385049104ee09d88be8287105c0d0413b9292250c09d893711be0adc0a188cf0612026609580990b31050e0ea8913028624c4109892102af09cc0ab4213828624c40ea8913070e1dbc353893d0d3a228209dc9491286050c49888df04aa244c15a813b119e02fc109892b05e20c5c49082950a1d09560a189310152084c495413b828624c41e68383070a0e0411382b516e60c2c12a859b0b420d242b785050af6184c444888b11fa0c5c1928c8718b2248409d879c841f083c49541438286244c107892b05420a6449b42b397c2237a150c2b705cd0a6615c8298841f0e1c10788de853331d437b893d046e228446f826904e6076664b83731241050e01a82a0827707ac09d814309960e1414c857f03b231b429d42a1856a112a14cc387070a1c1211cc48f074908ce11c8232852b09ac136893d0356228212dc5a10256178a12ac8bf1256244c1e9830b04a907561c1838103aa0acc182859e84ab0aa414585b112bd094e45f89370566244a11ccb81048d08ce1e788ae8107020c2204213870e083e1d48bed0b6908361098a7e83db319c17740e799920374459823c81bb332411b8bb88197137c14e82d480331e340f387fa8007032c00182790d11000e065801900ca0df427f80dd065a11ac635857d0022004c1918b6900060b941cd839f028e052c07382a1044215ac0118cbf035906861e88cb481bb032c00c8d0100ca0df427f8ac5073e000c0a4846f04aa03743f0833b057e003c18f8d3d199903761be80cb09fe00641cf8149028e2b1468080e701ba0194190800308de114c22f81e1100604fc21d849510221e844028813197a18e440a40cb86fa13fc0d083210196144c26340cb81963134070837d05f5068606580190afa004c626837d09fe068416c8c930531068607082fa81f330043fc40cb989a032a075c00f05a5032e00c806506fa13fc263820f09620384075832d183e07b40a5825305461e9c065844481d7207c00c806506fa13fc134811d0afa004c649820f0512307c0a481a11895032e0658af302562882065c3bd17de1064286401986fa13fc1ed83dd0032032c07c8c4d01d504764088757106a1e3408e87fa81d712cc40180eb003a164c30c87dd106a347c09f40f987ba032c1ed844d078631341be84ff054612cc401842301f2119c0928521020a0ef207cca9915360c2450d40cb87ba0f6c2268239046613fc1be84b3162e0ebc1e180f900f2191460f814903c218fc0e580af01960bec4eb8a1f15ce2f2452440cb85f607b203cc1a500f10066226837d09fe0f742638c93162e0b6411c823307b60eac0328ac5073e0afc06e81470292052c0658323003218940df863f05f6217443a820d10ad032e1ff833a8033006416b842904b6032c14a4019877e006400f826305320c7a226cc4d01c101e65fa8078888b1d5c41a88111aaa20ba1d9c53518f60ecc0518c95059a0432109c9cf056a2a3a001c0030425110600184b6809f000c0274439800610e2218c0030d150d6600183588853000c32c428780060a1a20ec0030c510aae00182aa87cb000c2ed43a380061642062c00301890e86001847a8737000c20e4341800611a202dc00300b50ca60018428821b000c086424580060912011c00300450a6600182988173000c05c42f780060d02171c00305ed0a2600182e284ab000c144424d8006093202cc00300b1079600181e48353000c0d44159800605620a7c003029d025e001809680d325cc2558069020a11320fcc3d103f1082e0b4879283872b9c5a1867d091e2cfa0dccbd30806199a0cbc78901a2209a079c1ed01e6192207fc80d1056209407f875482c3110418180b31185053610485fe80172fec14040038372064400181ad0016065c0b08c2705460ae40a64197832e136c27184c6832f000c0b0800b0372064463581ac82af34fc1d78c64829b22f446e89410c8224a2001c8dd128205840058003117a00cc5f0855b0a3e05345ef82a30c2223ca001c8bd029a000c482414d82c2172c005400391ba25040ab8197029a04541fd81610016)) (q (ReplayFast.packedGroup 6 0x1d8442587e50a2a148c5d386a1176900961348cc9004a0b8428c8a1d03121554284855b0b46154c2af85050bee069410683e30c5e2e6c0bd8027058a116424582b515f601a410c804d049e073c08e831104d20cec178848d0266101416f8420804b332428c8269143a06242a98b9b010606941068065022201d40398d0f00620094057816b045211642278afb0432198a027c44f0aca1462013ccc9004e044467f851901fa00c40c385590b0a155c30780f90b5a013c678810d19fa071207cc44f199214640d2848b08321594212820d0bee100c65b404f9992009c03a8113009d009e6648cff034a03e409f86511006009c6858671048615c407d8812828b2cb458d826b160503e66648269034a14642468185143a06242a98109089e0b84245806d0832343c07c81cb0c7e257421f8cc5028a135c22a40f99992069467f8519091a061450e81890ab216142d686fd03a2124c52080f903e106a635c8b2c830b2a3453f891b150904ce58589f70452188a091c519143a113c0998458812f025c0d4812282cf059c5de417d94ce143c58840799a8a05c203bc3e107c62a22027c073034a01dc03c81dd090e013a0b6c225030905ae05782e101fa31a20b3c3af02d505160be81448187030c0b3403182da00c20bbc3dd1a0105ce27e84b282d70eec22984d882cf0c742568d2882570384515412182d603d63d280e101e904660258c5081eb065c50f40ef82422892034c67914fd00f604e816f09f234740ff858d07f62e9c07781ac804f20642c38790802b009c0d380e1002a2fd40ee84870c59005601383fb002a03343248ce9007a01a41f4881880d302740bb87a1101a058c1b8809316de04c201ec7d91a0e04fa013c015007a0104008800f01c2009c19783250d2a03d4034881c81eb033407a8119199221f43d18165042216542a281310b9e024c3b2411981ea0384192812b040604643d8412b97360a74073880a8233080c42687e9047e1da207ac35d0406207c1b887a2804f033401380f502321eac1b888328233033408c8173025616542a287ab0262173c0498766825708445f485b88233214c3da87ed047e1db207ac02701ea0dac08c8bc10f410466031836b025604645e1866d02cd04ae3b187e70dfe215207ac0270cea21ac07a812b00c6134c428412b97821eca07ac36f16121eca013c7a51052009c07a836d104d03d65e08828804f21844328ce3109d00561198015001e00f40d681a3090213ac09d841e802b126c25184a1081a102c2468041004e0054008812b173614740e68d4f01ea087c21f8660825708d4250801502560d7434742338466069c46280e0846b0cc40704233890a13f425280e100362f2a0b9c16502e605bc3a6422b9a060a1a112cbc10eb220ec0bb87de8213042401d803313c104263298a4e80a30424028421586660382052c1ab0559028e05282cd01460992018c577139200c4506421387c20352107c263064e099a0e6cb9b0c5e073421c400b8502002c5ad845100062e92102c57b0abe07445f88009033907e660681ba83cb123c675419987da06620edc40f0d45071e0708a1f024b049440f41a181c232f450f419984ea0c6a0c2c75110321f646a9881682ef05bc0ff412184de28b204cc12101322cec1398236824309cc18b85fa813309cc6138273046e08ec1d5823d001e099418b8a611a8e09cc11b8c7502420b1411d83ab047a003c1328317167a0c6468b895113ee061459482cb068227dc0bb82fb01322cda0c2c3a90b6a157435b8599146502665148a6101322cf20bbcb37056e27da073c0e71992037411e823b0a9a0d3400983af19f505364df8a23056a28ba09ac2bd17361e92092c125026a1dea09cc065025504d60688786824b03443d140f5829e08941d140c186762b1419a40a7833203d200dc1c7098a18bc22981cb03ca007c55e863f12ce31cc2608185014e031406081770036017c1708269065a165c0b583ad0ace096414f89e90c1a04940d0401b838e259c31f845303960794262862f0182029c0628177026a006c55e8c73030a1a240d681db027605340b582210272037440e414d99f20d4c300413584d20cb40b585388183029c0e384c50c5e114c0f28abd0c7e259c09a84c1158a04344a88ac301820534273898103f233b2060c2690b49029e2628453039603044b38c730982052c1cf80a7040a04ec0ed856900ee14ba102c14b09ca2f340f140a7898213140a5839f08a6072c060801b003e071c6398185040a13940f180a7034e069416782210679081626084c502960e7c63984bd042a0ce409d41a1952a06820f2c1c7098a0b0a0e3c4c508a606141ee81cb038e2af4009801f08de2d6c15f84c1097a0854110858e829b2cec5338aeb145e2c4406d89b0802f005c0a641d9802e17f20eac0170a91063e00b852c82a3005c268413b898212f40a7403f807e2d6a095c4fd045501460288c3681c7040405982fd18d102d613987e0802f04ac45f813b02a2233c0ea8943031e076405a88fd030a2d4405e848501c6083c49e849d0736127425d81e5002d07664a188bf02560ad428788de831f22fc0958943056a04ec0a888cf016a23f405e845311be308449e850f01c709c407188a0816b22fc4a181d50276063c05780b512623564107418f917e250c0ea813b02a2233c09583cf11be) (ReplayFast.packedGroup 6 0xab403e82690106025415c80a90132037204ac2d500ae1a1c1c940838dee316c15c8d1880fb09a4195822701fa123412f80010cd602e437b8c5b05720f0c02889bf13f627f44e589ed13fe27c42cc844907c205ec10c84170aa627dc2a882f30886274a028cc5b075e0f0c37b82b90546089c000866b0656097c07e848d012a29945078a6714b229a452f83e10892086403e841714c20bcc177808309e60cfc02885f8812b316c1d783c30226089c000866b065603f42468095145e2d242248b3b13ca33f41d04095844e00043358c5b07861bdc15c832b01fa123435c80e9144e2cb4598844916520bcc04a8abe81730cac134825f07fe2c9c07382b90119026e04d8d0880cf193c185836680ab089c01285890a1e29945248a59091e084a020cb1d05fe2c9201ec00d0bc2180a01cc9fd044e2e6c31782a30072033400f8269045e0dfc1a78d4f086e01a41404029955e0ad44e8401f844e2eb41e783c900d22d12005c0f91065002653689cd056a294a000c00d0002002c0d28d3f075e0f0c1d580411a2e1dbc34280cd01c203f40858b59017201540fe81a3039e2dd40f08d49066a27cc238803d05720ddc004801f0f8221dc42c88790c7221ea00fc45b023e056a004c01f084e02f4014800908b6056c2328b271772029c563400980ce1a4c004804b03822aea05ec9af091e262a05cc04101c2043c05c406780ce28fa046c15b0d221ae435a8b2c80cf020c52484f314b2299452f848f04320f841e3841b1851002e006800b000100ce0d48a64803f26cc5928a690d4a2d1a005c1a7001609cc13d804116b20854070832f021e039400f803301ee139414382d1027e109c58b835d05721a3c0338b090eb2024c3d540678f42024c3a840338082038408780fd0066010431e8b590306068c14383ab076a0fdc2de8be504820a4c0e1808d0c960db4079403393162ba456d89d70052101c28b84af050d002e10a83dd030609cc13d804100162fec31e8490800b0f6c1f784108003003400080050d0a345c53482a316922ac408289fe800b1dbc0334001801a01045ac800d0ede00045248a651472290c24783c7028900063b780bd000200cc4eb89cf13a627ec0e880050ac2067205ec3d50ede062c2aa8509017a2b1c53c8ab513a60e2c1348d17054608e456440bd8ede019c22183d50316155c307876f1a2e02f453d89d715d22bac1f1825715c60ae45738635152d02f61ea818b0aa615ec2af8095151a07441ad85e71672055c59040958886123c3304059802a2d62006ca9f1622003452783d113c20424153402d839e0722006c9e1149e00345898be10aae183c0628564801b00b455b800d1446293c01983d1031615642c280bd039630bc22b805917ea038202cc1cf034e2b3c22f84c303e603f4070402d80f6293c019841907a205ec221818b0aa615742bd8acf005a1974585854f043a0d6c69c83df008a1a5c53f402d949e0034511803307a2062c2ab860f0c6a2c3404a80bf0ab6147c0fb81bf159e035c096815f02c6190c1518b9b018e355c17883b516ea016435384370059035e01981b3088610642a1861907a2062c2ac8613084a118c24780c0812b293c01983d10316155c3078635161a156c28f85530a0a06cc03d8419012a31c409a82a3172e035a006ca4f07a21064019807b02b216642ab860f0c6a2c342ae855b0aa6059c0b58ab7001a086410d8afb16062fbc151843682d7117c26181a70711059e52785990ab2184c1e88bef08c62e6c221856f156d0036527857b01622fc40e7844302f600342a78195008a0f7c0d18a7e82b3293c2cc85590c262e1458540d7884a02743d084f902de07fc68e85950a5216fc0568ba901ae10dc57d41458886081465340c3978a30cc1cc409787720ed4061809682670e340d6412f968e2ce41818a2c82531abc58e412387e2024c32687b082371e843bb81e70f3d0436217819a820f08840ac40f98f1e03443d540e995c6275c57586b91491034e2168ba317e501a6344827900d20316262862e805b00b458840c1885e13c421e406981a6031406084a104fe09d413483d9187e0f3c28781a700d1034e06280c104fe09d413c84a107b230fc0d3802c818b09e4134817c80d325bc52c8a39148617cc1f381d11a6a166a016c997149e29fc55b802d03a203a403440c184f2182a04dc30b07d50246110813a811b1eac3d3835f0f51020e0bd8181148501ce029843080a316cc147404f81f600f45fa81e3066e0cec0a48106807b135424280c08017059c00540318236024c0978c1b0a7e13242ec8346804f165401e85291861009650e8519004a06242ab860f0546013c2454025804a1d54013848b1992042428c8cff143a06242ab860f0ab21614012805f00e600c43f88b7b0402027428a841303f100c66648cff0a32009450e81890ab2161401380730ab6168c084848b0aa6157c0d280690c0a017c2ab803100a207cc2b887da80a333240d2826901f601a428c80fd09ea0cec0c280910dfa179c02882f3163a0c04687407390c61fac0f882a503dd009e01380250245009e012880d040e09a46648027058a116428c8cff143a06242a98b6309160ea40a280830212156c2998025034a019402f81e903ce05bc0c2878903a2074c0898111011a16b468780af018a034c04d8129015a149c0ea4031908a))) (q (q (ReplayFast.packedGroup 6 0x1372048c0df038d02360d580728103207c41a8757105e3004408407580fa0092039c09b00190106020826d0c750196007800c80bb082404e818e80b32e6c651862e806320743d1882110161d4c1b4803080af0194048405380ca0d5a022c065020d00fe032822280770194110403980ca087a01bc1d1009a0672017c0690359006600c8810805b05341858d4e804301741fc820e801f295c17f830b1451001e4eb8007000a272c1eb8227021200b40c585550a1215642c2802113f6109c4ef81f313da073c01b84ec800f001c0d58958800f00144e583d7044e042401689ff031615642c28613004200ec4f68275000e07cc007802f139e074433289d2800f00144e583d7044e042401689ff0316156c2d180390aa6157c24681e9000e001401089cb007627b411380db16e627dc1518b2f086e18ba01cc00513960f5c1138109005a27fc01080b7084e06ac4ac803b13da09d44e5802d13fe00141eb82270212062c2ac8585004207bc0e7803b13da322c4e781d113a602dc213848d1962329401c403793ae272c4fd8427006d00b6022802d000a272c1eb82270212062c28788c90ab609a42d185c904d2272c0028227137e0c044fb8069004a014c01f8c7d062e01d40898097014614d2022c005044e0312016c005044e01a42dd89fb12b2272c1eb80210d4a143c57a89ed0546273c4eb802d005e07f44fb80db00b226fa016c9cb0042001411380690b7625641eb8af5139e27ec35289ed13ae322c0e7850f054600b44df819313ee27f4053805913a500ee1368118807326fc1858648805b00144e583d71812143c2ad85a30071008601081a50059008601d806913f600144e583d7044e042401089d70316156c2d185530abe07ac24680fd139e06b40ce85e7008a27b413b80570102001401089d7091a03f4114833b01f6138202bc277091a2d0402b403b8042109c0d5802113ae109c00289cb07ae089c084818b0aa6157c0f5848d12b20404003c9bf000e27fc00282270bce27b413a8cb118ca27dc16e8360804300ec03489fb139600141138109079200b407e818b0aaa142401089d701fa00b401d800500d227ec4ef89ed11920a8c6088277034a336c040849f023a29bc02780fb0baa0554065807281030cec07d86488043001403489fb1396155428489df13da014c13b855b0b4606944e780210452171401fc277000a26fc02b83070602127c4fc89f718fa0c5c0eb8244807700b40d589fb005a275c4e58037800a27fc1e9803b031a246c2a9855913da184c13b800f005e0c5c4e7820505e6274a016c0fd12b2275c08080e1137d003e4ff8005044e27dc16e8956800f069c4e74005800227844df800500d231744fd895913960f2c00389ed0d22012c64f89d6800f275c4df800513c202d400984b513ee02cc04c82a304e627f403489fb13960f2c62e8959006e06c408080e3017a154c2ad89f9000e01245b1851b007e273c4f88aa1082e0a32002c9cb13fe27841ea800513ee003c3b78279137e19ac2cc85530ab615642e185330c260582007c9fb13fe02fc0468001137d00164ff89e1000a27ec05f808d137e055c4f683e113fe27ec05f8427081100164f089ff0ede31d413c8d27137e003c2cc8c630aa615644f685050c260204179845d062200b400289cf1716031c184837b13f100b64f0876f13fe26fc2cc85530ab2184c040827d12b2161424689d7020200b40f9408184fa256413c8d27001e318c4f6804b04321dbc33589bf02f6274c058844313fa140c31b89f9015227c404089d0818f27fc4f080bf13f631d4151834313f902fe1348001137e16642a985c3006e156c29983d50ab2184c0b089f7017e033418b80c713f903362cc85590c260f5417989d30a6222dc62c40c7817e0fec4f086910dee0a8c1a140bf87f609a400089bf0b32154c2e189e1006e156c29983d50ab2184c0b089f702f60c244fc80a913e227f410d8417018e1a446ad80be818f0e3418b89cf05e60f8c40d89d2817f09a400089bf13c20c244fc89fd0b32154c2e180370ab614cc1ea85590c2605844fb80a9028627c2046c03707f602344ff89e104e600dc0c685590c26156c29985530b860f2c1fd816113ee0e4409940bd93ae278405e83dd006e0f2c1fd805f193e09a434887e10476004c15184b513ee0bf44fc82b913e2050c4fe40bd93c202f462e8958817b01a44fd8c8913ad00fe15c8d45007e09a44ac8ca1013227b205cc093182d009e0b7809d004d0286285826507ea2fd204ac0930c1102364eb89ed13f6272c0f289fe8107268400080ef12c501f613b814f063201ca02bc231137e0cec180831713ed009e0138d1c80a3024c3d1403386660d7419583310066349c13e876f17be003c1c982b905a6069c46283fb044a0282019c32b0066015c028839300fa025416b82b9013101f61568d450fc20ae4075405798ba0ab404140519a7e345c34283ab05720ab402b40338656123412f807d13f600cc02880bc80fb089c000866b0656097c07e848d00fa299c52c89cb078a181c028896e80fb089c000866b07960cac12f80fd091a02344f6860719d6256462e807c811b089c000866b07960cac12f80fd091a014405e808d017102f615c80a9046e11e2028cc5d00a102e6591860713610236335808d0d7233ac58d403393f600cc5a2407d8656) (ReplayFast.packedGroup 6 0x840178023141e28bc5168239098a28c2017c6f719b601b40d58b9b029a0a6c14f829d024a10d403a402989fe0e7c0a5814905c2336c0d5805f005205c40b98b1719260e8c14482d503c2200c2f780fe805300246a2862f024100862f08827098a151a00fc27b001a001c01a827704fe09a400f81a5007a00a42fb82a9056a00bc28e820d19b22c8c2d4804d00420d9405888f70d32177a014c50f00aa29640148a38805f17dc28e8b07041900a60348a6507c20354116859b0a0a157c5c580370bce0c4452181cf03d62d445078a9114c203245b4402386fa00ea010c42d0219006e0bd83e1078a325c1e084210aa5005e04a8d0a802b000408a400b80d231d4032400580a21d4a000c65b000a005c1bc8007000200d410b863d1a2e0cc4088832501fa002c40e85e1172a00a415a812302fe01ec05080151646039402580af026d002e00380010c7a345c0888325001602a45ca82b518c21332005c00b0176021409340178c7a0c94169815306f2005c005881c802f345c5cd400b82220c9430d8d17066205d4413800b00b60f941d88096800b18f419282610002001459783790017209c0008d1702220c9430d881d004a01a4020400586a202e419440038f42000c40b881900421d440b184a7000a0a8c010875110321e844088003102e0db4061828302c613dc5f185f1085a027c66a86cf0da6105c15f8c8f06f6002c1f083c5102a04fc5bf87d908e612a400b40058f421d4400d880c800700cc09f8819000a2044010875100460cbc001837d005e003415d878506420be414182c71025008e00288110ea21e8401082c5101a008c049837106f20cbc65e80e1138500ce1968005901620443d0802110321d44007813f0806001445c8816800b1d44405800f027e008440c84f10806001404f800306fa0b0414180d2805f0df46268cbd02550086010802f065a002a017c751001e202a010c021101604fc40c87510fb202742178d1f054a18743c285290f42058c5e980ab102e024c01c4021805e206409f84f10d9e1d4413480210f0a05a40f58043102e0c8440984770fb2082404e842f008e2ff4060840107fa01140568061009200cc2b985750ba205446218cf5082a111c1254049813a0824076847702d209745af8cf50ac6174c2eb85d10ada15d402e81d9037601fc20a81fb0369011629280450a45011e30b8615008b17445d38044808704fc01780210f0a07ac401826919ba17b42f485d1174e010c409804599ea0974019c81900661d42021c8190ea203ec0c88032804304fc40c84f10ea21f64217832f102e31146a985e908020ff45d38020806734b43ec402f83421d443d08163005e04fc40c804300661dd467984cf092d010e0218579103213c420083fd065e195c010c26910221e8440b836d10321d440b1875b069633cc2f685cd01fa1b3c36987d9004202740de81bb0206023c0448049026e01c402380cf0a2e0c3c1db830c80871d443d08163103217d46798033865e205a017c13f10321d444058033005e1e12019c40309e200cc30f86331a621a32019c52b0a7a082c0a08580805f04fc405802f006600e6626880c80670a8c002402f9032029c40b40058f42202c406875101262044114800480471d4440a8819101a203c14285c10a5602dc3d04021902e1d443ec8b5306da204200cc3db007d003e00783310015003e0078021003231d43c4800d04521df400dc093000d006600780210f12002c1918269001213f435184a508fe008c1bc82ef00322b9411b85e08033006400d811a804713f400484b280430074005400f80160c8c007801d86fa000c161400f80d609a400484fd02e2003c0f68c2705d208f2007c00701fa0384035800d001e024c11487a6801f1e9441380d1001e258c05282aa803708a404d400b801612240048139003a0d0424184bf05ee002c27e801b004200cc012402180160baa00ec00919260d740b683fb0559006e03e868080170ccc193800903b6006c005801d0032162a00ec13d003a0e5458485ed0bd61d443c288130f421fcc2e8854108fa03c41648313036e04c409682db102a024c08b8a450d35007609e853710721e3c40b86471732007200dc00906ba04e2005c00b161232f2004c069097a131401083310072002423684fd0036126419683230046015c126802f02ba2e7401f8043058202445cd80870d3500fe001823a8077065c3d2402180760024262846b09fa123424c84bd027600bc010815d173a0afc33e819f09de0d5431783271a8900ee01d841c807312f400480e1005e18f427e801b179619da004c41d00720384262801b18ba01a424c803f091a01141348277034a0b0c0ef866b0c5e002407a40458072131426f8c5d00d2011401281c7034a013c3fa403988da11ac01c8c5d00d20cc419984fb004a1222004c11b0d360dc4158800900ee20da022c4fd048a036452a8044807f20443d381650eae12f4235846d09fa0204419883500c60e5c5f5882706ba0d8c2ca858d0b2620c42df8ba70c3200fc0a78057085620bc4ad81790fba2f141e28315176900fe2418297007d020625e832d010200ec01140b9829608aa05bc163017101162368044816b09bc35540b384d20372058c3cb0d3d02a62fb800d04e22e52053c66f0371028e50883170119026e0498004812f0034327865f05fe)) (q (ReplayFast.packedGroup 4 0x325c00d85530ab6155403785050a36142404583a70169005e5178b4900562cea008c5a700220024009800700020054611829f002e07d2009c4ff06f205c41cf83b107ba05dc0a380528017003c00a801f04d208a4006803f047a2f7c04c83af002602cc03c82f4800313fc5628379065e000419280fd001e007c00c8d45046e02640f68a61163a26ac352800b025d006627f832f002a003c1928ac500020de42628020801f005400386730ead002600a8331065a00240708019001e0fcc0a6401981c204940a6400986620384004817106460cb400f8019046e02640f680b3024a28a2010c62f17360e74010805905c60eec310402188ea10cc0064015802a0cb43aa800f1039005600a81750241005600f84ff073e209c1bc801500460c94197800100422f7c034819900e62072010c0250041005600a802380460cb4090402381c213fc1cf802306f200a4034802f103a2f7c4138c6f14520d64046402f80d22f7c4138323103a32c405180648053038427f839f0046007c40e83670132020a012c2370049005600f832f0029009604c81ed17722072010c827098a2074033800c803f13fc0d5801f064a2b141978c270766009440e84ff003e0cbc61381ab158a0c941d9802506f22e6c1418030803f007c27f802906f21bdc03681ab000e) (q (ReplayFast.packedGroup 2 0x440f6832100090046003800101c2007c4a88c750132002c007801500220f74334812f0252006400b838f12c5005e10c804b002e325c00d8553074e022c0374019843211e459d89ab167a118400d4011800e0004070801f12a231d404c800b001e00542d380110cd204bc09482e9035e08640258017055e) (ReplayFast.packedGroup 1 0x800316121d6441d800309f2009c3ef4001803a001400a80c5000a0004070800f002a00b400640058016002400a80070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17646 : (runProg 6 (evenMask 217) (s17646,get4 s17646 0) p17646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h82 h84 h86 h88 h92 h94 h104 h106 h108 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u86 Z1535 86) 94) 126)
  have u90 := (R u126 (R u94 (R u86 Z1544 86) 94) 126)
  have u78 := (R u126 (R u94 (R u86 Z1546 86) 94) 126)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1553,(R Z7026 u70 70),Z1553,Z1553⟩,Z2658,Z3774⟩,⟨⟨(R u1 Z213 1),(R Z5797 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1867 u104 104),Z7356,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u127 Z3049 127),Z4088⟩,⟨⟨Z579,Z6428,Z579,Z579⟩,⟨Z2145,(R Z7739 u118 118),Z2145,Z2145⟩,(R u127 Z3296 127),(R Z4540 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u63 (R u15 Z2411 15) 63),Z3578,(R (R Z4955 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5546 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7116 u92 92) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2756,Z3842⟩,⟨⟨(R u15 Z320 15),(R (R Z6003 u40 40) u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1923,(R Z7450 u85 85),Z1923,Z1923⟩,(R u108 Z3111 108),(R Z4160 u78 78)⟩,⟨⟨(R u15 Z634 15),(R (R Z6575 u40 40) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 Z2273 108),(R (R Z7779 u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3380,Z4636⟩,⟨⟨(R u84 Z952 84),(R (R Z6849 u40 40) u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u49 Z2514 49),Z3637,(R (R (R (R Z5104 u26 26) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5587 u93 93) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1763 u106 106),(R Z7219 u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2920 49),Z3883⟩,⟨⟨(R u65 Z446 65),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1975 u70 70) u118 118),Z7609,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u126 (R u94 Z3216 94) 126),(R Z4348 u87 87)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2303,(R (R (R Z7828 u40 40) u104 104) u118 118),Z2303,Z2303⟩,Z3452,(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R Z1256 u26 26),(R Z6895 u70 70),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2540 113),Z3688,(R Z5155 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z5718 u96 96) u106 106),Z146,Z146⟩,⟨Z1813,(R (R (R Z7272 u40 40) u82 82) u104 104),Z1813,Z1813⟩,Z2968,(R (R Z4004 u72 72) u93 93)⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z2087,(R Z7659 u92 92),Z2087,Z2087⟩,(R u127 Z3255 127),Z4432⟩,⟨⟨(R u15 Z759 15),(R Z6736 u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2350,Z3500,(R Z4829 u72 72)⟩,⟨⟨(R Z1390 u92 92),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2597 49),Z3745,(R (R (R Z5429 u26 26) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5530 u26 26) u90 90) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7035 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2671 u20 20),Z3800⟩,⟨⟨Z249,(R Z5838 u106 106),Z249,Z249⟩,⟨Z1886,Z7366,Z1886,Z1886⟩,(R u127 Z3062 127),Z4108⟩,⟨⟨Z593,(R Z6470 u92 92),Z593,Z593⟩,⟨Z2155,(R Z7746 u118 118),Z2155,Z2155⟩,Z3320,Z4568⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z6820 u92 92),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,(R u127 (R u79 Z2437 79) 127),Z3591,(R (R Z4970 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5555 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1723,(R (R Z7152 u40 40) u104 104),Z1723,Z1723⟩,(R (R Z2778 u22 22) u62 62),Z3854⟩,⟨⟨Z364,(R Z6030 u70 70),Z364,Z364⟩,⟨Z1931,(R Z7458 u85 85),Z1931,Z1931⟩,(R u63 Z3136 63),(R Z4174 u78 78)⟩,⟨⟨Z676,(R (R Z6602 u40 40) u104 104),Z676,Z676⟩,⟨(R u108 Z2277 108),(R (R Z7797 u40 40) u104 104),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3397,(R Z4660 u106 106)⟩,⟨⟨(R u84 Z1006 84),(R (R Z6856 u40 40) u104 104),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u49 Z2524 49),Z3644,(R (R (R Z5110 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1787,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z1787,Z1787⟩,(R u49 Z2930 49),(R Z3894 u72 72)⟩,⟨⟨(R u65 Z452 65),(R Z6098 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z2002 u40 40),(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3232 63),(R Z4364 u87 87)⟩,⟨⟨(R u79 Z743 79),(R (R Z6651 u40 40) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2326,(R (R (R Z7832 u40 40) u104 104) u118 118),Z2326,Z2326⟩,Z3460,(R (R (R (R Z4754 u26 26) u72 72) u78 78) u90 90)⟩,⟨⟨(R Z1285 u90 90),(R (R Z6907 u70 70) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2544 49),Z3706,(R Z5161 u78 78)⟩⟩,⟨⟨⟨Z156,(R (R Z5736 u96 96) u106 106),Z156,Z156⟩,⟨Z1818,(R (R (R Z7277 u40 40) u82 82) u104 104),Z1818,Z1818⟩,(R (R Z2991 u26 26) u62 62),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z512,(R (R Z6266 u40 40) u104 104),Z512,Z512⟩,⟨Z2107,(R (R (R Z7670 u40 40) u92 92) u104 104),Z2107,Z2107⟩,(R u127 Z3259 127),Z4448⟩,⟨⟨(R u15 Z763 15),(R Z6748 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2357,Z3506,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z1401,(R (R Z6999 u70 70) u118 118),Z1401,Z1401⟩,(R u113 Z2621 113),Z3758,(R (R Z5454 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5535 u26 26) u90 90) u96 96) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7047 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R Z2694 u120 120),Z3817⟩,⟨⟨Z260,(R (R Z5927 u40 40) u104 104),Z260,Z260⟩,⟨Z1897,Z7387,Z1897,Z1897⟩,Z3089,(R (R (R Z4134 u26 26) u78 78) u90 90)⟩,⟨⟨(R u108 Z606 108),(R (R Z6542 u40 40) u104 104),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2189,(R (R (R Z7752 u40 40) u104 104) u118 118),Z2189,Z2189⟩,Z3328,Z4600⟩,⟨⟨Z917,(R Z6828 u92 92),Z917,Z917⟩,Z2454,Z3616,(R (R (R Z4976 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1737,(R (R Z7157 u40 40) u104 104),Z1737,Z1737⟩,(R u63 Z2824 63),Z3863⟩,⟨⟨(R u1 Z414 1),(R (R Z6054 u70 70) u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1941,(R (R (R Z7473 u40 40) u85 85) u104 104),Z1941,Z1941⟩,(R u127 (R u126 Z3151 126) 127),(R (R (R Z4314 u26 26) u87 87) u90 90)⟩,⟨⟨(R Z696 u30 30),(R (R Z6631 u40 40) u104 104),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u108 Z2287 108),(R (R Z7802 u40 40) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3417,Z4680⟩,⟨⟨Z1038,(R (R (R Z6867 u40 40) u104 104) u118 118),Z1038,Z1038⟩,(R u113 Z2528 113),Z3661,(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5656 u93 93) u96 96) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1796,(R Z7251 u82 82),Z1796,Z1796⟩,(R u113 Z2946 113),Z3950⟩,⟨⟨Z472,(R (R Z6144 u40 40) u104 104),Z472,Z472⟩,⟨(R Z2024 u104 104),(R Z7646 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3247 63),(R (R (R Z4378 u26 26) u90 90) u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z6714 u70 70) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2330,Z3467,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96)⟩,⟨⟨Z1343,(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),Z1343,Z1343⟩,(R u49 Z2548 49),Z3719,(R (R Z5176 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5756,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1834,(R Z7291 u82 82),Z1834,Z1834⟩,Z3018,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u15 Z531 15),(R (R Z6302 u85 85) u92 92),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z2131 u106 106),(R Z7677 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3269 63),Z4464⟩,⟨⟨(R u15 Z767 15),(R Z6758 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2366,Z3536,(R (R Z4861 u72 72) u106 106)⟩,⟨⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z7009 u40 40) u70 70) u104 104),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,(R u113 Z2632 113),Z3762,(R (R Z5478 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7067,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2707 49),Z3829⟩,⟨⟨(R Z272 u22 22),Z5978,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1918,(R (R Z7430 u85 85) u92 92),Z1918,Z1918⟩,(R u108 Z3100 108),(R Z4152 u78 78)⟩,⟨⟨(R u15 Z621 15),(R Z6564 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 Z2223 108),(R Z7766 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3352,Z4616⟩,⟨⟨(R Z939 u20 20),Z6842,(R Z939 u20 20),(R Z939 u20 20)⟩,(R Z2478 u40 40),Z3620,(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5573 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1757,(R (R (R Z7181 u40 40) u82 82) u104 104),Z1757,Z1757⟩,(R (R Z2855 u87 87) u120 120),Z3875⟩,⟨⟨(R u65 Z434 65),(R Z6068 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1955,Z7597,Z1955,Z1955⟩,(R u127 Z3164 127),(R Z4332 u87 87)⟩,⟨⟨(R u15 Z728 15),(R (R Z6640 u40 40) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z7820 u40 40) u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3434,Z4704⟩,⟨⟨(R Z1151 u24 24),(R (R Z6884 u70 70) u82 82),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2533 113),Z3682,(R Z5149 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5670 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1808,(R (R (R Z7258 u40 40) u82 82) u104 104),Z1808,Z1808⟩,(R u113 Z2955 113),(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R Z484 u26 26),(R (R Z6186 u82 82) u92 92),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2029,(R Z7651 u92 92),Z2029,Z2029⟩,(R u127 Z3251 127),(R (R Z4408 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2345,Z3493,(R (R (R Z4822 u26 26) u72 72) u90 90)⟩,⟨⟨Z1366,(R (R Z6978 u70 70) u92 92),Z1366,Z1366⟩,(R u113 Z2569 113),Z3733,(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5777,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u108 Z1858 108),(R (R Z7325 u40 40) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u63 Z3025 63),Z4072⟩,⟨⟨(R u79 Z555 79),Z6412,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2141,Z7733,Z2141,Z2141⟩,(R u63 Z3273 63),(R Z4520 u96 96)⟩,⟨⟨Z811,Z6773,Z811,Z811⟩,(R u126 Z2377 126),Z3543,(R (R Z4910 u78 78) u96 96)⟩,⟨⟨Z1466,(R (R (R Z7018 u40 40) u70 70) u104 104),Z1466,Z1466⟩,(R u113 Z2636 113),Z3767,(R (R Z5513 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5519 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7031 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2664,Z3793⟩,⟨⟨(R u65 Z233 65),(R Z5798 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1871,Z7361,Z1871,Z1871⟩,(R u127 Z3050 127),Z4092⟩,⟨⟨Z582,(R Z6458 u92 92),Z582,Z582⟩,⟨Z2146,(R (R Z7741 u40 40) u104 104),Z2146,Z2146⟩,Z3317,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6790 u85 85),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u63 (R u15 Z2417 15) 63),Z3582,(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5547 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7130 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2765,Z3847⟩,⟨⟨(R u79 Z341 79),(R (R Z6004 u40 40) u104 104),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1924,(R Z7452 u85 85),Z1924,Z1924⟩,(R u108 Z3114 108),(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R u79 Z657 79),(R (R Z6576 u40 40) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 Z2274 108),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3392,(R Z4640 u120 120)⟩,⟨⟨(R Z969 u87 87),Z6850,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u49 Z2515 49),Z3639,(R (R (R Z5105 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z5598 u96 96),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1770,(R (R (R Z7220 u40 40) u82 82) u104 104),Z1770,Z1770⟩,(R u49 Z2921 49),Z3884⟩,⟨⟨(R u65 Z447 65),(R Z6078 u70 70),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z7612 u40 40) u104 104),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u126 (R u94 Z3219 94) 126),(R Z4352 u87 87)⟩,⟨⟨(R u15 Z737 15),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2304,(R (R Z7829 u40 40) u104 104),Z2304,Z2304⟩,Z3455,(R (R (R Z4737 u26 26) u72 72) u90 90)⟩,⟨⟨(R Z1259 u26 26),(R Z6897 u70 70),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2541,Z3697,(R (R Z5158 u78 78) u106 106)⟩⟩,⟨⟨⟨Z150,(R (R Z5722 u96 96) u120 120),Z150,Z150⟩,⟨Z1814,(R (R (R Z7274 u40 40) u82 82) u104 104),Z1814,Z1814⟩,(R (R Z2987 u26 26) u62 62),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6210 u82 82),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z2089,(R (R (R Z7660 u40 40) u92 92) u104 104),Z2089,Z2089⟩,(R u127 Z3256 127),Z4436⟩,⟨⟨(R u15 Z760 15),(R (R Z6741 u40 40) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2352,Z3501,(R (R (R Z4838 u72 72) u93 93) u96 96)⟩,⟨⟨(R Z1392 u92 92),(R Z6995 u70 70),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2598 49),Z3746,(R (R Z5432 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5532 u26 26) u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7041 u82 82) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u84 Z2682 84),Z3810⟩,⟨⟨Z251,(R Z5843 u106 106),Z251,Z251⟩,⟨Z1893,Z7369,Z1893,Z1893⟩,(R u127 Z3063 127),(R Z4112 u120 120)⟩,⟨⟨(R u108 Z595 108),(R (R Z6486 u92 92) u118 118),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z2156,(R (R Z7748 u40 40) u104 104),Z2156,Z2156⟩,Z3324,Z4576⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R Z6822 u40 40) u92 92) u104 104),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u127 (R u79 Z2443 79) 127),Z3613,(R (R Z4971 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5556 u26 26) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1727,(R (R Z7154 u40 40) u104 104),Z1727,Z1727⟩,Z2806,Z3858⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6040 u70 70),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1932,(R Z7460 u85 85),Z1932,Z1932⟩,(R u63 Z3137 63),(R Z4176 u78 78)⟩,⟨⟨Z689,(R (R Z6603 u40 40) u104 104),Z689,Z689⟩,⟨(R u108 Z2278 108),(R (R Z7799 u40 40) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3399,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z6863 u40 40) u104 104),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R u113 Z2525 113),Z3647,(R (R (R Z5111 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5622 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1788,(R (R Z7234 u82 82) u92 92),Z1788,Z1788⟩,(R u49 Z2932 49),(R Z3902 u78 78)⟩,⟨⟨Z455,(R Z6102 u82 82),Z455,Z455⟩,⟨Z2015,(R (R Z7617 u40 40) u104 104),Z2015,Z2015⟩,(R u63 Z3235 63),(R (R Z4370 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R Z6652 u40 40) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2327,(R Z7849 u118 118),Z2327,Z2327⟩,Z3462,(R (R (R Z4757 u72 72) u78 78) u96 96)⟩,⟨⟨(R (R Z1286 u90 90) u93 93),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,(R u49 Z2545 49),Z3708,(R Z5168 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5747 u96 96) u120 120),Z159,Z159⟩,⟨Z1821,(R Z7279 u82 82),Z1821,Z1821⟩,(R u126 Z2992 126),(R Z4028 u72 72)⟩,⟨⟨(R u15 Z518 15),(R (R Z6267 u40 40) u104 104),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2108,(R (R (R (R Z7671 u40 40) u92 92) u104 104) u118 118),Z2108,Z2108⟩,(R u127 Z3260 127),Z4452⟩,⟨⟨(R u15 Z764 15),(R Z6754 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2359,Z3517,(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨Z1404,(R Z7000 u70 70),Z1404,Z1404⟩,(R u113 Z2622 113),Z3759,(R (R Z5455 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1631 u24 24),(R Z7049 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2701 49),Z3823⟩,⟨⟨Z262,(R Z5954 u70 70),Z262,Z262⟩,⟨Z1899,Z7396,Z1899,Z1899⟩,(R Z3092 u44 44),(R Z4140 u78 78)⟩,⟨⟨(R u108 Z609 108),(R (R Z6543 u40 40) u104 104),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z2212 u44 44),(R (R Z7753 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3335,Z4604⟩,⟨⟨Z934,Z6839,Z934,Z934⟩,(R (R Z2475 u40 40) u44 44),Z3617,(R (R Z4977 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1750,Z7160,Z1750,Z1750⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨(R u1 Z415 1),(R Z6062 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1942,(R Z7487 u85 85),Z1942,Z1942⟩,(R u127 (R u126 Z3152 126) 127),(R Z4320 u87 87)⟩,⟨⟨(R Z697 u30 30),(R (R Z6632 u40 40) u104 104),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 Z2288 108),Z7804,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3418,(R Z4684 u120 120)⟩,⟨⟨(R Z1046 u22 22),(R (R Z6868 u40 40) u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2530 113),Z3665,(R (R (R Z5141 u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5659 u93 93) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1797,(R Z7253 u82 82),Z1797,Z1797⟩,(R u113 Z2947 113),Z3954⟩,⟨⟨(R Z480 u26 26),Z6148,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z2025 u104 104),(R Z7648 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3248 127),(R (R (R Z4379 u26 26) u90 90) u96 96)⟩,⟨⟨(R u79 Z748 79),(R Z6721 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2339,Z3488,(R (R (R Z4816 u26 26) u72 72) u90 90)⟩,⟨⟨Z1349,(R (R (R Z6964 u40 40) u70 70) u104 104),Z1349,Z1349⟩,(R u49 Z2549 49),Z3721,(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5757,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u108 Z1846 108),(R (R Z7292 u82 82) u118 118),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u63 Z3019 63),(R Z4044 u72 72)⟩,⟨⟨(R u79 Z544 79),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z2133 u106 106),(R (R Z7683 u92 92) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3270 63),(R Z4476 u93 93)⟩,⟨⟨(R u15 Z768 15),(R Z6761 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2369 u62 62),Z3539,(R Z4866 u72 72)⟩,⟨⟨(R (R Z1418 u20 20) u26 26),(R Z7012 u70 70),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R u113 Z2633 113),Z3763,(R (R (R Z5510 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7070 u85 85) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3830⟩,⟨⟨Z300,(R Z5982 u92 92),Z300,Z300⟩,⟨Z1919,(R (R Z7433 u85 85) u92 92),Z1919,Z1919⟩,(R u108 Z3105 108),(R Z4154 u78 78)⟩,⟨⟨(R u15 Z622 15),Z6566,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 Z2224 108),(R (R Z7769 u40 40) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3357,(R Z4624 u106 106)⟩,⟨⟨(R Z940 u20 20),Z6844,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2479 u40 40) u44 44),Z3632,(R Z5022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1759 u106 106),(R (R Z7192 u82 82) u85 85),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2883 u24 24) u40 40),Z3880⟩,⟨⟨(R u65 Z437 65),(R Z6070 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7598 u40 40) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 Z3209 126),(R Z4336 u87 87)⟩,⟨⟨(R u15 Z730 15),(R (R Z6642 u40 40) u104 104),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3437,(R Z4712 u120 120)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6889 u70 70) u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2534 113),Z3683,(R (R Z5150 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5708 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1809,(R Z7262 u82 82),Z1809,Z1809⟩,(R u113 Z2956 113),(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨(R Z485 u26 26),(R Z6198 u82 82),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2083,(R (R (R Z7653 u40 40) u92 92) u104 104),Z2083,Z2083⟩,(R u127 Z3252 127),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨(R u79 Z754 79),(R Z6728 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2347,Z3495,(R (R (R Z4824 u26 26) u72 72) u90 90)⟩,⟨⟨Z1382,(R (R Z6981 u70 70) u92 92),Z1382,Z1382⟩,(R u113 Z2570 113),Z3735,(R (R (R Z5422 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5781,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u108 Z1859 108),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u63 Z3035 63),(R Z4080 u96 96)⟩,⟨⟨(R u79 Z557 79),(R (R Z6422 u40 40) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2142,(R (R Z7734 u40 40) u104 104),Z2142,Z2142⟩,(R u63 Z3274 63),(R Z4522 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6778,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u126 Z2382 126),Z3553,(R Z4911 u78 78)⟩,⟨⟨Z1467,(R (R (R Z7019 u40 40) u70 70) u104 104),Z1467,Z1467⟩,Z2647,Z3769,(R (R (R Z5514 u26 26) u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5521 u26 26) u90 90) u93 93) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7032 u70 70) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2669 u20 20),Z3794⟩,⟨⟨(R u65 Z238 65),(R Z5800 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1873,(R (R Z7363 u40 40) u104 104),Z1873,Z1873⟩,(R u127 Z3051 127),Z4098⟩,⟨⟨(R Z588 u44 44),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2153,Z7742,Z2153,Z2153⟩,Z3318,(R Z4548 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6811 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u63 (R u15 Z2420 15) 63),Z3585,(R (R (R Z4968 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5551 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7138 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2775 u22 22) u62 62),Z3848⟩,⟨⟨(R u79 Z344 79),(R Z6022 u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1929,(R (R (R Z7454 u40 40) u85 85) u104 104),Z1929,Z1929⟩,(R Z3119 u92 92),(R Z4168 u78 78)⟩,⟨⟨(R u79 Z659 79),Z6580,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 Z2275 108),(R (R Z7781 u40 40) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3394,(R Z4652 u106 106)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z6854 u118 118),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u49 Z2518 49),Z3641,(R (R (R Z5106 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5599 u96 96),Z88,Z88⟩,⟨Z1773,(R Z7223 u82 82),Z1773,Z1773⟩,(R u49 Z2927 49),Z3885⟩,⟨⟨(R u65 Z449 65),(R Z6086 u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1977,(R (R Z7614 u40 40) u104 104),Z1977,Z1977⟩,(R u126 (R u94 Z3222 94) 126),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2318,(R (R (R Z7830 u40 40) u104 104) u118 118),Z2318,Z2318⟩,Z3456,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6900 u70 70),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u49 Z2542 49),Z3701,(R Z5159 u78 78)⟩⟩,⟨⟨⟨Z152,(R Z5723 u96 96),Z152,Z152⟩,⟨Z1815,(R (R (R Z7275 u40 40) u82 82) u104 104),Z1815,Z1815⟩,(R Z2989 u26 26),(R Z4012 u72 72)⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z6226 u82 82) u118 118),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z2099,(R (R (R Z7667 u40 40) u92 92) u104 104),Z2099,Z2099⟩,(R u127 Z3257 127),Z4440⟩,⟨⟨(R u15 Z761 15),(R Z6746 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2353,Z3503,(R (R Z4839 u72 72) u93 93)⟩,⟨⟨Z1393,(R Z6997 u70 70),Z1393,Z1393⟩,(R u49 Z2609 49),Z3749,(R Z5434 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5533 u26 26) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z7043 u82 82),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u84 Z2688 84),Z3811⟩,⟨⟨Z256,(R Z5848 u106 106),Z256,Z256⟩,⟨Z1894,(R (R Z7380 u40 40) u104 104),Z1894,Z1894⟩,Z3071,Z4116⟩,⟨⟨(R u108 Z600 108),(R Z6490 u92 92),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z2158 u44 44),(R (R Z7750 u40 40) u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3325,(R Z4580 u120 120)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6823 u92 92),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3614,(R (R (R Z4972 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5557 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1735,(R (R Z7155 u40 40) u104 104),Z1735,Z1735⟩,(R u63 Z2814 63),Z3860⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z6042 u70 70) u85 85),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1933,(R (R (R Z7471 u40 40) u85 85) u104 104),Z1933,Z1933⟩,(R u63 Z3139 63),(R (R Z4180 u78 78) u120 120)⟩,⟨⟨(R Z694 u30 30),(R (R Z6604 u40 40) u104 104),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 Z2285 108),(R (R Z7800 u40 40) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3403,(R Z4668 u106 106)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z6865 u40 40) u104 104),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,(R u113 Z2526 113),Z3649,(R (R (R Z5113 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5653 u93 93) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1789,(R Z7248 u82 82),Z1789,Z1789⟩,(R u113 Z2940 113),(R Z3930 u96 96)⟩,⟨⟨Z459,(R (R Z6142 u40 40) u104 104),Z459,Z459⟩,⟨Z2016,(R Z7643 u92 92),Z2016,Z2016⟩,(R u63 Z3237 63),(R (R (R Z4374 u26 26) u90 90) u93 93)⟩,⟨⟨(R u79 Z745 79),Z6672,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2328,(R Z7852 u118 118),Z2328,Z2328⟩,Z3464,(R (R Z4764 u72 72) u78 78)⟩,⟨⟨(R Z1287 u93 93),(R (R Z6913 u70 70) u82 82),(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R u49 Z2546 49),Z3710,(R (R Z5173 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5750 u96 96) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1822,(R (R Z7288 u82 82) u118 118),Z1822,Z1822⟩,(R u126 Z3002 126),(R Z4032 u72 72)⟩,⟨⟨(R u15 Z519 15),(R (R Z6268 u40 40) u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2109,(R (R (R Z7672 u40 40) u92 92) u104 104),Z2109,Z2109⟩,(R u127 Z3261 127),Z4456⟩,⟨⟨(R u15 Z765 15),(R Z6755 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2361,Z3521,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨Z1413,(R (R (R Z7002 u40 40) u70 70) u104 104),Z1413,Z1413⟩,(R u113 Z2623 113),Z3760,(R (R Z5460 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1659,Z7058,Z1659,Z1659⟩,(R u49 Z2705 49),Z3826⟩,⟨⟨(R Z268 u22 22),(R Z5962 u82 82),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1901,(R (R Z7426 u85 85) u92 92),Z1901,Z1901⟩,(R Z3094 u44 44),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R Z612 u92 92),(R (R Z6544 u40 40) u104 104),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z2214 u44 44),Z7763,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3341,Z4608⟩,⟨⟨Z937,Z6840,Z937,Z937⟩,(R (R Z2476 u40 40) u44 44),Z3618,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1751,(R Z7178 u82 82),Z1751,Z1751⟩,(R u127 Z2846 127),Z3866⟩,⟨⟨(R u1 Z426 1),(R Z6064 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1943,(R (R (R Z7571 u40 40) u92 92) u104 104),Z1943,Z1943⟩,(R u127 (R u126 Z3153 126) 127),(R (R Z4324 u87 87) u93 93)⟩,⟨⟨(R u15 Z726 15),(R (R Z6638 u40 40) u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z7813 u118 118),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3420,Z4696⟩,⟨⟨(R Z1048 u22 22),(R Z6881 u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2531 113),Z3670,(R (R Z5144 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5660 u93 93) u96 96) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1799,(R Z7254 u82 82),Z1799,Z1799⟩,(R u113 Z2952 113),(R Z3976 u72 72)⟩,⟨⟨(R Z482 u26 26),(R Z6162 u118 118),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z2027 u104 104),(R Z7649 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3249 127),(R (R Z4386 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6722 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2342,Z3489,(R (R (R Z4817 u26 26) u72 72) u90 90)⟩,⟨⟨Z1356,(R (R Z6972 u70 70) u92 92),Z1356,Z1356⟩,(R u49 Z2550 49),Z3722,(R Z5183 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5769 u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u108 Z1852 108),(R Z7297 u85 85),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u63 Z3023 63),(R Z4052 u78 78)⟩,⟨⟨(R u79 Z545 79),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z2134 u106 106),(R Z7686 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3271 63),(R Z4480 u93 93)⟩,⟨⟨(R u79 Z791 79),(R Z6763 u82 82),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2370,Z3540,(R (R Z4869 u72 72) u106 106)⟩,⟨⟨(R (R Z1420 u20 20) u26 26),(R (R Z7014 u70 70) u118 118),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,(R u113 Z2634 113),Z3764,(R (R Z5511 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5542 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7100 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2738 113),Z3831⟩,⟨⟨(R u15 Z308 15),Z5990,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1920,(R Z7444 u85 85),Z1920,Z1920⟩,Z3108,(R Z4156 u78 78)⟩,⟨⟨(R u15 Z630 15),Z6568,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2230,(R (R Z7776 u40 40) u104 104),Z2230,Z2230⟩,Z3375,Z4628⟩,⟨⟨(R Z941 u20 20),(R Z6846 u118 118),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u108 Z2493 108),Z3633,(R Z5037 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5582 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1760 u106 106),(R (R Z7193 u82 82) u85 85),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2884 u24 24) u40 40),Z3881⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z7601,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u126 (R u94 Z3210 94) 126),(R Z4340 u87 87)⟩,⟨⟨(R u15 Z731 15),(R (R Z6643 u40 40) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z7822 u40 40) u104 104),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3439,Z4716⟩,⟨⟨(R Z1154 u24 24),(R Z6891 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2535 113),Z3684,(R Z5152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5710 u96 96) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1810,(R Z7264 u82 82),Z1810,Z1810⟩,(R u113 Z2958 113),(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z2084,(R Z7654 u92 92),Z2084,Z2084⟩,(R u127 Z3253 127),(R Z4424 u93 93)⟩,⟨⟨(R u79 Z757 79),(R (R Z6729 u70 70) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2348,Z3496,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R Z1388 u92 92),(R Z6992 u70 70),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2575 113),Z3738,(R (R (R (R Z5424 u26 26) u87 87) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5786 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1860,Z7353,Z1860,Z1860⟩,(R u63 Z3037 63),Z4084⟩,⟨⟨Z565,(R (R Z6423 u40 40) u104 104),Z565,Z565⟩,⟨Z2143,Z7735,Z2143,Z2143⟩,(R u127 (R u126 Z3291 126) 127),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6783 u85 85),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u126 Z2388 126),Z3555,(R (R Z4914 u78 78) u106 106)⟩,⟨⟨(R Z1470 u30 30),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2652,Z3771,(R (R Z5515 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5525 u26 26) u90 90) u93 93) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7034 u70 70) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2670 u20 20),Z3799⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z5807,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1885,Z7364,Z1885,Z1885⟩,(R u127 Z3057 127),Z4100⟩,⟨⟨(R Z590 u44 44),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2154,Z7744,Z2154,Z2154⟩,Z3319,(R Z4564 u106 106)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z6819 u92 92),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,(R u63 (R u15 Z2421 15) 63),Z3589,(R (R Z4969 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5552 u26 26) u90 90) u106 106),Z35,Z35⟩,⟨Z1712,(R (R Z7145 u40 40) u104 104),Z1712,Z1712⟩,(R Z2776 u22 22),Z3849⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6028,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1930,(R Z7455 u85 85),Z1930,Z1930⟩,Z3124,(R Z4172 u78 78)⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z6600,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u108 Z2276 108),(R Z7794 u118 118),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3395,(R Z4656 u106 106)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6855,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u49 Z2522 49),Z3642,(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5601 u96 96) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1786,(R (R Z7229 u82 82) u92 92),Z1786,Z1786⟩,(R u49 Z2929 49),Z3886⟩,⟨⟨(R u65 Z450 65),(R (R Z6096 u70 70) u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2001 u40 40),(R (R Z7615 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u126 (R Z3224 u118 118) 126),(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R u79 Z742 79),(R (R Z6650 u40 40) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2319,(R (R Z7831 u40 40) u104 104),Z2319,Z2319⟩,Z3458,(R Z4747 u72 72)⟩,⟨⟨(R (R Z1283 u90 90) u93 93),(R (R (R Z6905 u70 70) u82 82) u92 92),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,(R u49 Z2543 49),Z3703,(R Z5160 u78 78)⟩⟩,⟨⟨⟨Z154,(R (R (R Z5735 u96 96) u106 106) u120 120),Z154,Z154⟩,⟨Z1817,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z1817,Z1817⟩,(R (R Z2990 u26 26) u62 62),(R Z4016 u72 72)⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R Z6230 u82 82),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z2104,(R (R (R Z7669 u40 40) u92 92) u104 104),Z2104,Z2104⟩,(R u127 Z3258 127),(R Z4444 u106 106)⟩,⟨⟨(R u15 Z762 15),Z6747,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2355,Z3505,(R (R Z4845 u72 72) u93 93)⟩,⟨⟨Z1400,(R Z6998 u70 70),Z1400,Z1400⟩,(R u49 Z2610 49),Z3756,(R (R (R Z5443 u87 87) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1629 u30 30),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u84 Z2693 84),Z3813⟩,⟨⟨Z258,(R Z5869 u120 120),Z258,Z258⟩,⟨Z1896,(R (R (R Z7381 u40 40) u104 104) u118 118),Z1896,Z1896⟩,Z3086,(R (R Z4132 u78 78) u87 87)⟩,⟨⟨(R u108 Z604 108),Z6536,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z2162 u44 44),(R (R Z7751 u40 40) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3326,(R Z4596 u106 106)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6826 u92 92),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3615,(R (R Z4975 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1736,(R (R (R Z7156 u40 40) u104 104) u118 118),Z1736,Z1736⟩,(R u63 Z2815 63),Z3861⟩,⟨⟨Z406,(R Z6050 u70 70),Z406,Z406⟩,⟨Z1934,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z1934,Z1934⟩,(R u63 Z3140 63),(R Z4184 u78 78)⟩,⟨⟨(R Z695 u30 30),(R (R Z6630 u40 40) u104 104),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 Z2286 108),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3412,Z4676⟩,⟨⟨Z1037,(R (R Z6866 u40 40) u104 104),Z1037,Z1037⟩,(R u113 Z2527 113),Z3651,(R Z5117 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5654 u93 93) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1791,(R (R (R Z7250 u40 40) u82 82) u104 104),Z1791,Z1791⟩,(R u113 Z2943 113),Z3934⟩,⟨⟨Z466,(R (R Z6143 u40 40) u104 104),Z466,Z466⟩,⟨Z2022,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2022,Z2022⟩,(R u63 Z3241 63),(R (R (R Z4377 u26 26) u90 90) u96 96)⟩,⟨⟨(R u79 Z746 79),(R Z6713 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2329,Z3465,(R (R (R Z4813 u26 26) u72 72) u90 90)⟩,⟨⟨Z1341,(R (R (R Z6925 u40 40) u70 70) u104 104),Z1341,Z1341⟩,(R u49 Z2547 49),Z3718,(R (R Z5174 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5754 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1828,(R (R Z7290 u82 82) u118 118),Z1828,Z1828⟩,(R (R Z3015 u90 90) u106 106),(R Z4036 u72 72)⟩,⟨⟨(R u15 Z525 15),(R Z6298 u85 85),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z2130 u106 106),(R (R Z7676 u92 92) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3263 127),(R Z4460 u120 120)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2363,Z3524,(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R (R Z1415 u20 20) u26 26),(R Z7006 u70 70),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,(R u113 Z2624 113),Z3761,(R (R Z5462 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2706 49),Z3828⟩,⟨⟨(R Z270 u22 22),(R Z5970 u85 85),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1905,(R (R (R (R Z7427 u40 40) u85 85) u92 92) u104 104),Z1905,Z1905⟩,(R Z3096 u44 44),(R (R Z4148 u78 78) u96 96)⟩,⟨⟨Z618,Z6548,Z618,Z618⟩,⟨(R u108 Z2217 108),(R Z7764 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3351,(R Z4612 u120 120)⟩,⟨⟨(R Z938 u20 20),(R (R Z6841 u40 40) u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2477 u44 44),Z3619,(R (R Z5005 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1754,(R Z7179 u82 82),Z1754,Z1754⟩,(R u127 Z2849 127),Z3868⟩,⟨⟨Z429,(R Z6066 u70 70),Z429,Z429⟩,⟨Z1944,(R (R Z7590 u40 40) u104 104),Z1944,Z1944⟩,(R u127 Z3162 127),(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R u15 Z727 15),(R (R Z6639 u40 40) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z7819 u40 40) u104 104),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3432,(R Z4700 u120 120)⟩,⟨⟨Z1141,Z6882,Z1141,Z1141⟩,(R u113 Z2532 113),Z3680,(R Z5148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5665 u93 93) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1800,(R (R Z7255 u82 82) u118 118),Z1800,Z1800⟩,(R u113 Z2953 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R Z483 u26 26),(R Z6182 u82 82),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z2028 u104 104),(R (R Z7650 u92 92) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3250 127),(R (R Z4402 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),(R Z6723 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2344,Z3491,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106)⟩,⟨⟨Z1361,(R (R (R (R Z6975 u40 40) u70 70) u92 92) u104 104),Z1361,Z1361⟩,(R u49 Z2551 49),Z3724,(R (R (R Z5418 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5772 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u108 Z1853 108),(R Z7298 u85 85),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u63 Z3024 63),(R Z4064 u87 87)⟩,⟨⟨(R u79 Z550 79),Z6410,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2135,(R (R Z7687 u92 92) u118 118),Z2135,Z2135⟩,(R u63 Z3272 63),(R Z4518 u96 96)⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),Z6769,(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,Z2376,Z3542,(R (R (R Z4907 u26 26) u78 78) u90 90)⟩,⟨⟨Z1464,(R (R (R Z7016 u40 40) u70 70) u104 104),Z1464,Z1464⟩,(R u113 Z2635 113),Z3765,(R (R Z5512 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5544 u26 26) u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2743 113),Z3832⟩,⟨⟨(R u15 Z309 15),(R (R Z6002 u40 40) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1922,(R (R (R Z7446 u40 40) u85 85) u104 104),Z1922,Z1922⟩,(R u108 Z3109 108),(R Z4158 u78 78)⟩,⟨⟨(R u15 Z632 15),(R (R Z6574 u40 40) u104 104),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2241,(R (R Z7778 u40 40) u104 104),Z2241,Z2241⟩,Z3378,Z4632⟩,⟨⟨(R u84 Z951 84),Z6847,(R u84 Z951 84),(R u84 Z951 84)⟩,(R Z2504 u104 104),Z3635,(R (R (R Z5102 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1762 u106 106),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2912,Z3882⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z7605 u40 40) u104 104),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u126 (R u94 Z3213 94) 126),(R (R Z4344 u87 87) u106 106)⟩,⟨⟨(R u15 Z732 15),(R (R Z6644 u40 40) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2295,(R (R Z7827 u40 40) u104 104),Z2295,Z2295⟩,Z3451,(R Z4724 u120 120)⟩,⟨⟨Z1235,(R (R (R Z6894 u40 40) u70 70) u104 104),Z1235,Z1235⟩,(R u113 Z2537 113),Z3686,(R Z5153 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5715 u96 96),Z141,Z141⟩,⟨Z1812,(R (R (R Z7265 u40 40) u82 82) u104 104),Z1812,Z1812⟩,Z2965,(R Z4000 u72 72)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z2086,(R Z7657 u92 92),Z2086,Z2086⟩,(R u127 Z3254 127),(R Z4428 u96 96)⟩,⟨⟨Z758,(R Z6731 u82 82),Z758,Z758⟩,Z2349,Z3498,(R Z4828 u72 72)⟩,⟨⟨(R Z1389 u92 92),(R Z6993 u70 70),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2594,Z3739,(R (R (R Z5427 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5796 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u108 Z1864 108),(R (R Z7355 u40 40) u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u127 Z3045 127),Z4086⟩,⟨⟨Z573,(R (R Z6424 u40 40) u104 104),Z573,Z573⟩,⟨Z2144,Z7737,Z2144,Z2144⟩,(R u127 (R u126 Z3293 126) 127),(R Z4536 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6784 u85 85),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R Z2396 u78 78) u106 106),Z3572,(R (R (R Z4952 u26 26) u87 87) u90 90)⟩,⟨⟨(R Z1471 u30 30),(R (R (R Z7021 u40 40) u70 70) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2653,Z3773,(R (R Z5517 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17646 ok17646)
