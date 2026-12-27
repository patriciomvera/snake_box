import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s37081 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490073) (lf 846767993437601800) (lf 90117)) (node (lf 1269903) (lf 983107) (lf 6936777503711955402790) (lf 1269903)) (node (lf 11658630518499585720348) (lf 131953073193006) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 13282196222757368004648) (lf 990873288258060308) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1006739467) (lf 3260741) (lf 7453151215494289850380) (lf 1006739467)) (node (lf 57728185999397) (lf 102264245534736) (lf 8117477217419641045042) (lf 57728185999397)) (node (lf 58829979623499) (lf 6862999539014284247086) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723052) (lf 1062954526560845862) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1319057) (lf 3457393) (lf 1098955282677825548) (lf 1319057)) (node (lf 31339638579221) (lf 983064) (lf 115455700910148) (lf 31339638579221)) (node (lf 2007189) (lf 1135026961187274842) (lf 2007189) (lf 2007189)) (node (lf 13872528070710125199416) (lf 105015977476156) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 13087211544) (lf 8707773011286746021908) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 864776896805077020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348640) (lf 1004384090159480844) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 909407) (lf 1098989372571549770) (lf 909407) (lf 909407)))) (node (node (node (lf 1204359) (lf 3260709) (lf 97861098684424) (lf 1204359)) (node (lf 6509830161) (lf 107214598144054) (lf 8707773021182350671910) (lf 6509830161)) (node (lf 9298023808194401697948) (lf 12214435894) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846250187) (lf 1004400584444756004) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3457359) (lf 6789149493632830849036) (lf 13624369291)) (node (lf 1433647) (lf 837748701971038224) (lf 9002857885863061717048) (lf 1433647)) (node (lf 51132458688581) (lf 98961818484788) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332403) (lf 122606955855914) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 3187075) (lf 747678908983590932) (lf 14161207443)) (node (lf 64325524299797) (lf 102259682131992) (lf 64325524299797) (lf 64325524299797)) (node (lf 50033349713947) (lf 122609640030271) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 1062954528037240892) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 1080971123422527516) (lf 747687705076613156) (lf 18143888187405)) (node (lf 31339638497305) (lf 12080021544) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 76972189843468) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 1062972122370768988) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 103358656905224) (lf 2483200005)) (node (lf 10773348927599102173218) (lf 119859854393430) (lf 9002857878166480322602) (lf 10773348927599102173218)) (node (lf 96718788228421268288241696) (lf 113262583201856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091621) (lf 1004418176631062564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79174300680324) (lf 3440987) (lf 9002812825677532119052) (lf 79174300680324)) (node (lf 16174817455) (lf 1134986279256850448) (lf 945859281344299068) (lf 16174817455)) (node (lf 43435743043599) (lf 105559559340096) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 945860937054306354) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12147925139) (lf 107214597963811) (lf 7453286327881157722132) (lf 12147925139)) (node (lf 134702591025317) (lf 138546787581976) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675162) (lf 122607492284424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 120952655151172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230797) (lf 138551552344104) (lf 7453313358275015016484) (lf 121506572230797)) (node (lf 67624059232307) (lf 98961147199528) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852597349) (lf 1062954524816015372) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 828739301008310280) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1062960569982205960) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 7453331380370105925682) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 131955220676686) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 860288695038050342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745222795) (lf 3228003) (lf 990868890010025996) (lf 11745222795)) (node (lf 63225878437907) (lf 5100601368) (lf 990895279094595644) (lf 63225878437907)) (node (lf 63228026183699) (lf 119854821228620) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 122607895085112) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1335320) (lf 7748479269057321205780) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 10469769244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12839492374438441861148) (lf 115455096930312) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 122610311200838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 622659) (lf 1098968476817063972) (lf 270363)) (node (lf 7010609527555859234970) (lf 6443073576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 846758098034458644) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 81370839941128) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3473693) (lf 1062940778772611080) (lf 90119)) (node (lf 1826967) (lf 16913031292) (lf 828753595465138214) (lf 1826967)) (node (lf 106115557187765) (lf 102266661453876) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315742795) (lf 1062954525352886292) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3211591) (lf 6125057699778824273932) (lf 2885804043)) (node (lf 58827831894059) (lf 119856431841296) (lf 8707809056576439468082) (lf 58827831894059)) (node (lf 58829174300683) (lf 6863008549512073887796) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974511) (lf 1004403883382341674) (lf 1974511) (lf 1974511))) (node (node (lf 3422724115) (lf 3178869) (lf 6789140490831622602772) (lf 3422724115)) (node (lf 64325524299827) (lf 98961147199512) (lf 134148204068932) (lf 64325524299827)) (node (lf 47834326425623) (lf 1135039055815180400) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 909830485197799484) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 10940022812) (lf 9002956945263654748180) (lf 14698127515)) (node (lf 31339772813353) (lf 85769960652828) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1004423677276291154) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3211559) (lf 97863514603528) (lf 1597579)) (node (lf 12953329809) (lf 107214866661434) (lf 6936777505910978658346) (lf 12953329809)) (node (lf 1564735) (lf 12214599734) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 1004406082002976804) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143932939) (lf 3195219) (lf 8707610877302113878028) (lf 42333143932939)) (node (lf 61026049777679) (lf 864770299735310352) (lf 101162049634360) (lf 61026049777679)) (node (lf 51132458688525) (lf 981883681256456244) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662547) (lf 860288695843356722) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 3416479) (lf 6789167512429386874900) (lf 1220629)) (node (lf 101716973740181) (lf 105561169854488) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 76972189384712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 1099000917242314812) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537050976269) (lf 1335336) (lf 7453250307880231714852) (lf 33537050976269)) (node (lf 66524816023593) (lf 622632) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 909832137485139980) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 129757338239080) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 990895278289027080) (lf 11074117765)) (node (lf 98967120789636) (lf 1135026965952036954) (lf 1098971775351947306) (lf 98967120789636)) (node (lf 141300197728441) (lf 12885884992) (lf 141300197728441) (lf 141300197728441)) (node (lf 138554573168874) (lf 105014367158308) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1171471) (lf 3244381) (lf 7748461250260765179916) (lf 1171471)) (node (lf 16107700398) (lf 819740897712504856) (lf 1098981670956597308) (lf 16107700398)) (node (lf 12322920488879339913230) (lf 105559559422016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 105015306682418) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147925125) (lf 107212047581200) (lf 9002812830075578630164) (lf 12147925125)) (node (lf 134702859460757) (lf 85768349745180) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332555817037) (lf 103358321360904) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245789) (lf 14966128708) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 12080021539) (lf 9002839860469435924516) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 98962489376808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 1098955282677751820) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 945832893064773640) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3326269) (lf 1062970465587003400) (lf 13745036271623)) (node (lf 819750800901554310) (lf 702640713149677584) (lf 8707709977384637136946) (lf 819750800901554310)) (node (lf 1459221259480481796) (lf 16107044950) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 105014501081126) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3178857) (lf 990868890010042380) (lf 1187857)) (node (lf 102816619602099) (lf 8053391384) (lf 1098981670956892220) (lf 102816619602099)) (node (lf 12470512453668770955282) (lf 138546787385420) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986798647) (lf 1004418177973239864) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 107214463729688) (lf 9002857866071852417044) (lf 31337759285257)) (node (lf 101717107957927) (lf 6715425576528734748700) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 122610311200776) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 129749620613190) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221199) (lf 1335382) (lf 8707773020082839044132) (lf 221199)) (node (lf 9224227823600260169882) (lf 113256140750888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 105013293121556) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 765702099425329160) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 846770192460890120) (lf 286739)) (node (lf 2214830105) (lf 107214061273134) (lf 846767993974652966) (lf 2214830105)) (node (lf 139100906021045) (lf 12080300084) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255266891) (lf 1098983322371915796) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3342663) (lf 738667309266403340) (lf 5033517067)) (node (lf 90068884532267569981440010) (lf 6862972500923845558288) (lf 1062947375842918450) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 7084387492795500675124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 122606955561002) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 3309941) (lf 8117306064141126238228) (lf 3422773267)) (node (lf 33538930286629) (lf 1080962874132037656) (lf 990902975675990090) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 105014367084580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 1004418178241675324) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 9003074038853966594068) (lf 14698111115)) (node (lf 35737953558553) (lf 85769960734748) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 1062964973599031378) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3244331) (lf 101159633616904) (lf 1089541)) (node (lf 352291) (lf 113254932774947) (lf 9002812842170206535722) (lf 352291)) (node (lf 516143) (lf 105565599039546) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 105014366879780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887580933094851559428) (lf 3342675) (lf 9002776796880513089548) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 79171280273424) (lf 8707773031077955321912) (lf 11745452199)) (node (lf 59928551661581) (lf 837769594302578742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 97861098790962) (lf 16846315731) (lf 16846315731))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 8117333085738890510356) (lf 83417800140907063963435012)) (node (lf 134702859460787) (lf 8053686296) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510733373595) (lf 122605478772744) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 111055641018431) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 107214463729704) (lf 801730898189238308) (lf 85835946946058649289785356)) (node (lf 105565532897460) (lf 786472) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 1099008064269221996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 4698177544) (lf 1006706695)) (node (lf 1026919682161262724) (lf 79167521751056) (lf 8707773023381373927466) (lf 1026919682161262724)) (node (lf 17248559289) (lf 14630469708) (lf 17248559289) (lf 17248559289)) (node (lf 7584211051) (lf 1062972118612672548) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3408225) (lf 9002839847275296391180) (lf 5301739535)) (node (lf 16107700368) (lf 85768349646872) (lf 8117477222917199183932) (lf 16107700368)) (node (lf 1974479) (lf 1135012667536113728) (lf 1974479) (lf 1974479)) (node (lf 16980549861) (lf 1098976173398417458) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 13087408144) (lf 7453313349478921994260) (lf 1677910023)) (node (lf 9002857885867424759956) (lf 98966515908636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133398229021) (lf 6375899144) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067049149) (lf 134153237332036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 12215148598) (lf 8117414159328276348964) (lf 121508719730837)) (node (lf 138001394393267) (lf 105558217064488) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 860278798225293332) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1098955282677071880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541129293829) (lf 3440961) (lf 1099008059235991560) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 810727101253877776) (lf 945853783786160178) (lf 8486322024707295297670)) (node (lf 12027736550504854511682) (lf 14630715482) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 1004413778718703654) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 909804097522712588) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 12482723864) (lf 120952453644356) (lf 6863008549520194945170)) (node (lf 1810643) (lf 981897976518230094) (lf 1810643) (lf 1810643)) (node (lf 135805928259766) (lf 105015709335608) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10330428900450345598984) (lf 5100560408) (lf 81370840334356) (lf 10330428900450345598984)) (node (lf 135802102669479) (lf 810733701276532764) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 129755190755336) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 134155384815686) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778255) (lf 1335392) (lf 1062939679261524004) (lf 778255)) (node (lf 68723839311931) (lf 131949449314344) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255904018598) (lf 909832138022010900) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490065) (lf 90164517175304) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1062942977795899400) (lf 1204357)) (node (lf 2214797329) (lf 927848737702264884) (lf 909818389160558630) (lf 2214797329)) (node (lf 139101174472861) (lf 12080578612) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726091) (lf 1004393987374891044) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3293515) (lf 738667311682322444) (lf 13624254603)) (node (lf 1053944579064422562) (lf 6863008529720864587792) (lf 846777889713520696) (lf 1053944579064422562)) (node (lf 981897982089117834) (lf 7600923348458071916596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 1004418177033715754) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 3424633) (lf 6567788569145960087572) (lf 10403094675)) (node (lf 64325255864357) (lf 981884780365135896) (lf 9003074068540780544074) (lf 64325255864357)) (node (lf 51133398278171) (lf 14965833791) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 103361072848956) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 927848736091652124) (lf 6936723459416915230756) (lf 15944730714125)) (node (lf 66524279136281) (lf 85769960816668) (lf 66524279136281) (lf 66524279136281)) (node (lf 876579) (lf 860290892316508172) (lf 876579) (lf 876579)) (node (lf 2023647) (lf 1099000918718709842) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 990893079265738760) (lf 4630585349)) (node (lf 1400995) (lf 6443073571) (lf 846770192997908522) (lf 1400995)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408012) (lf 909817291058266148) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 86321394720907) (lf 3490135) (lf 7748434228663000907788) (lf 86321394720907)) (node (lf 16040452263) (lf 79171280355344) (lf 1062950674377801784) (lf 16040452263)) (node (lf 12249124504285601153036) (lf 102262635069498) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007157) (lf 105015306403890) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931262867980292) (lf 3506559) (lf 6789203541226405904404) (lf 10182836931262867980292)) (node (lf 103916265447589) (lf 119854821228568) (lf 103916265447589) (lf 103916265447589)) (node (lf 138003407855771) (lf 105014500835336) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 115461539381316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 5771911208) (lf 8707664933691781955620) (lf 85837127663780156267462668)) (node (lf 12886417590) (lf 810743593928343592) (lf 12886417590) (lf 12886417590)) (node (lf 1990819) (lf 1004423672578670604) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 738667307118723080) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 6979878920) (lf 2617368583)) (node (lf 30239321546759) (lf 79169937670160) (lf 828760194950823986) (lf 30239321546759)) (node (lf 581699) (lf 16912449612) (lf 581699) (lf 581699)) (node (lf 7449960527) (lf 860280998456541222) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3514795) (lf 8707709956493916209164) (lf 5301985295)) (node (lf 63225878454323) (lf 98959536488472) (lf 8117513251714218213436) (lf 63225878454323)) (node (lf 16107815056) (lf 6443155532) (lf 16107815056) (lf 16107815056)) (node (lf 1135041812513980596) (lf 860290895269298232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 1080971122617221136) (lf 9002839851673342902292) (lf 5838921751)) (node (lf 1499191) (lf 10469605404) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 14965850120) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 122609103093830) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939732) (lf 12886237248) (lf 909817289648930852) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 105561169854504) (lf 102816351084699) (lf 102816351084699)) (node (lf 134156258156708) (lf 1004400583371014164) (lf 134156258156708) (lf 134156258156708)) (node (lf 3227913) (lf 828743699054886920) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 6567707499954620760076) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 1134986279256391696) (lf 1098976173398458418) (lf 31338833174537)) (node (lf 1663051) (lf 16912449632) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 1004423674323501094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956877) (lf 3211631) (lf 990868890815528972) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 704536) (lf 990902974870536260) (lf 8929061901273685835922)) (node (lf 14832787605) (lf 138546787385430) (lf 14832787605) (lf 14832787605)) (node (lf 113643749955258445950943288) (lf 1062972119954849848) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 119859854393368) (lf 1062930883168223252) (lf 6107144219)) (node (lf 135801968320663) (lf 819740902141902876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 134148203995144) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 1004423676739420234) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 16107044931) (lf 6936741474914936373286) (lf 1319055)) (node (lf 35738221977629) (lf 105564793733166) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642281) (lf 945837291984273428) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 1062939679260966920) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 91264028819464) (lf 155653)) (node (lf 1564827) (lf 1597560) (lf 801731997700866086) (lf 1564827)) (node (lf 11658900736126696767540) (lf 11677925422) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925227) (lf 1004423673115541524) (lf 1925227) (lf 1925227))) (node (node (lf 1812045835) (lf 3293509) (lf 666609717644263436) (lf 1812045835)) (node (lf 57727112224777) (lf 105562780467216) (lf 8707773027779420438578) (lf 57727112224777)) (node (lf 58829040082955) (lf 7084360467899201519662) (lf 58829040082955) (lf 58829040082955)) (node (lf 1657395039200723048) (lf 1062972118746890278) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 3482023) (lf 9003074034455920082956) (lf 1204243)) (node (lf 64325255864371) (lf 16912449560) (lf 120953259130948) (lf 64325255864371)) (node (lf 16443482261) (lf 131949449314400) (lf 16443482261) (lf 16443482261)) (node (lf 2056315) (lf 103360468910140) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 138551552344088) (lf 9002920916466635718676) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 864776898415689756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 860277698176778252) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 1098989367538212938) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3309861) (lf 909824986230177800) (lf 1597575)) (node (lf 6510092321) (lf 927848737836482614) (lf 990883184466690086) (lf 6510092321)) (node (lf 1135012671898730652) (lf 113261912113206) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250155) (lf 860288694903832612) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3490127) (lf 6936723446222775697420) (lf 13624500363)) (node (lf 25841409253391) (lf 837748703581650960) (lf 101159767932984) (lf 25841409253391)) (node (lf 59928551710789) (lf 981883680853688372) (lf 59928551710789) (lf 59928551710789)) (node (lf 7718199347) (lf 1062972119015325738) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 3219847) (lf 8707610881700160389140) (lf 12013756563)) (node (lf 64324987297813) (lf 105558217064472) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072694811) (lf 122610311200831) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 1062952873400983612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537319477269) (lf 107212853674012) (lf 8707610890496253411364) (lf 33537319477269)) (node (lf 66524279119913) (lf 12214255656) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990885) (lf 122604942295052) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 1099000919389798492) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 103358791122952) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 138551552344150) (lf 909820588183814186) (lf 10773348921001831055364)) (node (lf 11806492703664705601568) (lf 12885606464) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135039063399416036) (lf 990896932388569124) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798154) (lf 3490139) (lf 6936804511016068513804) (lf 85771571798154)) (node (lf 16174669969) (lf 1134986279257047056) (lf 990895278289092668) (lf 16174669969)) (node (lf 61028197556239) (lf 1080969471202000960) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676557187077582389300) (lf 1004418177570586674) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626117) (lf 13086851107) (lf 8117369114535909539860) (lf 99516339626117)) (node (lf 134702591025301) (lf 10469310492) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029609626) (lf 101159298072584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 122610311200836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 11678277678) (lf 8117396144929766834212) (lf 121508719730843)) (node (lf 67624059232299) (lf 927840484519739432) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258181) (lf 1062926485121916940) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 846753699786227720) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 1098989367538040840) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 6715317483540607893520) (lf 7748479285549995622450) (lf 88859811120682653817520134)) (node (lf 1459221259950268482) (lf 13825409102) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16175194347) (lf 1004403883113906214) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3260771) (lf 76972793823244) (lf 11745222791)) (node (lf 92487031319406406334308386) (lf 119852807553048) (lf 8707854098070271393852) (lf 92487031319406406334308386)) (node (lf 12470512453668972421186) (lf 1135026961187029068) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896983) (lf 122607895101496) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301653) (lf 548888) (lf 8117414150532183326740) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 131951865233436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492372788972978204) (lf 122609640030216) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139104664395965) (lf 6980100166) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 1597516) (lf 1098968476817080356) (lf 270351)) (node (lf 9224227824150620029098) (lf 131948912148520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 860290892853379092) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 1062930883167813640) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 1098969576328445960) (lf 155655)) (node (lf 1564815) (lf 878300895061114926) (lf 828753597881057318) (lf 1564815)) (node (lf 106115557187741) (lf 105565196386356) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033287691) (lf 3227975) (lf 6567779557548658819084) (lf 5033287691)) (node (lf 10994736881380318601250) (lf 9664462864) (lf 9002956961756329164850) (lf 10994736881380318601250)) (node (lf 58829979607051) (lf 7084369478396991160372) (lf 58829979607051) (lf 58829979607051)) (node (lf 17248952557) (lf 1004406082405629994) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 3195253) (lf 6936714443421567451156) (lf 5570207763)) (node (lf 29140480991253) (lf 927840484519739416) (lf 1099008059235991620) (lf 29140480991253)) (node (lf 65426781003799) (lf 105012756471820) (lf 65426781003799) (lf 65426781003799)) (node (lf 8255332443) (lf 1004413780195098684) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 13087506460) (lf 8707854076080038838292) (lf 12550627475)) (node (lf 31339772813337) (lf 1134992876326453276) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 860280996711710732) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 115461539561554) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1062947375842476040) (lf 1335443)) (node (lf 105563922071696) (lf 981891933633462330) (lf 801734196724121642) (lf 105563922071696)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 62129722712141) (lf 105014366863396) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42332338626565) (lf 3227987) (lf 765688907030675468) (lf 42332338626565)) (node (lf 11142328850567594852390) (lf 864770301345923088) (lf 1062950674377506872) (lf 11142328850567594852390)) (node (lf 59928551710733) (lf 1080962874132398132) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 1004403883919212594) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 3506557) (lf 6936741465019331723284) (lf 15944596496403)) (node (lf 134702591025331) (lf 1135012667535654936) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 122604941836296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 12818366532) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237020685) (lf 548904) (lf 765702103586127908) (lf 51129237020685)) (node (lf 66524816023577) (lf 13825065000) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 134153237332072) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074183301) (lf 3326259) (lf 103361072824328) (lf 11074183301)) (node (lf 125356406513826) (lf 138551552344160) (lf 909820588183830570) (lf 125356406513826)) (node (lf 12953559201) (lf 138551351017536) (lf 12953559201) (lf 12953559201)) (node (lf 138554371817700) (lf 122606553202724) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1140973579) (lf 3277149) (lf 8117396131735627300876) (lf 1140973579)) (node (lf 16107552912) (lf 864776894657298456) (lf 103361072906300) (lf 16107552912)) (node (lf 16040714443) (lf 1135012667535835200) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250566708) (lf 122607492726834) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 810733704834072708) (lf 878287698908119056) (lf 6936804515414115024916) (lf 810733704834072708)) (node (lf 134702322458773) (lf 1080949679992406044) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057755) (lf 103360468844552) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 129755190755396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719763613) (lf 12080930868) (lf 846766894463025188) (lf 121508719763613)) (node (lf 94905178124558541550600218) (lf 1135006070465789992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 1099000914021089292) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 990868890009567240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 1098999263142838280) (lf 22541129293831)) (node (lf 1035927981531652258) (lf 702640714760290320) (lf 9002857882564526833714) (lf 1035927981531652258)) (node (lf 11953940561512599404548) (lf 16912449622) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943823) (lf 91265841004582) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 3211625) (lf 76972793839628) (lf 9346855575561)) (node (lf 100617462112403) (lf 11677319192) (lf 9003074060844199149628) (lf 100617462112403)) (node (lf 16309248211) (lf 138546787582028) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 990896933730746424) (lf 7986667575) (lf 7986667575))) (node (node (lf 84626873552489231146975240) (lf 107214597963800) (lf 909808493555908628) (lf 84626873552489231146975240)) (node (lf 101717107957911) (lf 7084360458003596869660) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 12818645000) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 129757338239046) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 516123) (lf 1597526) (lf 990882084955062308) (lf 516123)) (node (lf 1548349) (lf 131948912312360) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 81370236354580) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 801730896981164040) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 93463052107784) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1080971124630487086) (lf 846767996390572070) (lf 2214830097)) (node (lf 139100906021021) (lf 119858847760436) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 1098959680724262932) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3162443) (lf 7453223273088327909388) (lf 9597722763)) (node (lf 102816082649227) (lf 783705506442493968) (lf 1098976173398753330) (lf 102816082649227)) (node (lf 99740291233316286277107722) (lf 837768493180338228) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986913395) (lf 105014769532970) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 3342709) (lf 738671709728833556) (lf 5570256915)) (node (lf 33538930286613) (lf 98964099989528) (lf 8707854105766852788298) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 122606687084582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 990896933999181884) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 878304192388087836) (lf 6272640672762163413028) (lf 14698373275)) (node (lf 66524816023607) (lf 981870487116922908) (lf 66524816023607) (lf 66524816023607)) (node (lf 843843) (lf 860288693293219852) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 1062964968028889170) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3260715) (lf 101159767834632) (lf 872488965)) (node (lf 417827) (lf 113262784528460) (lf 7453313361573549899818) (lf 417827)) (node (lf 1581247) (lf 12482871354) (lf 1581247) (lf 1581247)) (node (lf 110016824881924623630630988) (lf 90166329393188) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 6789203536828359393292) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 79172890886160) (lf 990893080071340088) (lf 11745452175)) (node (lf 59929625468941) (lf 864791192066850870) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 105015306387506) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 765693307493105684) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 138546787221528) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003542139035) (lf 105014366601224) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558109) (lf 111063492804676) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127537679366701088780) (lf 107214597963816) (lf 801730898323456036) (lf 85837127537679366701088780)) (node (lf 105565532897460) (lf 16107044904) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925315) (lf 1004418175020449804) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1099008059235991647) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 111055641018376) (lf 1543577607)) (node (lf 1368103) (lf 9663873040) (lf 9002920928561263624234) (lf 1368103)) (node (lf 9445602264933595545760) (lf 786508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584211047) (lf 1098983323445657636) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 3440993) (lf 846753700323491852) (lf 3154239499)) (node (lf 1466419) (lf 85769960259608) (lf 909830485801779260) (lf 1466419)) (node (lf 1695889) (lf 981897974504865868) (lf 1695889) (lf 1695889)) (node (lf 139104664461493) (lf 1098983324385181746) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 878297594512916496) (lf 8117396136133673811988) (lf 3691192343)) (node (lf 9002839869819446395028) (lf 100066027552796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718605853) (lf 14965833736) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 134148203995204) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730829) (lf 12214362166) (lf 846766896878944292) (lf 121508719730829)) (node (lf 103916399583387) (lf 927847081589604392) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443613413) (lf 860280997248581652) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 738671705165299720) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 6051198665889813790732) (lf 22541666230281)) (node (lf 31338833174565) (lf 819734300642836496) (lf 990889780730953778) (lf 31338833174565)) (node (lf 12027664488512300269574) (lf 138553095848026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 945860936248999974) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784716) (lf 3260781) (lf 8707773006888699510796) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 12885426200) (lf 6979895364) (lf 8929061901273753084066)) (node (lf 2007251) (lf 1135020364117508174) (lf 2007251) (lf 2007251)) (node (lf 66528440393833) (lf 122607895380024) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 10939367448) (lf 1062930883168206868) (lf 1269787)) (node (lf 135802102669463) (lf 9297969746852769595420) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 129749620613128) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 945866978798223434) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 1597536) (lf 1098968476817358884) (lf 86441664369572614215221262)) (node (lf 33539064504349) (lf 98967723868206) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642343) (lf 909808494965243924) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 909817289648668680) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1098971775351734280) (lf 1335429)) (node (lf 4362346521) (lf 981891933230809140) (lf 91266444984358) (lf 4362346521)) (node (lf 139100905971869) (lf 138550545711156) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906726059) (lf 860280998322323492) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3391821) (lf 8707601870102859120652) (lf 11476787339)) (node (lf 1053937981793255562) (lf 819734305072136208) (lf 8117414170323392626744) (lf 1053937981793255562)) (node (lf 1053955576127045770) (lf 8855301945472603127860) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896979) (lf 990896932791222314) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 3449251) (lf 6789149498030877360148) (lf 12013707411)) (node (lf 64325255864341) (lf 100062001020952) (lf 1062964968028962898) (lf 64325255864341)) (node (lf 67626206978123) (lf 12818571332) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 105015977771068) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025429) (lf 107212853395484) (lf 747687702660694052) (lf 33537051025429)) (node (lf 35737953542185) (lf 1134992876326617116) (lf 35737953542185) (lf 35737953542185)) (node (lf 942115) (lf 1004406080392364044) (lf 942115) (lf 942115)) (node (lf 1958111) (lf 120953259155548) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 101162049536008) (lf 1409392645)) (node (lf 1466531) (lf 8053686307) (lf 7453331375972059414570) (lf 1466531)) (node (lf 1581121) (lf 12483231802) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590604) (lf 1004413778584485924) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321394720901) (lf 3539287) (lf 8117369110137863028748) (lf 86321394720901)) (node (lf 96218744414351) (lf 79172890968080) (lf 9003074058645175894072) (lf 96218744414351)) (node (lf 12249124504285601103884) (lf 1135009369001230394) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727597867123) (lf 122607492448306) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931263069331460) (lf 3539327) (lf 6936777493816350752788) (lf 10182836931263069331460)) (node (lf 103916265447573) (lf 1135026961187029016) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003407790235) (lf 105014769303560) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 115455096930372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 119859854393384) (lf 9002812838871671652388) (lf 85837127663781805736230924)) (node (lf 12886417588) (lf 819754091852234792) (lf 12886417588) (lf 12886417588)) (node (lf 8929278100447367282850) (lf 105012756545548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 747674506507681800) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 129749620391944) (lf 4764852231)) (node (lf 30239724199943) (lf 79170608758800) (lf 9002839868166017318962) (lf 30239724199943)) (node (lf 614467) (lf 13825130574) (lf 614467) (lf 614467)) (node (lf 7449960495) (lf 1004396186532397094) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956871) (lf 3539297) (lf 9002857861673805905932) (lf 9731956871)) (node (lf 32439284424723) (lf 100059182333976) (lf 945859282820808764) (lf 32439284424723)) (node (lf 1728595) (lf 8053768268) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1004406083345154104) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 107212048367632) (lf 846758098370002964) (lf 12282159251)) (node (lf 31339772796967) (lf 113260167282716) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 111063492804616) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 115455096930374) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939724) (lf 13087801408) (lf 990882084149559332) (lf 8117414157133615939724)) (node (lf 138001260109995) (lf 1135012667535654952) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 828743699524943892) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 846758097832804360) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 6789068428839538032652) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 95667175669776) (lf 945853783786176562) (lf 57728185999399)) (node (lf 50033081294923) (lf 16107110512) (lf 50033081294923) (lf 50033081294923)) (node (lf 70926084186217) (lf 105014501376038) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 3285391) (lf 8707854071681992327180) (lf 1187983)) (node (lf 1482805) (lf 14630469656) (lf 111057654333508) (lf 1482805)) (node (lf 16443400341) (lf 1080983764853325914) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515448) (lf 1098979471933300792) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959644179) (lf 10939531288) (lf 1098959680724058132) (lf 3959644179)) (node (lf 7010591510958326464662) (lf 837755300651417628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 134155384815624) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 122609103339594) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 16107724912) (lf 765703200681836582) (lf 1564833)) (node (lf 68723839311925) (lf 11677564974) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 1004418175557320724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 1098968476816801800) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 990883183660941320) (lf 286725)) (node (lf 1826971) (lf 16912769148) (lf 8707664934791293583398) (lf 1826971)) (node (lf 11658900734477227950108) (lf 138550143057966) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7449976939) (lf 105013293416468) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3342661) (lf 8707529812508821061644) (lf 2885787659)) (node (lf 57728185999369) (lf 9664299024) (lf 9002920932959310135346) (lf 57728185999369)) (node (lf 58829979639883) (lf 9297978763947629002798) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200706664) (lf 1098983323579875366) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1543675923) (lf 3506545) (lf 6125057704176870785044) (lf 1543675923)) (node (lf 33538661834789) (lf 819754091852234776) (lf 1062970465587003460) (lf 33538661834789)) (node (lf 134155184259220) (lf 1135039055815114848) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615731) (lf 122608163520572) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361547) (lf 85764591607836) (lf 8117513229723985657876) (lf 10537361547)) (node (lf 1515577) (lf 981870486714155036) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 1004392886252634124) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 1099000918181838922) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3326245) (lf 945853783786012680) (lf 1204363)) (node (lf 10805813393) (lf 107214598225974) (lf 1062940778773151782) (lf 10805813393)) (node (lf 1135011022429913244) (lf 12214517814) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15772246187) (lf 1004403882979688484) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3539279) (lf 747674508521160716) (lf 1155085)) (node (lf 61026049810471) (lf 9297996761853464100880) (lf 909828284765208632) (lf 61026049810471)) (node (lf 42336231399437) (lf 98962489573428) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 1098983323848310826) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 3375485) (lf 9002758786880050085908) (lf 14161240211)) (node (lf 103916265447603) (lf 981890277923356696) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357961290) (lf 14966128703) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 1062972120223285308) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 1135014318951071772) (lf 9002758795676143108132) (lf 51129505521685)) (node (lf 66524279119897) (lf 12482723880) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 76972189859852) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 129755190755432) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 909830483788398600) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 119859854442586) (lf 93465468239914) (lf 88255274414891845003001860)) (node (lf 11806492703664705568800) (lf 12885688384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135039063399416036) (lf 990882084351082532) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771370446980) (lf 3539291) (lf 828739301813977100) (lf 85771370446980)) (node (lf 16174817425) (lf 85764591550488) (lf 103361072889916) (lf 16174817425)) (node (lf 61028197523471) (lf 105561169952832) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724936103172250681396) (lf 990896933328093234) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 13086933027) (lf 801722104512135188) (lf 10537312389)) (node (lf 103915996881045) (lf 837755296490520604) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956382669815962) (lf 105015708942344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 12818645060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 11677491246) (lf 828752498369429540) (lf 88521223348365)) (node (lf 32439015923739) (lf 98961818288168) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 1062972117002059788) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 76970377445384) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 1098993765584617480) (lf 11208417415)) (node (lf 100617059360903) (lf 6862891436130552741904) (lf 8117414167024857743410) (lf 100617059360903)) (node (lf 1459208065340948484) (lf 138552290541646) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16175194343) (lf 860290894061338662) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3309923) (lf 1062926485121695756) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 6442778648) (lf 9003002003250161090620) (lf 92487031301390908245950482)) (node (lf 12470404365078690807826) (lf 131948912312396) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896951) (lf 1004413779926663224) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143619751945) (lf 1597464) (lf 846758100785922068) (lf 18143619751945)) (node (lf 93696104730989123407855638) (lf 10469965852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 120959097602056) (lf 16980353243) (lf 16980353243)) (node (lf 139104127525053) (lf 14966128710) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 13825761358) (lf 8117477209723059650596) (lf 778273)) (node (lf 9224227824150620029082) (lf 8053686312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927751) (lf 846758100181942292) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 1098959680723648520) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 801734195516096520) (lf 286727)) (node (lf 8191210140627507527822) (lf 878301994572759086) (lf 8707691956389057855526) (lf 8191210140627507527822)) (node (lf 139101174472891) (lf 12080218164) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449960523) (lf 1062972117538930708) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885902347) (lf 3260743) (lf 6789140486433576091660) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 9664659472) (lf 8707854092572713254962) (lf 10994736874783047434250)) (node (lf 99740291233317385855918146) (lf 819754096281436212) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974509) (lf 105014769516586) (lf 1974509) (lf 1974509))) (node (node (lf 3422740499) (lf 3228021) (lf 738671707312914452) (lf 3422740499)) (node (lf 64324987412517) (lf 981883680853491736) (lf 129749620686918) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 122605479125012) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255266907) (lf 945860937725395004) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111123) (lf 878297595318222876) (lf 1062930883168501780) (lf 14698111123)) (node (lf 66524279136309) (lf 927827290917290012) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 765688908842614796) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 115455701016658) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1098976173398310920) (lf 1597587)) (node (lf 303139) (lf 107214866939962) (lf 7453286339975785627690) (lf 303139)) (node (lf 516155) (lf 12214796342) (lf 516155) (lf 516155)) (node (lf 68726792478797) (lf 90166329376804) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143965709) (lf 3277139) (lf 7453250294686092181516) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 9298023783451228373008) (lf 1098979471933341752) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 7084387493895012302902) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 860290894866645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 3539325) (lf 765693305077186580) (lf 15944596496389)) (node (lf 103915996995749) (lf 119852807847960) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510733439179) (lf 105013292728328) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019293) (lf 6375915588) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569877) (lf 1597480) (lf 6789203550022498926628) (lf 51131384569877)) (node (lf 66524279021593) (lf 704552) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 134148204068959) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 90169886736517) (lf 3359031) (lf 1062952873400696840) (lf 90169886736517)) (node (lf 125355399856260) (lf 138551552344184) (lf 1062942977796128810) (lf 125355399856260)) (node (lf 17248559293) (lf 13825065036) (lf 17248559293) (lf 17248559293)) (node (lf 138554573168868) (lf 1062954526426628132) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973575) (lf 3318163) (lf 828739304229896204) (lf 1140973575)) (node (lf 131954281660560) (lf 85767007469592) (lf 1062952873400778812) (lf 131954281660560)) (node (lf 13893197967) (lf 1080969471202164800) (lf 13893197967) (lf 13893197967)) (node (lf 16980549875) (lf 1062954527366152242) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 107212047712272) (lf 828743699860488212) (lf 1237015)) (node (lf 6936804533563976614036) (lf 85769960357916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332555816989) (lf 122608163454984) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 129749620613188) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386137229) (lf 12080144436) (lf 846766894597242916) (lf 103914386137229)) (node (lf 103916399648939) (lf 864791188308672552) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 860277698713649172) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 76972793364488) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666164743) (lf 3375425) (lf 129749620686856) (lf 22541666164743)) (node (lf 1035923583015338118) (lf 9297861653864642740240) (lf 97861233049650) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 14630518874) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 122606687125542) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 3309929) (lf 1098955282677547020) (lf 18143082815497)) (node (lf 133602945179827) (lf 12080021528) (lf 111055641034820) (lf 133602945179827)) (node (lf 14698569875) (lf 113256140816462) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 990893079467360312) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330320810210796666888) (lf 107214866432024) (lf 945837291111743508) (lf 10330320810210796666888)) (node (lf 135802102669491) (lf 810733699934355484) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297944732) (lf 6980100104) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513899808129212) (lf 134153237332038) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 188431) (lf 14631067738) (lf 8707854084876131860516) (lf 188431)) (node (lf 35738222026805) (lf 8053850152) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911015) (lf 122605479165972) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 828752495148040200) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 909820588183601160) (lf 1106053)) (node (lf 4362346525) (lf 107214061633582) (lf 8707709970787567370278) (lf 4362346525)) (node (lf 106115557138589) (lf 12080382004) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040960235) (lf 1099000914557960212) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3244363) (lf 7748371178268217606156) (lf 10403029131)) (node (lf 129205167055019) (lf 9297942718657935556624) (lf 9003074055346641010738) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 9297996781644673400884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255348851) (lf 122606955577386) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 3252619) (lf 8707601874500905631764) (lf 5570453523)) (node (lf 64325524332597) (lf 837769590141796376) (lf 1062960569982451786) (lf 64325524332597)) (node (lf 1794139) (lf 122607895044152) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 990895278490615868) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 85767007526940) (lf 6567788577942053109796) (lf 8043618171440365453450)) (node (lf 31339772715033) (lf 981870488727535644) (lf 31339772715033) (lf 31339772715033)) (node (lf 843811) (lf 828739303625916428) (lf 843811) (lf 843811)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 909828284765110280) (lf 1409359877)) (node (lf 1351843) (lf 13086933068) (lf 828755796904312874) (lf 1351843)) (node (lf 1564859) (lf 113262180548666) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 122606552924196) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 6936777489418304241676) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 1134986279256686608) (lf 8707854095871248138296) (lf 16040452267)) (node (lf 12249124504285601153092) (lf 9298023804341949300790) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16309182643) (lf 97862910771250) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931263069331474) (lf 3441023) (lf 8707628896098669903892) (lf 10182836931263069331474)) (node (lf 134702322573477) (lf 1135020364117164056) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003407855819) (lf 90166329114632) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 111057050353732) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280084) (lf 107214866432040) (lf 8117369123332002562084) (lf 85837127663781805736280084)) (node (lf 105565532897460) (lf 983080) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925283) (lf 990896930777956364) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1099008066416705644) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 115454224400392) (lf 2617319431)) (node (lf 30239724216359) (lf 819734300642705424) (lf 6936804531906789441586) (lf 30239724216359)) (node (lf 1597507) (lf 16107044940) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 1098968476817285156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3473761) (lf 7453331359479384997900) (lf 5301723147)) (node (lf 32439284441139) (lf 1134992876326060056) (lf 8707773033276978577468) (lf 32439284441139)) (node (lf 16174932113) (lf 113256140750924) (lf 16174932113) (lf 16174932113)) (node (lf 16980549813) (lf 1098976173398679602) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 878300893047848976) (lf 828743702276407316) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 102265050841116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057741) (lf 12818366472) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719069) (lf 134155384815684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6936696433977169445004) (lf 12483584058) (lf 8707709969688055742500) (lf 6936696433977169445004)) (node (lf 138001394393259) (lf 105559559241768) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906676901) (lf 1004396185324437524) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 747678904554258440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3506497) (lf 6124985642184786214924) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 79171279978512) (lf 97863514751026) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 16107044960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 1004418176765280294) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971784712) (lf 3309933) (lf 9002920912068589207564) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 622616) (lf 129749620408388) (lf 8929043885775664726162)) (node (lf 1728661) (lf 119853210615894) (lf 1728661) (lf 1728661)) (node (lf 70926621122665) (lf 1062954527768805432) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946378251) (lf 13086851096) (lf 1098959680724041748) (lf 1946378251)) (node (lf 100617327796375) (lf 6863008536317934354460) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 129757338238984) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 16107044899) (lf 9003074047650059616292) (lf 1319067)) (node (lf 68723570860085) (lf 100067235512366) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243881) (lf 1004413777510744084) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178773) (lf 990882084149297160) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 828760191729549320) (lf 1597573)) (node (lf 6509830169) (lf 107214464090164) (lf 1062940778772856870) (lf 6509830169)) (node (lf 864795044787683484) (lf 102266795671606) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16040943819) (lf 1004396186398179364) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3359055) (lf 9002749775282748817420) (lf 13624270987)) (node (lf 1053944578863022218) (lf 9297978747454954586128) (lf 846777891995222072) (lf 1053944578863022218)) (node (lf 1053962173196812426) (lf 864790092555223092) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896947) (lf 1004423674591936554) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 3506553) (lf 6936723450620822208532) (lf 14161191059)) (node (lf 33538661720085) (lf 100063611633688) (lf 1062970465587101788) (lf 33538661720085)) (node (lf 51133398212635) (lf 14965850175) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 122608163815484) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069845) (lf 981891931620196380) (lf 7453232293481722200100) (lf 51129237069845)) (node (lf 35737953542169) (lf 1134992876326813724) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 76970377863180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 122610311299164) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 1062950674377408520) (lf 2483134469)) (node (lf 1351717) (lf 138546787221539) (lf 846770195413827626) (lf 1351717)) (node (lf 11806208975238779568160) (lf 138550948364346) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314358860) (lf 945860936114782244) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 702640716170477700) (lf 3359067) (lf 801717706465624076) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 981863890047156240) (lf 103358791188540) (lf 8781505959233624260750)) (node (lf 1695823) (lf 927847081589702720) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 909824987639660594) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516339626131) (lf 107212852977692) (lf 801722102096216084) (lf 99516339626131)) (node (lf 134702859493557) (lf 8053850136) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956933029675210) (lf 122606955347976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 122609640030276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 131954482479144) (lf 6936804524210208047140) (lf 86322065875085)) (node (lf 1531963) (lf 837768490630152232) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 76972794044428) (lf 1876069) (lf 1876069)) (node (lf 141304157569216) (lf 765688905285599240) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 134148203773960) (lf 2617434119)) (node (lf 56628540203047) (lf 79171279847440) (lf 846774591044419634) (lf 56628540203047)) (node (lf 680003) (lf 119860592590926) (lf 680003) (lf 680003)) (node (lf 7449927727) (lf 860285396503117862) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 3162467) (lf 909804095509397516) (lf 11745239183)) (node (lf 63225878470707) (lf 102258474024984) (lf 8707809062073997606972) (lf 63225878470707)) (node (lf 63228026216531) (lf 138546787303500) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 105015709040696) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 107212852920344) (lf 846758098504220692) (lf 12282159239)) (node (lf 30239992635415) (lf 10469687324) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861196) (lf 122609103093768) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304224522429) (lf 122609640030278) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414155484147122316) (lf 622627) (lf 90166933356580) (lf 8117414155484147122316)) (node (lf 138001260109979) (lf 5771984936) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 860288693830090772) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 81368424022024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098951421956) (lf 3195205) (lf 6936642381429482881036) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 98965710602256) (lf 1098976173398474802) (lf 57727112241161)) (node (lf 58829174317131) (lf 138554572243056) (lf 58829174317131) (lf 58829174317131)) (node (lf 13577380161132323242088) (lf 91266445205542) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 3375473) (lf 9003001976861882023948) (lf 10805715085)) (node (lf 33538930286643) (lf 786456) (lf 1062960569982206020) (lf 33538930286643)) (node (lf 2007261) (lf 119854821277786) (lf 2007261) (lf 2007261)) (node (lf 13872496543863466164280) (lf 1098983324787834936) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 131954482479128) (lf 8117477200926966628372) (lf 3959644171)) (node (lf 9076653869361651925158) (lf 864776895462899740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 70925010313249) (lf 860268902083624972) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007727) (lf 1062960569982378058) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 983075) (lf 7453250308979743342630) (lf 1826977)) (node (lf 68723839311901) (lf 113261375242286) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820840) (lf 990873288056496148) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375385) (lf 765703198936973320) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 91266444738568) (lf 548869)) (node (lf 1237135) (lf 16912449603) (lf 9002812839971183280166) (lf 1237135)) (node (lf 11658900736126696718364) (lf 100067638165556) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8255283307) (lf 122605479460884) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3162439) (lf 9002677717688710758412) (lf 5033271307)) (node (lf 1400875) (lf 113259361976336) (lf 945853785262669874) (lf 1400875)) (node (lf 50033081278475) (lf 9298023799943902789678) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194349) (lf 1099000915765919782) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812111379) (lf 3539313) (lf 6567779561946705330196) (lf 1812111379)) (node (lf 33538661834773) (lf 864790088797028376) (lf 129749620686916) (lf 33538661834773)) (node (lf 65426781003847) (lf 138546787582048) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 122608163536956) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 107212853018652) (lf 8707809040083765051412) (lf 12550643867)) (node (lf 35737953558581) (lf 85768350040092) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337444088922144) (lf 860278797688422412) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 990907379560972370) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3162407) (lf 990889780730806280) (lf 1335435)) (node (lf 12953329821) (lf 927848738104918074) (lf 1098969576328986662) (lf 12953329821)) (node (lf 1135012671898681500) (lf 119858981978166) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1941613) (lf 860290893927120932) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 3162451) (lf 747674510937079820) (lf 15944059559947)) (node (lf 61026049810447) (lf 864770298393133072) (lf 990893079265837112) (lf 61026049810447)) (node (lf 59929625469003) (lf 1135006070465986612) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 3391869) (lf 6567806583544469602324) (lf 14161436819)) (node (lf 101716973740197) (lf 105559559241752) (lf 101716973740197) (lf 101716973740197)) (node (lf 104575551798932480008470554) (lf 134153237332063) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 1098983325056270396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129505521677) (lf 327715) (lf 6936741473815424745508) (lf 51129505521677)) (node (lf 35737953443865) (lf 12885426216) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 122604942311436) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 129749620686943) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 945859281344233480) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 119859854639194) (lf 1062942977796112426) (lf 10773348927598900822020)) (node (lf 12953559225) (lf 131954281152576) (lf 12953559225) (lf 12953559225)) (node (lf 131957302051044) (lf 1004423674189283364) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771571798148) (lf 3178845) (lf 7453313345080875483148) (lf 85771571798148)) (node (lf 12886327440) (lf 10469212184) (lf 1062952873400762428) (lf 12886327440)) (node (lf 12322920488879339945998) (lf 1135012667535753280) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 1004423675128807474) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12147990677) (lf 119859854393379) (lf 8707664924895688933396) (lf 12147990677)) (node (lf 134702859460773) (lf 85767007567900) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 122607894986760) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 6980100164) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914654638221) (lf 13087653934) (lf 8707691955289546227748) (lf 103914654638221)) (node (lf 67623924949035) (lf 981883680853491752) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 909804095508938760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 91269532598407) (lf 3309885) (lf 120953259130888) (lf 91269532598407)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 846774593460338738) (lf 127005875364007)) (node (lf 11953940561512599404548) (lf 786518) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194319) (lf 1004406082137194534) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 1098955282677530636) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 131948911853592) (lf 1062952873401057340) (lf 92487031319405306755432466)) (node (lf 12470512451469747699730) (lf 8053850188) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798679) (lf 945860937456959544) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338296188949) (lf 107214061027352) (lf 8707709960891962720276) (lf 31338296188949)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 120952655151112) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 129755190755398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 13826023502) (lf 909817291662245924) (lf 221207)) (node (lf 9224227824150619963546) (lf 138546787221544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798663) (lf 1004406080929234964) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 747687700647411720) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 828755793682972680) (lf 155659)) (node (lf 1318945) (lf 878304193596047406) (lf 9002839861568947552294) (lf 1318945)) (node (lf 103916399665309) (lf 113261777895476) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449960491) (lf 1098959680724000788) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033385995) (lf 3293511) (lf 6936714439023520940044) (lf 5033385995)) (node (lf 10994736881380117200906) (lf 138548129792016) (lf 9003001997752602951730) (lf 10994736881380117200906)) (node (lf 99739700883462732043010058) (lf 9297978767246163886132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105585) (lf 93464864260138) (lf 2105585) (lf 2105585))) (node (node (lf 5570224147) (lf 3277173) (lf 738671707447132180) (lf 5570224147)) (node (lf 64324987412501) (lf 98962489376792) (lf 945866979402203210) (lf 64324987412501)) (node (lf 12617996332616565440534) (lf 122606552866852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 945859282216828988) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 878300893853155356) (lf 1098959680724336660) (lf 12550627467)) (node (lf 35737953558569) (lf 85768350122012) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 860285394758287372) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 122609640210514) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 846777889042399240) (lf 7158066364012550996100)) (node (lf 319523) (lf 107215269593152) (lf 801734199140040746) (lf 319523)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 62129722662989) (lf 122606552907812) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143932933) (lf 3293523) (lf 765688909446594572) (lf 42333143932933)) (node (lf 11142328850567594819598) (lf 79170609184784) (lf 8117477220718175928376) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 837769591349788726) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 1004406082942500914) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 3359103) (lf 7453250299084138692628) (lf 29139004497941)) (node (lf 103915996995733) (lf 6443073560) (lf 103915996995733) (lf 103915996995733)) (node (lf 138003542139083) (lf 81370235961352) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019261) (lf 14965850180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 107214061027368) (lf 6936777502612443775012) (lf 51131384569869)) (node (lf 106115288719541) (lf 14630469672) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 134155384815720) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1098981670956531720) (lf 1105927)) (node (lf 1026919682161262724) (lf 702640708586242064) (lf 909820590197129258) (lf 1026919682161262724)) (node (lf 12953526433) (lf 704588) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 1062939679261450276) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3375457) (lf 8707691942095406694412) (lf 3154255887)) (node (lf 131954281660560) (lf 981870486713761816) (lf 1098981670956613692) (lf 131954281660560)) (node (lf 1071978770998050958) (lf 1135012667535917120) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 1062972119552196658) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910035) (lf 10939924496) (lf 828743699994705940) (lf 1677910035)) (node (lf 9002857885867424759972) (lf 1134992876326158364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605901) (lf 12818350088) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180221) (lf 129757338239044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572181645) (lf 13087703092) (lf 7453331372673524531236) (lf 121506572181645)) (node (lf 103916399648923) (lf 100063611633704) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 1004392886789505044) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1062926485121237000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 3408193) (lf 134148204068872) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 9664004112) (lf 909824986230325298) (lf 1035927981061849222)) (node (lf 47834057990151) (lf 131956025983066) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 122606687141926) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 8117477196528920117260) (lf 10035172900632860393480)) (node (lf 133603213615283) (lf 12214255640) (lf 115454224416836) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 981897974907617358) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 1004423675531460664) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 107215269134360) (lf 990873288056537108) (lf 10330428900450345598996)) (node (lf 101717107859607) (lf 8043591149838238384156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 14966128648) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 134148203995206) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 516119) (lf 14631329882) (lf 9003001990056021557284) (lf 516119)) (node (lf 35738222026781) (lf 138546787385384) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 122605479182356) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 846766893925957640) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 93465468026888) (lf 1138821)) (node (lf 6509830173) (lf 878307492533633076) (lf 9002857875967457067046) (lf 6509830173)) (node (lf 139101174472885) (lf 131953475846196) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 860278799299035172) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3260747) (lf 8117306059743079727116) (lf 11476770955)) (node (lf 837765199679471754) (lf 810727102864588816) (lf 846777889579302968) (lf 837765199679471754)) (node (lf 1053962173398212802) (lf 864790089602433076) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 909820589593149482) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 3375481) (lf 9002749779680795328532) (lf 10134659219)) (node (lf 31339638464533) (lf 864791188308672536) (lf 1098989367538286666) (lf 31339638464533)) (node (lf 51133398278219) (lf 122608163479612) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1004423675799896124) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 107212853313564) (lf 6789149506826970382372) (lf 1286173)) (node (lf 66524279136297) (lf 9298140883638609985564) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 1004403881369075724) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 1098993770618060882) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 945857082320945160) (lf 2483101701)) (node (lf 1368227) (lf 119859854393420) (lf 9002839863767970807850) (lf 1368227)) (node (lf 1564855) (lf 12483035194) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144652) (lf 909832139095752740) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474035109892) (lf 3473751) (lf 801717704049704972) (lf 9887797112474035109892)) (node (lf 11745419407) (lf 927820694518611984) (lf 9003002001051137835064) (lf 11745419407)) (node (lf 12249052438445024641036) (lf 864793391090106426) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224480056519836713138) (lf 122607492431922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 9002776801278559600660) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 119853210615832) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 122606552645640) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492573) (lf 122609103093828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280076) (lf 13086851112) (lf 801730900605157412) (lf 85837127663781805736280076)) (node (lf 12416630964) (lf 16912449576) (lf 12416630964) (lf 12416630964)) (node (lf 1990851) (lf 990868890211549196) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 666609712007053320) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 120952453627912) (lf 4764803079)) (node (lf 25841275035655) (lf 864770297587499024) (lf 828760192534904882) (lf 25841275035655)) (node (lf 565315) (lf 983116) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 1099000915631702052) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3490145) (lf 846753702739410956) (lf 5301723143)) (node (lf 63225610018867) (lf 327704) (lf 9002920938456868274236) (lf 63225610018867)) (node (lf 1974417) (lf 119852807929932) (lf 1974417) (lf 1974417)) (node (lf 16443547829) (lf 1099000916571226162) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 927848735286345744) (lf 8707691946493453205524) (lf 5838659603)) (node (lf 9002857885867424645268) (lf 105563585773596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332555702301) (lf 6375915528) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719037) (lf 111057050353734) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117288054694580748428) (lf 13087752250) (lf 9002857874867945439268) (lf 8117288054694580748428)) (node (lf 138001394393243) (lf 1080969471201902632) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443547813) (lf 860285395295158292) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 801722100888010760) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 6272559594774731063308) (lf 9739988966106397196292)) (node (lf 57727112241189) (lf 79172890591248) (lf 1062947375842623538) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 983136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 990896932522786854) (lf 1974385) (lf 1974385))) (node (node (lf 1224996691971768328) (lf 3342701) (lf 9002956940865608237068) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 13825064984) (lf 134148203790404) (lf 8929061900174174208146)) (node (lf 16443482323) (lf 131948912312406) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077753) (lf 1062950674377728056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 113262784528408) (lf 990873288056553492) (lf 3959660571)) (node (lf 135801968418983) (lf 7084369465202851627036) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 134153237331976) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 16107462768) (lf 6789167522324991524902) (lf 1319063)) (node (lf 68723570860061) (lf 102266258800686) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500754985) (lf 945860935041040404) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 90166933094408) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 846774590507466760) (lf 1138823)) (node (lf 4362346513) (lf 878304194132918326) (lf 1098969576328691750) (lf 4362346513)) (node (lf 1135012671898730676) (lf 105565330604086) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040943787) (lf 860285396368900132) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3408207) (lf 6567788564747913576460) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 7084387473004291375120) (lf 8707709980683172020280) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 9298023803242437673012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 105014769811498) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 3539321) (lf 747678906567671828) (lf 12013723795)) (node (lf 64325524299813) (lf 1135007169977434136) (lf 1099008059235991656) (lf 64325524299813)) (node (lf 67626072694859) (lf 122609103093823) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 1062952873400721468) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069837) (lf 107212853477404) (lf 8117315080136474017828) (lf 51129237069837)) (node (lf 66524816023605) (lf 11677319208) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 105012756250636) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1062970465587028060) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 1098979471933243400) (lf 4630618117)) (node (lf 10773132748219717271556) (lf 138551552344140) (lf 8707709972986590625834) (lf 10773132748219717271556)) (node (lf 11806492703664705601592) (lf 12885524544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091627) (lf 945846088077295652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 702640716170477700) (lf 3391835) (lf 8707664920497642422284) (lf 702640716170477700)) (node (lf 12953444497) (lf 79172891050000) (lf 909830483788464188) (lf 12953444497)) (node (lf 61028197556295) (lf 981890277923455040) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 1004413779524010034) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312403) (lf 107214463729699) (lf 801722102230433812) (lf 10537312403)) (node (lf 101716973625493) (lf 138546787385368) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191345281055680184474) (lf 105015306240008) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 120959097602116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 13087211560) (lf 828752495953510436) (lf 103914386186381)) (node (lf 33539064487979) (lf 864790088797028392) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 122604942589964) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 801717702841434120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 111057654333448) (lf 4764917767)) (node (lf 56628540137479) (lf 85771570872336) (lf 846774591178637362) (lf 56628540137479)) (node (lf 1663171) (lf 13825212494) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 1004400584578973734) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3195235) (lf 945832893065232396) (lf 13892722831)) (node (lf 63225610002451) (lf 105557411561496) (lf 9002956967253887303740) (lf 63225610002451)) (node (lf 50033618214931) (lf 119853210615884) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 101161445654584) (lf 8121147479) (lf 8121147479))) (node (node (lf 100065692762246) (lf 286744) (lf 7453331363877431509012) (lf 100065692762246)) (node (lf 65424633258023) (lf 119857237147676) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839366271999406604316) (lf 115461539381256) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139104664527069) (lf 120952655151174) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615890572) (lf 1335372) (lf 1062939679261229092) (lf 8117414157133615890572)) (node (lf 138001260044443) (lf 119852807847976) (lf 138001260044443) (lf 138001260044443)) (node (lf 7986815079) (lf 1004403881905946644) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 990873288056143880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3227973) (lf 666609715228344332) (lf 1138699)) (node (lf 31338833158153) (lf 100065222246416) (lf 7748542335944778924082) (lf 31338833158153)) (node (lf 43435877294091) (lf 16912449656) (lf 43435877294091) (lf 43435877294091)) (node (lf 1657386792662171752) (lf 122606687420454) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187981) (lf 3441009) (lf 1062926485121990668) (lf 1187981)) (node (lf 31339638579237) (lf 16107044888) (lf 1098989367538040900) (lf 31339638579237)) (node (lf 1810581) (lf 1135026961187078234) (lf 1810581) (lf 1810581)) (node (lf 13872528070710259417144) (lf 1099000916973879352) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107127819) (lf 10939727896) (lf 909808495569223700) (lf 6107127819)) (node (lf 9076653869361651925142) (lf 8043645193033766928412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922204) (lf 666609717040283660) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974959) (lf 1062972121162809418) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 1335416) (lf 765703203097755686) (lf 1269911)) (node (lf 68723570810909) (lf 11677728814) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282160193960349040680) (lf 990896931314827284) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424537) (lf 828753594659684360) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p37081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198c2dd545991a6246648d8918979b51645e68adf07262b6a5e6c3ab07322f32a2cc3ad072e0ea458b5457a0963f340d48fe0a8ab5154a2b81ad035e3edaa2bcfdf03523f2aa2acfdb1f8606ac82450f5894612c487a5453908621eaa28c7870f1e1d9aa27c457008604dca138468a88f2f64a23544da8922d92a25c5710f6a160c9ef8442a89331241f78c3a87cb10d41f24cb38c1602142ce828d11ce20de435883697b32f641d38391179d2f665ec83951965511e58e8ae9071e2ca2a22c5ef0bda1e7a172c23305c9510e38b83e4997333145c483ef19714f563db93d4a8831ee4229543f8baa09329b7c8ed0fbb23343ee4839a6de20e22f4c0cf055d0d7e2f4869d06be167413187d311cd0f9e21a83e6a87b10d438b83e6a877061c0ed50fb8c4a028c14e50f38f461afc3a14251846a175c19a8250a1df170c30046718ce219b42dd4c8d846202141474b139626323487084a321f532365898c8d0942439264ec5c308d132362538b13a1e643bc25690dc870f0e1c5898c9d19160eac6464c9d87220e6464e4b13870e2c4c5828393160d50e6025814aa86f10d435386ab07d14c1625484a5260950d601f846aa86708c4048828ea85b08d4a16446b8b9211aa3e0c4b10b92182c22b8231010a00fc3e04883919a220aa18c5d70db11fe646687f884930124124542f875a1b1aa16c04904a150ae2e987610db150a622b84af03564e349e99427910a1fee43587faa84b12b42578fcea84716a42d58722a84316842d18722a83f1e543c8878f04ce0e0c10382bca83b1ee43b6541b8f521102a0cc5710f621612a03c2350696501aa0bc5c7006e4e9aa0ac5c70e7618eaa09c5cb0c1608c404293ad051a50469b1881aa81f210c3fa540d81220a3299fc69902121b2499f82e690872484421540b98a618c463c5409846a0cfca03c04b049d5016a02827f04f2466aa02d20904ea46faa01d4030b9e172c9855403a3be171c8f05401824e13ba1b2c42f06c91f5e3eb887ca7b710ac9ed44678072119a9ffc09909314ff60c4818509314fee4988838a7f315c42c281b327ef23449fac92910094f6637093d8a7e71c4c38885baa7e32d64063c54d18a1030e0618017018d09b611b826ca7df026424d53ed8c42126c24b80270e3216ea9f5c7150ad21db29f4c1790a554f9e32b8682a7cb195c12a82aea7c7026424e53e18c32191a9efc87511af236446b53dd809209329edc22308894f6621782550cae0abc0f68366a7af1c3c0c083c88e3f10d438f93d58cc61e7a0efc579086a1c843cf41dd83ba07d40ef53b18b3a4ec431d53d3861e042409c53d18b8a09129e7c5eb00c211da9e6c2752797090c9e4c079278f20743ebc9230fad4f1607f80c0a78721ec23453c18e2e1e7a9dfc1d301894ef63db8766a77723c440f53b98506090a9dbc739096618ea9dac88710f54ece3b2864888c7115c23153b191de248446e53af8e721b229d6c22d007a091a9d5c6090c6d4ea60cb8138a74f08b49d2c31f048d4e8e22b846aa743182c31b539f8e76162a9cec467273718ec9ccc87f11e3245447853978cee0b2a9cac5a70b420a6a9c9c31f27231cec364482fa72220ba3e5c7cb121e1b223e0c28f105e1f0443d846a9127224c9c8c92110f54e3e0d580b6a71b1734021846aa7171acc39082f6a713042c09c53878b9e0c8c1235385842e07cc2c1880f1262233a9c1c45d0d2e042c27447eb8e8603d449389290fd54e0609c937f90421fde47d87f6a6fb055436f81710dfe4dee40088d912394dd638a85408c7b025c05e463988be4dd22c5c63d0b1618e29bcc11702954dde30484a70c754dd631280a309354dce1a3832d22914d9638f83e28233025c158829a822f046408b820ca67f210c4908908904f4d94413407180e201bc56b47718af619cc267476f8ede1e143b8482d84760cdc99f47d38fa620b2447c8cd111d4d569aa882ea6e31e0c341892f26df24c447e536d9242224a9b5c34b26d3175c9a548878f82221a9b3c88726cb24844745363924220ba9b0c44707754d7e3058609248522b63e588aca6bb178423a48eb8c021f163e288ea908f1f2c42348898f8a22229adc03321214d6611a833f04914d5e4499355924223ba9a9c7a50d0520a64918828a6a317549834899846a09223e7c7cf1131093611a824ca69f248441347c791e21f1c48686c8a69b2114418c91510614d2e11a8250a693178c30047ef91aa193648187ee8c9319342d08648a68f05740ad802ea68b1c540c48540a687215c4988924888710ac22153418652046c17a4387870e4d041d2838d162d4d061c38cb307162ca21c3c39f070e0e7458e533f82361aac17a533d83ee07fc0ed533ba6764a9c25292aea67712a425792a4a67306140c4849ca66f1e2c3c4845f099d4cd699a92b109624a9299ac4ab094a4aaa998c45f26624b54999c4b1257d4cc625584a5258d4cbe2e086f70d814cae0fc820103b54ca61b483b4848708b41215327a6524cac993532da16a423c18690daa6574cac8eb82ff24d54ca6994831505fa0c448dd532b86060c648d75327a64e4ca69948309063e46b2994d1c9060a496a993d1bd24aa0c349505325873a0e7c4c0532380c60194106446588ae1192839d323264a00cc01b9072a64b4c8c7e9803d1f6d4c8e01a803b00823ee2990c2230881) (ReplayFast.packedGroup 6 0x6dc3a28743273a02143058699021202b431b88ef26c6210c40c828d05ca1ba432e88e0a9831954a6054ed808e02faa69d4d329d7241c3404811a7ea2042496c745101b203449654e9830214aaa73c15502e153963d48442a9c7175412554e18312150aa6fc1790aa65376383852aa9b7172ca6cd49329af4eec31d468583261c842a1467f8d0a1ddc33f54d5842e160aa69c21529a31ecc22154cf8fe221d2a66c2230f6a110ca65c8752993235c2c354c78f6a110aa62c7bf0fea04daa61c58311ae20faa60c0d1098d5036068940ca97f193407a54bd92021a0aa5dc46328f21b2aa5cc099018952de0db94b5a7ee160aa59c7150a85241e43b8906a9631efc43d54af83da05b2a56d4a70b0d20064008874a957195434154a98b06529e46b8904a94b22743f454a38cbe0abaa50c7fb102d527e07b949d8c9a2022a4dc8ad110152663838528a88f160ca1ac7452853243c468541ba92a50363f780f4a7f3220c40a53ed906e205a9f4c7cd10294f660f988e48fe703cc34087f3120d4f562e6947ca7a71c1c49153d181a203d29e6c7a7278715642c153b792021a029d7c86111b54e9e09386b505ed4e763a185c70e894e4e2e693c2996708c465953858ae24e129c3c45727390d7e117835ea67f08cc99f5373842e4fe29aec39727b14c8601b93cca60b171c9d74c9d8b9e4e4a49dc5c7276d24e62559304926f12c4a1a493580723272499c71327a917a621885e892632f34a23492f8856506a235c45708d5119e22b84669253010ca1449278c265032491c57327d1248622c935c923701049c349158b9e4e9a481c22d27a1236622f93ec919b010c9e948c3868a4dca08cc239023108fe116823e888b10ac22242ad88620ab2145c23105150a3e118828e852308c4148428d84620a3224ac45b092911c622c847088ef116423b4367885e0d9a131c22f04c509861178260855f10c4157449188b612421b1c42f06c50d862178360855710c41554245845a0912120c22d0481091e116824685cf08cc17342e384660b8a43cc42b264111062158440887f10ac21f443d885610f2273c45d09cd11ce22c847288eb116423a44e388ba138a272c45d09c9149e2b985268a5715cc29544c78aee131a292c5730a49203e43c880e90ef21e443b486190f2218242ac87910a9210643c88408fe721e43f941f391b207ca405c8d91015228e46c88a290d7236446147f191b21fc2400c8d91001004e435801290d321ac434482590d620923f3c86b0fcd1f7e43587de909721ac42547cd919a1f323f2c8cd0fc922be46688ae9203240c48048a19206228241ec903107922d648d88b4921f24a449348bf925222fa44dc92911352166494885891c324c447047d192621f4245ec931117922ce49888b2913b24c444e48579262215a426c931109923ee47d890e919723ec465486591f62192464c9151191225648a88948fc724543f146619246198240cc92110311efe49087be914f24844534783926e1e0a47cc93b0f05239e499878291cb24e43c148e3926a1e0a470c92f0f05198647c86608b3b238c2ce48df91c2167246ec8df0b39206646e859c902f239c2ce481591ca16720f9c81703e5204e40a81f2901f20640f94805902607ca3e8c80f03e5004e3e880128f9b1f3400947c98f92004a3e1c7c300251efe3df80128b0b085c2b8858511a224a44028177036a249c3848743119e24c442b830f07914e9611685c727490f2621683c8879710b41e545298ae614a2286c5750a1914462ba85108a1f15d428745138aea144a264c5770991123e22d848e8927116c249448d88b61232274c45d09d1160e2b885828aff15c42bf45818ae21602a3ac23928e951c62bc9470a92f088ca33545b886a516a9bac57926e951062199440a88710d4a214249846a0922a4ac22128314f6e3da93daa867184ca1953fd88be4ff29ffc45f27fd500635a9400a7c7117c9f1538d88ae4e32a49c5cb27594e2e11d938aa7af10b49eb53ef88be4fba9e7c459279d4d9621a9364a68b15a49a2535980964d6215ec4390579092e11a824a899f15ec267429784720a5a14dc23905350a6611c82988a7b15e429e449f88be127a24cc45f0931125e22f8496a68308ec9a0437d886e0df21c0c43707010e0e21b838287d310d41f443e3886a0f8a1f0c43507c109be11b826e84d708dc1354271846e09c214ec23905390bc611d82f085eb08ec17a44ef88c213ba134c23704d10dee21b837a86ff10dc1bf42f984760be2179c23b05e50bde11d82f6853f08e414f449b88be126a24ec45f0939114e21984528a8b15e42a245418af2150229fc5790a7d150e2bc8542a673117c99c54918baa4f7287dc23921f5501e2eb9406a91f0b94a078138a91b05bca45c8d30fff246c3ff4811902207caa44c04308d1521e09c9485a84e11a2a41c10b289d52062d586d8a8ff214c45cc8d91171213e48d884e849f09a413580150b3e093aa3ec6c728f711a4a3cc883122151de084944ea8eb0acc04d829aa8e71fe4488547183224dd2a37c23b0e2e1c4417c546d81c60384017446988ae11a2a35c01d0b4a0932a34c5ad004609b2a33c5710f6a160aa32c7150ad21daaa31c59f0499518610a83ef28bf05dc0da545d842e236c0da880d90f22032a25c2232895516e38b83e28b0f15c42c346638cca)) (q (ReplayFast.packedGroup 6 0x31fa69cd6291cc210cc69c816915e5583621a84392c1958ae14c82972c0b168400b824c97b3361caf48bd9068a374401d832d1cba0d1c74296291cc20bec21996052c4650bc5d35605abd20d1cb024bd99b0e58a473095e9086a07ec1018437086639945ec834b1ba207540d48b5316ae0e4ca264bd99d0a58a47308e7b0dee2c0421b843317b158a6af4833906820c9c19f8e651d0a39746e896271b0e39a40d48699021257a417d8457119a1fd43fb884311020b9c49b83bf1d02589472c5627887210cc07f82c6ac4b10d421c950eac471a64084962105ca212442187f9121204dc1d586c6ac430e4c1c89620a85f1a64084962305ca212442187f9121250bc09b5623872a0e5cb10c13728e61b1ab0fc1cd0839587635582f2ac1f586c21a81fb040610cc3b2960eac371754a165619810a02da9b4c04b26d1585e3058c8cac2b1f8c40f56138c4a0a7ab08c43708660ed2a3fd47f2b81583e0eb841cac1b025c14b537f826e4dfc481560b8bc2580602b8476abf30104af8c13726fe0912af7c5e121dd56e602295b8abdb1a8c08a84e6abd723ec41055e9abd2385caf884372bda301aaf4d55d2c12397473496012bda10dc2198e852bde3744afc80432bd2322c34c82e51092210c3fc8909026e1b1c1d595eaac1310d421b960785e60bc42d195f380324d2aaf4d5e9061e3972af7ce85086a10dc21995852be657bc72e56059d0a17347345601ac02580eaff8e16ac0316f412555ff8ba239a2afec6990d8d57ee3b0841eabf310d421b810302120bc472e55f781d219dc16755ed886e10cc1d895ecabeb51fc28955edabda10cc73095f5071e0e5458355f595b20e445df55f39d0a10dc2198e7b18320ecc37b8e60abe357a472e8437086657c2af6d5e91cba10dc21995ed1c2e57c617f95eaabdb57a472e8437086657b474295ef860657aaaf6d5e91cba10dc21994071ba20c04af5c3b31cc157a621a843705e60bc4ac285a30d5600646e8934b1d0a0c8c70b55e78cae1a02af2c42d0e122382af1c04508c65786a7f82428d5f1acc35747458e121d12aefc041047d577606c952cabb722b42ce55d9aac21d02ac4c22101a256242c355d780f64f1c12255d580aa00e403d87d708c9574e0aa87ad2ba30874ae7c16f0ffe57364698586ab97064c3908540a8531e9ca1454cfa99e1112ae4c1772b8f1c241e455c58f4e152c2c1555184425542ae1c2210b0d5706375815906cd56fe2ac81b6ab7b055436f8510ab770b4c35c8354ab731744234492d87ee24b2adbc8d311aa246448086ff0efe19f242ac85511b556d632a8680a817502c63a55b3842e05e42a694b6a6270e6498955b18732054c3708366ab5f17e495c54ab8bf252aa56ac54b15a956b610e8170ab571b7c37d4c2582a60554612531382a6568297cc18303a90496589893925f212c49894121824a048410655a98c6231fa5cbc5550aae15245cb55a7960618c457f55a5828e0752ad1c1db2876061414e55a18f5a540e10e9502ab3f061c20781d4ab3b086c1fd87a9073a1102acdc435030e0832abcc18707cd2d065a0854b167155960ac9578aa730ccca9354e9aaca4e8aa63c4132a71511e11194c68e1f1c3ca7453cd830e510a9dbc55b0c621e9410b93cd276e511aa9dc8e12a75545632b80cf100620249fd864d12025452acbc0ad2b2d5666068959784264f34acac7ef01e5204e40980f2a9fb0884a7e80f4a93f084ca4f81b0ab27174c36c559180aa098aac7c6230539563610b93ccab171c1c3a25571aae206d29c5c2f727161ad42a05589898e561e45088d4ab0b046c17854298b0650a43a1558390aa23e2ac0c4ef0a09553610c954ca88f1e9ca23557f88c2117c29f557d830e0762abdc1ed01e955e63758364aaef00840a55575aade05c2ab9c80f1149527607a949d0369203640681b6aae3202c42f492d82ee1c2449681b6aadf1ffc4024811902206d29dbc8d50efa4edaab6c0550bc64fa22c2c5590b0955ae05a95698fce2212ab3c7cd1069559630095638f8a21f2ab0d4290b05557e4388444aabb175c125555b9132092c00b9394aab322d446955578caa0344a8dd51b098d22fe45f88d0aaab086403980f4aaa7110c0db880b10e9554606880f2aa9f53fc234554d8caa03443f9554b9166233c2c3415182a2053c17288470f9154460bb9510aa931a0448288d70afd551e32b93e510721a02aa2c1832a870614017551187ee5442aa0c15302e154fe0c481daaa7b08341ba82bc90271934409489f917e227aa9dc8fd0d0154e60c3943caa6f060c09f81d8aa6b1e1c3c7876caa6718ec47bc7e711ed54c6a3284fb03b154be23d952d8cbe131a357c6af0f3d54ae32f82acaa53089ca1d552780964d2aa92c6012a471f1440e55218d322062a8fc03f016d547606786570fe553961fe94e4aa375294079465d87ee1972a8cc7970579545e3d38582aa2b4f9c2f4827d01e9544e0bb95118e120f2aa87c61b053154363d4950b88861d14437c90f10dd542645188e4aa0f238c45a8512aa0b52b434055038b0e522c0b854d38f66534aa80c24529ff209444254fd8fde161aa7dd3fb0fd153e6387847b0a5553de220880102e153d69a38380a9e7036426454f18e421512a77c64d01e519763848177085a15643d382170ae2233c468885727ea243c1e583c9036a) (q (ReplayFast.packedGroup 6 0x9aaaebc5a90c9553fe00a824c9cd310d421b8439053239a414b404f809e3cae79585c50b8638aa795cf450ba23922027cbd91e56013a7b3c84f10093cae21c84330d1a0b2275cc5a90c8522de45088b69d27167c2d486469ae310d421b811b05f1356e0aa95ab1aab4dec0b74d3f8cee17fa69dc05700f50ece6bb86f71a890b86020816904fe575a16fc5b10db1013e02782df05f6590c17083b31c920c3476443b385f6590c21b84331a76387c18183b31c4534ee17d9643061a34fc75c42e19c560c3475942df887210cc16f8f2b1e8a38ac2f08d4f00ae0a0c01b8245104620743ee95f685bf013cb22869929fe0b7c71882e1195f0a0c68842e19ece32bc6aa8d5b0c16584c74942dfa9fe0b7c7268d71008a0a0cb23846885bf53fc2f086990466115c21a8437087234ec6998057007209a4135801f0b520a7c70d860b05be205471b888f05c2126a69dc699086a10dc21c9653050609a41358d55003e16a4305829f1a7553fe7248fa51ad6589c6dd84b1292653fc2335645ac8a594476456558c5a2062b22d6452ca310d421b84392ca209a2b29c0452c9f553c12242d78c562062027c435086e10e402782d72c8a593cb28c02105f216ac135564f886e10e4134564d80ae05a403d56459d663ae470f8d3f9d9a011469f82832a36090ab21c435086e10e417982f10b5600841384ef1886a10dc7a8961d1d650b5e21a84371e8a39247d58ec9008a1aac17982f9066e0bec19581031c0a3bc412388230ff204dc0b48d6a809f10d421b84390466013c7a28e491f4a115c6b596271b7612c4233887b110a2094a4982d704d209ac00f85a90bb60a7c40c860b1d3d359604b829e85c312f423a420b810a02d2027c20b05c2353c6b88caf1ab6584c027860b1a75013e6578d5b1aaa1a8c0228437087209a4135804f003e16a46af8887093a21ec29693a3095a35926aaccaf08ae591411988dd1112013e21b843904d209ac027801f0b5235546ad849b097a2482657c04508ae591411984a30c12590c16b8caf102959162f08d54ac87128c732c0451cc93db64118caf91064e8a16bc435086e0b6416b8cae85c334cc105c233086a10dc21c820b050609a41358e2b1c62394c726804f003e16a42ed845700720a7c70d860b05be38dc24d84bd1242221c444887b11ba119c351964b1c790b7e3058457046610d421b84a301224e8c43d88190f7e0b8416f8cae84173db41058f2b1c62344602288edaa9e090a105c429041638ac6888e4d2c8623b471b56438072178402b84590466128c30493a310f6221443e888710321f7cb2148ed807234442f0805708b208cc21496131c36182cb2288ed102a17fc30086a30d421a743d586791c7a239445c964b274621ec44288870fbe11dcade807aac9712b427b8e42ac8b00e4af0c88308d1546e01c88231106119c25884a32a35082e2f0805708b21e741058429006e578468d8f4b04865914411881d1d1a1f743e2961300f217fc267964981d219dc26c5647806e178402b84390866221443e87df2bef1f1403c95f70bfd578601b84592bc224d2a8dc5e100ae206c411881d110e1f743e2892100f601e42ff821901a219e4a8d5613886a10e431280a3053d3db621a842908723d447b68d271ca63ec422b804500ae1784b228ea52c8e119c25884a31b8e3e0404c9612ac8f10dc219888510fa1f7c41287c500f6240c30082fb074a0ed477e56458bc2015c119860b0486206c411881d110e20643ee96438f8a248423b86a30d421a7403d85ff0c021954ade87ab2c7322e44725637aa4617fab18c60b1031580e3fc8138abff184c24855e9876a3aa2a92c7bf10360912a64d4c910a54f1e085869709cd4dfe456888c9d0b1714a9289029d034f1c1214e7b8aee03640f94e778f9a208a739c041062e05a49bf4e698b52007c1384dd18c324f8a5eccbd91cd1361e21c8433058d2f666e88e7717b212b42578e811b0e385e21c84330d1a03fc1664bd997b2385c02285d12bd20bec732d3a3110a397641282469ba3397427f8dd088e317842384e618122184c2494e5d9ce657fc40d8843104223ecaf482fb17b2385c02088230ff204e409b96031cba58dc7424e5d9cf60854af482fb2c621b2436383fd0f520eac73284411cc221c4192884f1cba56c41725637ac7258dab01cbd92c0557fe5ec8e17008257a417d95ff048d59060e98422ac732f6470b822d2c723a1448d96391d0a58c45ec8e170b9e39cc02095e905f6208c41087f911f65902b1cce6917b2385c02095e905f61744b1c8823048d58e65ec8e170ba239cc02095e905f61fe44418139274606b42568e651d021d84b1c564182721b243929638ac7f074c21a84330ec6108ab1ec1a9027139ee73d963b886e10cc1dc4e7b97b2385c73d84331cc20a045d35639832e10d421981ad08463992b1bc4fd1ced58c634c96311cb939ce08581091ce63974b1ac435086e58ce09386b505f158c621a84370d221a5c17c81271ce558a647886349cb323f43414d39908223e25eccbd92c1a3964b148e612bd210d421b84331cf634e46e8834b06660d147428e5d1cca1bdc1df8cb1196e0e445804d3997b2012469c962f8bae093269ccd391cf658a47308e850b821bdc7428bd92c523984af482fb0f2a1e34a488e691d02010cb118e5d065a39943b4962d8e76) (ReplayFast.packedGroup 6 0x65c0624c95ac6a38f434b82fb08ae16c46a28e1b192a39346bb8d650d92242445384e90a2a4f8c71b8613193d36ee3df87f49aef325472696352cbe37342d88e3d0d2e0bec22b8d770d9235963928d649aef24240238d451c361e541018c9f0c2638dc04c8dd10a82073c0624c9f809e08bc6af8818992b16c46a28e1b2c6a38f434b860b192a000caf08d76992b16c46a28e1b0c1658d471e869705f6327c6e6832f1c4e1cec3648d77121a22bc47884e9192a505264fc5b12c6a38f434b82fb193e244436487251b75327e34b8c9e9b7710d4219873b0e72361e71396411c853216b1a8435086e0bc4ac282f30032040c01286ab190a10d4219841d03a614126bbc457009e08bc40a8d5f8bd638c264fc8af110613a49c68c958a2a128c9f18e36990b394c71e8e2b1b9a010c3488e27064232546428d651c99325639286c9122203143fc8197271117f621a84370bfa581a642c043086a10cc190873b2722325464f891107de580a2fecdbb2bbe3924b1a82fb065a0c9c6af85fd1dba37747738ed9008651ec9c845fd9abe0cb417d8dbb1dea577c7249635009e08bc2fe8d9f1e723c04b06845d0d2e4e4474689090c1620642f18f448bfb0bec027822f08ae17f46fb8d7d1bc61a5cb06873b1ba61b2430589091032178c70245fd88ae1e3431387950ed20bec21b80430bfa3e2c34b810b1aee583474f8f1b0e764e44642890918fe3e041c98c2e9aef042c34b804303f6080c6cc81d52722242448888a70ff213a49c48515035a15b46da4c85886e10e42198c872c4232122fec78d0c4e1e543b482fb009e08bc2f1827b0dee17f434b962d1e1917f622b86c712122444485881911061f149c6862b0bf9357e19382fb1dea577c72481671b0e384477e8d5f1aee3c860b4944e9b773bd46dd8dc71c2e3ec277ac435086e1aac19a82f29b77577c7249635086a10cc7d58dbb1c1237047c8804302161a5cb048ef50636583c1968f2128923e92b07c435086e0bcc2d1942c9b77577c70b8dbb1b2658261939608abbf10d421b83332b0936ee21a84331b760cb4b07841e9b7707ec1018d9903aa10d42198dbb0dee5132a24c6f728921b1ca3981389f57367ca488f4a9c9339242e085cd1e8939260b38d870b863eac2e18435086e1aac17983351c91361e1698e2b1de20cd47a8416785a6013c0b385d10b9e3bc47a882fb06560cc419b8edd1e0237a413980411abe577c41187f9027206b427e8f3e82cf059c6c3566f803200940605661803e03026b5c1970185342e00c8cad804a02fa5e6d3a3273218da1d9cc9d2bd64e920b3cbcd02ce03fc6be4167809e342c13980e92cea01145e683b3062e091441188210ff21f7447d80751b76059c027804501d209cc18b824510461f7403a87f91959357e0819660995b0c5c0229635086a10dc6af8d7702161aac09c966f05f1059eb1a8435086e10cc6af810b0d2e4e2409b86c70d92059c1cc83ab1ad60fdc6564d6b8d7258d41698435086e10cc1cc83ab195a05dc2828547036e200c42b83c92b921a543644d0bacea01145e683b32c6a35ac07f8d0b1b5e35f46c996732cee371ab39c3232ce60912b3bc435086e59da6b5c04f04ea35aab3bc6ab06560bcab3ac3b31e8959ce34b810b08ba013c11784291036208c41088a70ff223ec27384e9271204dc36386c90dbe0554383855302f208443d186ff26fa247402a886b03e61efc045852a80eb01540b48074acdb182c31d83f728654e4634b9390979b0ecc5e68f449f03013c1178435086e10cc60f8c310513097414488189acb168c2d8864a9a8b10d421c8d64979b10dc21a958506520bec022964f009e09cc13a8d4487670b4c0278435086e09dc2f18bcd008a3e044168d712b0a1a4417d83291206206c410934f11f60ecc02a82632cda09821d9cd7707661b1a7c0cbcd1f02011422b804f0bc609dc21b84331a5a015449a887b110a21f49a788250f8a098c48190ef071a0becb38c3b51bb93e065e68f81008a013c13b954f120559be0cb8f978032009407f80be9f032f34022804f0bc609dcb1a8435086e10e417d832305e20bcc08180250d2216c4355829f1b8e3a947cb824308ae013c117881b114e2064274860b0c2614547d88dd11f012f361698435086e2f3417d95851de20c8c6f44bcdac6a3ce422e8d9f009e178c13b822f086a10dc21c8bcd05e256141798103004a37a434885b100820a7c4818e8d1036229c40c84e90c16184c28a8f4b1ba23cca5e6c04f04ee09046cf8bcd1c2e3d2ab33c4350872186c6b24bcd809e09dc2f1881d0f8a208447d8d9f179a17f433b80ff2ccd2f3621b84332cde3d441958bcd1db959beb1a8f390dee1a5c76e8325193a3c02b36c81d0f8a208c3ee807900f61804067821902a60e6437080f306ca213c3f6566b8c1624eab34c51709254dde05b855326ed599e21c84330599584e03c936f0bfd36a66c596131b5159962f085fe9edb3db412256638b620a7ab30c10b086a10dcb1a82f90d563e5ab2fc1090216387cb1a8e3cacbb1f5c2345463810a021c74696131e652f6601c84690fae01e2027cbd928c6013ab2dc4f10a8559664478814acaf21ec23456478f962232b22c61327da50cab21c2850072221443e87df0f8a01ec1cc90eeac4f0e64afbc3ab183d518e21b843904d2005421b843928c6)))) (q (q (ReplayFast.packedGroup 6 0x10842fe960d1ba60efca198df10f2a080c27984fd0a8237446fb45fd8daa210c22b84390866042409c81ad09fa13cc7c386a305ce0b941df83f707de3a6c12e8c86884317440228dd71d5a0c7412388230ff238dc0d684fd1d890d7621a81fb040610dc219842081a71744022843503f6080c21b843306aa357c69680d31d5a3b4c123882310421fe447d835d084317f46448c8b03b215ac1f88c8e86bb3ab46eb884506ba3b049c4869708410d767568dd706ba06b46bb435d9bae07ec101843302760d745b584f103b10d7621b843306b9211621a8c0886bb0e44af440d38ba2011422b804f086a10a421c8433108a38447938d270212091c40d8823104a1fe409c8197035a068c0cd85fd06ba30f46488c811aca034c4078c9311b6519a61ec1970bfa0efc61e8ea4908b013c21a8437087232146f1960d108a374a642c6990ba2011402784370866042464282471036210c172835b076a3b62642c1090d3217440228c85048d34b66af85d1008a363c6be8d991b8e04241238699190b206c411882110861fe4613c8fb162b0b9c466842187ee1b221a9cd8b09f6059c6ee842106a6357c71888230ff2011421a8437086634b420e8197027204241c38ea88843174402284350866364c58a82fb084257ec6994b158ba20114718882311064e8c613963f1bfe37dc2508b151be1309e0228e3110461fe421a8433184e38dc0cb8c85083938de09c810b09e63b02718c5d11c4f01141234c2782121744022804f1036208c42188a70ff2220c09c93a31c460d6c61382e49c4713cc27e8ee71dd6387e2a88cb4984f1a8c3ca8203086e13cc27e85411f0e15446134d93809e363c6be8d9302120c2c1ad8273048a206c42182e50d4613cc6d74ddd89f6362c0b38ddc9c0b295437d4d2d9abe34b47024ddd9bba357c70dc5d11c2f0114aa782469aef13c47624d5f9aee375c1918ed29a6734cc704830b1d9934ce2e880451c2e4e8c44288251a66357c6eb4e179bee34ce1858d329bef37fc2568e089bbb0cf4b084d8b89f6059c759804f1bd2362c1ad963b1db9362e0278d8b00820c2c0848dcd1ea213cc27e8f391e7e1a8c1728849108e1fe44578821027232d412281ad0a2e172c7808f33162a3d2a6e6c5cf0d3209146e0c2e51086206a6d4c04f1b1709dc7a24d87842a554a6c1c0ff018534b62e88045009e09dca808457126a34b26bbc30d061638426b2c5d1008a115c117825504b6549258ac761162932d608a8cb49abf174402284370866091c17d82ff2ce134ce2e88045086e10cc76284ad274622144128247062e57a2210c4350866074c3b18420996b1a8c2744cb19cf6239264ac3bf1b52362c0848457086e10e421981ad07ee0fbc6da8c831b821d7c65a8c8705ba0972641c4a30c1218ea12ec04f045e10d421c825c987b013c1178435087210cc16e83ef1906097612e825b102e1efc301807f053d30c600782e6962b174c30c864a94ab21dc48f4845877e320458a8c8889f7059c7158d8309f6295442296111c452da66408b1584aa2ef2422ce1f16d237344228c9491e723ec47948459c460d0c72985cd05f6389c58a83bf0d320b9c4248845108622bc41889090d921cec39e8e4d1c8650cc71b8dd10a2a14b42748e3c96d3387c0fd820302520d545b484fd03b1212e173884b102d2dde421886296d3389cb068e1b077e10d42198b5518621b541fe8c3c94ab059c70f8e2b09f6388c52a9610962f12b42354a55886a10cc17d833b067a3734729810900861a6458b89110ff204e40cb8a5508452c5e2e68043086a10cc364872508462b260cb948694ab394c34c85cd00860bec392947b0d910166117808900b2004a2fec435086e10cc6448c8b07de2da227dce1f009e0d6c6c18795040617f42c685c90b9a39347298ac914aa2c5c5bb8dcd09f638f428181151c8615041728dd1109238dc457851709d12dde0848043026e503c1724b17809e0d6c21b84332bed2b261808b171b992956b338e1b086a10cc52a83bf1c4e1d8420f84230692065c6e681090086523a52ac435086e32c22fece1f0bfa360c6e68b1714aa14047298ac90d32013c1ad8437086604541728849108622bc48484e90d921b1c1d58387028e13fc5bb85531c852c5e21a843305f60bf4b0f8e2694ab373452a8b15822a2b2627a8e3c94ab3734027835b1b0603fc27a8d331c7a00e435182e5109222bc2748437160a10d421b8433028e2c5458b8a55159206041f7949e9a67013c1ad84f51c7a1a8c1728849108622bc48484e911064e8c69985011ca534ce364854f09fe390a2fece1f009e0d6c6c1810900860c042fe8e3d1a6604dc3fa87f71086220417293a30d32394c70b964b1c9934ce0b48d328fa71f4c4424c858daa108a2fec30100860424027835b0d460b94af0884882cf10d421b81670bfa360c6428e530d560be46a2c019004a4f12642c1670bfa360c6428c95ac1a386a642c1672c6a17f471e86971c92360c64282fb1c5632546b88dcd086a10dc17c8019020600940218d5f1aca39346e8851509d222c43fd8d449acb059cb1a85fd1c7a1a5c7248d83190a0bec7158c951ae2373421a843705f2006408180251aca1b24392843327224c146c34d5f9c7a1a5c71b86131abe010c3fb8d449abf115c027822f1abe16726b2c04312221fe46a2c139193f) (ReplayFast.packedGroup 6 0x2bf2760c51716834ffc7bd4b378af23a7a567cacf1f3a2b1c572854d15f92b962bc8afa95ab501c3b34acf959e10645728ad4963f12bc9d14ad587762b52567cacf0f261e2c280876a96370e0c1db4acf9e3a3e740fe82050af2381c0ec81ad15a22c6c5674ae595aa1e4c3c58ae5163e2c9636a876a963f0bec39283250ec20cec19c8ecb1f5e381c72581090d32173c0208b0f826e2c36a3986c895cb1e4c3c58ae38eda0cf43b34ad59f3a1e4c3c585791de62b54587876b161a106c20b8ae515c62ce42a68ad295c73e74779878b15aa2c3c3c98b0d0ed6106c20b8ae50af22c7c59283a915c52c7e2a68b1b8a922b32572cb3d164e0ea45724b0d95aa2c3c7d78ef31f3a2c3418d8ec11c0d2c3e7ce8b0f1dfa2cfc2a78b2e963315245994b0f9f3a15e459b8b3b0aaa2cb256acf9d0af23b345878b190daa2b5458d8b370ab22cea58dc54d0aa62cfa58ccecd161e3bcc7ce81fd040a2c640a381d8963308243cc857908360cc420a837f16362c64592839316712c6e2bc8b1f164e2c6c1c98b3c963f152c5958b1f07262d02587cf9d161b15e45878b0d0a922c22766cf9d0af23b3457e8afb1dfb152c5814ecd9de63e747668efd1c960c5c786c5011c0d3bf677982fb0bae50b46df93691c0e06ac56983a315893b3617d8ef30f261e2c0fe82051d9a3c740ed876d06223baeb0d8e4a9d9b106420982fb1de608243cc86d10d9a0e1c766837f027e0bda766c1fd040a381c0eb942d1d993b9e74d8f7a9db315e42bd93ff092e38dc6df86031f523d9422c85c91d364e6c49b4ed381b254aa766c3171c953b1674f85049d831e4c3c586b90ece0c647268e4a9d4b073c0614e9b8af215ec9ff8e371b7e12c47d447d98fc61f626c8cd910889387ea5386829c231ecc21f4d91a97a21ca437c86f0e85309e44287df1d3634ea08ec11d09dd1aa66df85c30d52366c7088c271c3e36040218469110a1fec4128d911d82372c27e8db9035a04e418e8ea49d83366c19082451d4936462bc8103021604246d98d910d6a13ba70fcc271b7e1aa46cd85c303fa081427f850109ea36e40ed8dcb1b661cf434b8e1f08d2220447d86c9063e0c246c28d911d53046ca1c4e1f984e01147268d84984f36fc3548d9b0b861e4c3c581fd040a387c02280431b0a3604613834b0666365c2298dcb07ca1bdcad2944c9c3f0bec6df8e110d52366c2e18ea91b2e11a4442887d0ff620943e282451c3e361437b8dcb06960cd46c08d91021204e40d684fd1b713aa617d8e110d52366c2e18c272c9e3612708c6a91b36170c7088d971d520bec6138d85008a3b046c083430652372c6c8869908d2220447d86c909fe1cf46dc4ec19b36309c6c280451d820cac6e58469110a209448a4ec18252366c6138d85008a0bec1aa8d91021213f42348db9110a06b43fd8138984f0bec19f8341064e36046e58d9100861a64084846910f6221444088430ff6309a754cd2b05063a96a718d849d3f1184a0046a98d5238446cb8e491b0a0a0c6954e498baa38f619c824a9c230a1469546a99c92170c74f8e3d1c6e21ec442887d1c22210c45387fb104a1f146dc8e1f09fe1aa274fce490b864e8c43d888510fa210c45387fb104a1f1470f8e9f0d5336047548d970d520bec19c8ea48d5336043548dcb29c6361419182448d5307f410285790af61d84a1584fd0b621aa43558db903ae36cc6c88cb50a2e36b424f80a3286e1092754c6f71b963aa4a1586910d521aac6d98d9102160c041728399026d3aa617d83471d4b09146c24e9f9c92170c9d1887d0f8a387c2808dcb1d3e1bdc19d8d969d3f39242e193a3110a14046e588251c9a3614122831926c2365a74dc87d0f8a22143ef887b110e178464080570bfe553403c4e539a76369a726c5d52a4d392602280431b0a3604721c5d5068a549a71ece371c2236e427f84690086360271bc5790af6388e30c84969c3f57bc6d34e11894212bc6d647478f4e1d1a6ffc72103260f9a6fbc7a90e0e542a6f8c609179b17245e64de38d421c241734ddd8aaa1beca2c85829baf1044a214ad5959e2b545684dd38f6e4f026e3d40f05cd36d6ab185fe9b5f1a343244d99810e12a4b344d939b260c341878fd29b273f5c1918fea9b1f165c2744d8b85ee35f62d8829c9aef4e04a494d65a71213a445387f4915f32d445788489abf139c00584769a674dfc2714d2d864206a49c44d278e2a14f264ac61b0c8d324e346864699230c740d49381048d323e30c849a991716a41364c898c4a1272643c087095602d2041c45d0226020c3df4c85ab060d9a27dc0870c1213ea640c5e100ae11d261ec321272206a448887f927112dae1b4826e96d31c5c3b448458bc656423e1c5e10c0117f641487c289f712ac24844218ff604da1dac4b127450d76369876886a700f401b8fc481a713ec0b38d8b008a17441a980d306ba363c6be8d9906160424123881b1046207c41288430ff223c409c81ad192a36d417384f70d4636ba1aec42106ba0c141858de286bb10842e8804506ba378c12381091036208c45387f9110604e49d184f309fa3c3470f8f1286bb10842e88045009e10dc21982471036208c45387f911064e8c2fe835d06b621140848139076a388a422c04f086a10e4b068dd3077e2da22fec0450ba2091c411888327461fe440d9363104a)) (q (ReplayFast.packedGroup 6 0x1f1434b8d250dee3bbc6b48d6f01ae166c7d185c115923de47a184a5274621f43e28d691ec2015c2bd8bd92c9217fa6b7c28326b2391a692c0d71592170436382fb0c0235a41418e4719af012c44c4b41807e3d0a59dc5d52a712b262f08f608fc303b4407459b814a035c0fe82050a02380c6fa81d70952021c2cd8e0d0fc237b42e1803f163e21ec44287e7016e06bc5648de68fc312a417d87e11b9e171401e8b3b1046220c9d18dec8fc31f8445383351bb22b342798dfa8fc30bec04384a90fc2206c59d8dcf068e379c0d780b7007e37b259dc5c527592b3628b8cb495931d84453936d084a13cc6fd85171b3232d43098dd9079a37522cdc0870952035c2df86091bda00fc9d1887b110a21fc9b687e711e2166c24948618d56046c19b82f68b37021c9bb40d781ae13f45648acd10c2166c0fe82050af2075c5af4acd8a02035a564c0d71e1a166c6df80d7035613f47ce48619e92166c6df803f01ae13cc27e85011f1e3e7470388610a2e06ac7bd8efd1c6e3a847d488c5ac3255a4235459b81ae13f47ce84f31f1e23047bd851711823dec2cd8f64918315e42bd93fe8b37035c2798f8f1e921404703804309fa3e74430846510f6229c08584e90b36115c44288c1118a11bc009807f0d3e16342cb8cb51d962b3469281fd040a15bc048808f1d422b247d485d30c360a7432383cd09ae07640614ac990fe23c444088cb0f92157c2ae82110e6e2b3a3e4c21d0f922b3a462c0d709fa3e7443085790af6334a460c5790af62d0406b84fd1f3a21842798f8f0af2145c66b48619e92128477347d98fb201e23e4c7b10f4e18ca0bfc697161a4e2206bcf4902fe3a6c7bd84a51b7e12847ce80d71f523ebc2e685791ade00e43e48e071dd613c47c78697021621843648725159215b2430cf491ade3ebc01c85cd28f51f267a4817f1d363dec2508f9082ff05fc7a444c3915a1f220bfcfaf02fe010c70384f51f1e1a5c01f8dbf000617342bc857b09fe3e74231887b114e3b04274417f9f5e173456693a3110223ec59d886109b61a5c46081290216130c36086c706460c6c09783211c963bcc78e850502fe1cc47248fa882ff4e8c43d88a709ce22142a38f1d0e0e1c9456681550fce34942b785790ada074c6df8ce7011605fc05b408b843a160c46988cf0ffe22f43e881710a56022c07580b289872b347d788610d2e17349d1887b114e230408584e70252136c59d86df0a0a151c261831b0d7e04bc4628ed9843a1eb42c18b35a8b21bfa462cce90ad62e1a261c547159a1a5c2e693a310f6229c08584e70dbe055444088fb110a1fec9b68d250ade4e2436482110e0e1e8c26186ff02d235ba261c179123a245c43581f311c2248c04584c30c1a1242460cfaf10c21a5c59d85cd2746220447d8e07118a1b244608f90918b23147038faf10c22cec35f84ff1f3a145c76c8f7a918b3ebc4308697167617349d1888111f61b047c388c18a2e1ce459a8f7a90c32cec7d785cd2746220447d887b108622145668d250ade15e47c7846128023b2c02c84f51c0d016634c87fb0b9a115c18788cd02121b24363821102f2378c17382e50aa614a41fb8153118223144278861101e56c402c951296773ebc2e693a3110223ec44287fb10f6210c22b8acd1a4a15e459d8f8f08c2500476582330d3213c47ce84f51c0e0c3c46681090d8e08440ce82e502b2156436441598ade15e42bd8cf519de0564ade80d5100b22d44024b3b9f5e17349d1887b114e1a5c274810b1c0e2cec7c8c4ff1f393e1e7c38f9c99e3055410e87a7291a160a59dcacd1f5e17349d1888111f61a5c43d88a709c613a40858f9116763ea25cac3ad26f92cee2e693a310f6229c34b84e90216381c65a8ecb09c6220447d8885104a2b342bc8b3b0d921b1c39e8f1d1c860cbc7258ca9048a0eb4ae94b3b8b9a4e8c43d88a70d2e13a40858e070226003c56684e302aa220444287e71a4a15bc2bc857b16763e9439e86bf1e3a33f4678821d0ab205bc5ca87fd039a1f446df80d101653e9646588fb0b9a1574ae986c09f23151c2e687930f1615e431387390ece33fc36486c11f170e94ae940018946182445588ad112a2204249800108d53e1e27f8e069f0301543df4f3f8f962202793c59f2bad3bae17d83231dd52db66528b6d0a9a328a78dc4a527452cee18c831516753c4e2bc857b0932125c01285b109dd108621088849dfb15e42bd80a30c4a127a59fc6ab05ed2cee78e8e431c952cd671b8fa896431c942b64acf8a12141c26084bf27b12b362bc8acf159a1c942b6819709fe13c427e8e071e923e3c7d780430b9a2c66085948502652b3658c8fa9159a035c7a44acd96322b3c3c9878b16662b34572c4fd0ed12b365978acf166615ac56682170af22cb40bc8b191f52151c1f587631f5e13fc2c08e071e92233c468804315ca11ac42b93f5061e21ec0db8ecb27ae4d8c5909617079a3a8206bce9b09463dea06ac0d501ae1efa58ccb1909fe2b3a58cc5790af638dc7bd8b1916762cd423d8b329633381c567875f0eca3ebc78e83211f5e2b3c2788f491f1e010c2e6810b0d2e2c3a572cfaf1e9215e402185cd271a221444087fb11f604dc364810302161a442778f8e959f15e47ce8acf15ca2cec58c8b3e95cb2b947ce4ecd8bae50b220fc447079a107a572cae50a96) (q (ReplayFast.packedGroup 6 0x3a6e305857b1046207c3f288f10416592431b4e07896200f42e2822d1e5e346479e84591c0e206c3948d529c0f182c9b188192c2e1a8c34b83bd1d6e21847aa4dbf91ea1f94b0c81970295357e63c854d18e534f602f8efd1baa3bf406b803d0b8a13fc74e8d3d1046220c58f8e909a7b00f43948d3c9a4338dc02f4b8d822a0b9a5a0c21329392cee2fa88189643065c590490b8bc6015413e82608e5317149dc460d809617ee1a288988b371644363408b8eca15b202fc05f09fe022a2becf990dee3ba22b1c61b0539157e025943e8a1b178471a44e184461ed422293df292d107eab493a28117017c6fa808b1bdd069e22382d0811737b401f80d70b8612949d1887d0f8a220447d88850fce021c39985470af215ec27e84f11c2a37ec34b808b0bf61b0433b872509b215b407481970165022e6f6803f0b8612949d188850fce21ec443808708b61ccc686856f0dee1bd46988057190211dc260850912161ca4290851f147225c49c2808a821f1efc270881880bf035c2cd810f1bea37bc70a8e031bda170401f8b1f10f64db42548087014a07f410281d700be124c3048e0d0c2218342cc8597091e1ccc443845b0982107c0d3847700ae34c20d3c5c1007e2c7c43d846f034e1efa20fc4db0a09069e0ab85c1007e2c7c44088cb11f634342b785791bf61184a008dd90222069c36f86c10d8e1cf4181830d083d069e28888bb116a203c47181a70afa157a02fc7330b8200fc58f888111f621ec443845b1a1a15bc2bc85170a3637ec23094011bb208cc34c85630de61bd440c860d090a239445c8b3b0a1a144402f8474967715ec676854d17191cce2f08dee8ac71a6436086c70e721cf4181830d1c1a107e6f38ddf1c92373a087cb410b36035c3c9878b09ea107c22b85c3007e12bc08785631eea3e1434b93a310f61c3440c822d046638ec75f8b3b0ece3dfc39c8a3c8e1b17847ac4563895e00fc06b85c308ae13d42b780871abe34847cc870d126a21ec442887d110e4db43ef87c50926124428d85631eba178402b84bf0e6611da6afc4af007e366468fc89327451c3627a8d62821f2d042cd841f01ae13d42c7810f1eea3e6404386090c2618343088f951d32358c257803f0b864e8c43e87c5110a1f7c43d888709ea34842b7870d01d21a347ae805708ee1ccc13e82cb056239d2399c60100f61bcc37a96392b791c36257870d007e170c9d188850fce240c43e87c51a4215bc05981af033e3c447218e41050633f45ec86f30dea014c9ec470d8b8601440758bd90ac70a0c1428e4126b23ba2087c5971682166c20f84af007e035c2e1856f274621ec4428887114e1f9c2b18d1f1f0a357438684e9001e002c08781130e6619644818b3901d62f6414182851c764d647724b39aae6131a481c4af007e069c07680b28e1b12bc01f85c3274621ec443870d0e6732047ac470d8e1a347c257803f0b864e8c43d88a7110e166422b856f16721ccc26f80d512051cce3998f589207196468f856f19ce1bcc37a890311c92ce632c870d095e00fc2e193a3110223ec2cb854b0d821bcc37a88e111ca233c48181e30b0d240e45184c68e67165c2c78d5e8e53137c23787be8ac72d042cd841f095e00fc06b85c3274621ec45385970b1e021c3048517159a138c274800b0ac63ed476b8b3b1cae35ec43e87c5110a20943ef84af007e170c1418cfd120617fc394807b0f560e946ad45638b2e166c5a0841f095e00fc06b85c3274621ec453851709d2138c081936d010e123c566861310fa1f1444088cb11f622143f386030b1e158c59c86c10e7a33f46a08d4d1a7a1ccc1e68017053933f62e182830c012ce637b890b8af2337cae98b2c8e671b04363873305f6052c0cb80b30abe1f6606894fc8ac7166c5a0841f0b2e12bc01f80d70b864e8c43d88a70a2e138c2748157010e21f43e28881119623ec44287e70b1e158ca3e86c10c021ccc2bc8cfd167215641d095030f9f01cc059456381ae1bd437b86f30b2e145c2748103159a158c7108d0f1c4a34dc19487d904fa0edc1b48e188ac715e43e79439032e158c35f8ca28f9f0ccc19f8eaa883f13d406b8f371eaa3cf42e08697083e1bdc7708d190f9e18244858f4f1c5e1754a0447cf8a2e116c6cc88970f9e22b440a801109d134662f08f2e921715bc68c860d01ae1bcc37a86110f062404304858f007a1a5c2e08d5305061f6445487c50d0217fa3ecc60d0ade184447288b911ae145c25480870af215ec27184e90016055c08985130e52161c5678cee8e53069c07687d90165107e7aa84f51e7a1a5c06b85c10952021c68c856f1b7e3adc7038e2f045a1ca42c786131d22107c48587c50c02392e1418d52883f1b0436387250e7a0bec18c8f05083e3b82394c5170d2e170422d8d99112e1f3c47d88ad102a1b0427184e90bba177c2f087290e66055ca834e07810e12a42e08dbf1d6e145c34b845b1a3215bc70384e309d200440ab8e4b1b32225c3e788fb102a1b042ee85df0bc21ca439995069c97182459d8f4e9c0f22ac45388951212124c36086090e7a3d3c7218f049b7f145c34b8acd1156229c44a890909261b0436386090e7a0c347a78f051c8638ba6b7c51d0a364f6208ec5790239349608d82f696832d0427a8f889683166c7bc80d71f462d047a184a50b824e8c44088fb10fa) (ReplayFast.packedGroup 6 0x177c2c885db1cde1cac6ac88531d761aac19582f5004209ba429c04308d221ec45388430212513c172816106ce214c27988b91eba144c273472b86b20da475d810905c90d8e74c80431ca214342f085e31bf6177c2ee85890b2251f437a85f71cde010c234888111f61b24a3e83851a3a15bc39588e3109e3a8c75d8363064e0da45dd4ea3808611a443d884302120b94ad8944e8e5715e4383872b178e0ce47834e518b1216447284e998bc216242c8811d0bf6143428080451ee23946a3e84690bee540270ed5eb0489383608e850c9c0721fc47886329bf717847718e0d166e35646fd8f5d0216380a6fdcdfb0bf538366fd87330bc23b8c75d81091ab2380e2c48f211a3137ee28081290f0614342f08ee30b1216447b886f71a320114a3e4df5803e03126ead34f0fa93606364804528f5357e04b829a9a0f14042fd4d018fbe2242679c05f17121aa22fdc05f1b0217ec5c48e0c99b70da41794b898af61a3451f4ad58e4a1922403c5790af6026424f45fb823a373c02f8d8101ae37b42fd88c11be917ee02285c509464e8c44288250bf51a4e04b93c48bf71ca4698411d8bf631743c185fb023a5244706411d8f0637b43c1857b0bf615e470a93ff1bea128c304862708b61a4c08e80d70b821ccc02487930f16201c6f78de70ed21cec51e4a3f81fe1362403c8151106118a349c5790d2e1a646fd8e9f1bb1047606b87830bf6047402f8e151bbe1bdc2e087330092151c2bc857b27fe37d422d94911c1a28fc1f581d3018a025c6ea8ded0946336c5c48ce708c6085c0dd887b100e2cc42be88b502aa1a5c3498510947f383470a87930f1615e42bd8de70ed21cec6798d0108f633aa3c1c4ff023917ee08e805f09fe36022bec2310b7e58c208ec7930f161e0c51f8ad5147e1e0c02f811d26b215f46dc8dc50e72501c6e5457d80961e2c0fe936b0afa114c2fd8fb51f461cfc79445fb9a0e1ce439e8dc50bf63c92683cdb91f421cec78b85fb868a0734213457d868a092208eca3f0096017c06b936b26b204747d18eef0dee31fa08ec04b0bf6012c9b5935901ae341c6af8e03023a387474c8f111f3215f47284e998a2e3a644608f0a9d33035c74c88c11f093a6637b8e51862a051c60c4e1d9dd2230428b8ee4823b04740a385a32a4d380e2bc8c729a0f07f410285791b96365c0ed86f71a0e34042a68b9c9a7b0e74400c16f1002110251fc78300be035c3c9878b03fa08142bc857b1b021ccc7068e03009216fc69e8e150ece1ce49ff8df508b618242538a3d147e338c674854d0a2e2e2c6fd81d92802376434c859d11f64cbc6ef8def8672226231ec0ff0c79357e2bc8d5f16cd34f602f8d8118bb0124b17478380be1e0ca488d808f071e0c1a5961b0d531aa46d147838f16390c3c9876b1b5d109608a86a31095017e02f8e3708491cb60d780b6884b017c77e80d718ba16fc39687331baa08c4305842509e213f46fd8e151bda117469e44258e5a1e0c6e7805f1dfa375462e80d71c0612cc05281fd040a075c30587330b7e387470a84f31bf637b401f8def0f824e1c35183bd0e4a1cfc6ec8de7066a109270ecdbf1bd91cb662e878300be1cb406b8efd1c3a13fc7238e2f0966182c04285bf08ae00fc6df8e5709ea390449b87c110f6221443f83bd114e1f9c4788861016e18ec710855319691cb662e805f09fe1cb2703c1d10ad933beab190ee8e5b035c2df8efd0e5a33bc74e8e9108ae13d474c8937110223ec70386970d81381e77e94071d4d1b0639c86c099df035c27a8cef1c0e14047aa4e0781ae13d46778e070b7e37bc34885011f321a8c3e08ed7077a046c19982f69c0f035c2f085011ee137be22b860b04623482677c60b046216fc67784571b7e2b247c48d3d8d2e34869fc893699df182c11885bf1e7a34646778f428e5b035c2df8efd09ea14043968e911e7a34647a18f550462182c677c45d09661ce434b93b08e5b3bf423c872d1d4e1bdc9ac8e888e5b12c401f8def1a7a182c04284b1007e16fc2b785790af64e1c69093a30e6e1cb436e887b110a21fc9b187e711e2585c1469619041618dc21685530ab2033c33c8cef2a1254b269ecfa3069634f26f7c4b1007e13d46df8f890d2e34826dfc4572cd64e6449b4d3d8c1616fc9c38d210e4a1a44a184d218c1608c42df8457274621ec43f881911e217cc31b4c5d81ae31742e18f4e98bb035c02f8e0d0f06394427a8f951dfa3a8c62e85790af6125c30185a11e9e00fcb2b845d0462206435195391d9d343634b86c691430bec66b478380be035c6908d3d0f06383462e88a11e263e5262ec5e11ed5228662e85c5045a15e42bd88a10c06125a62ec03d10361ca46ba4c5b804a052a450c45d26c6206464686a30d2e0ef476788611f691e0e69e805f01ae36fc70384791a1a1ccc6fd8c5b1bde021401e856f0f060a0c698478388ba182c2e2822d0486206c40e9363110e20643e2828d0d3e1a6c2ff86790cf61e0c41e88a1055e577402d847498b711743058085007a1714116856f0af215ec13b8243103620749b188190f8a0a3434f869b0bfe0a8c152867b0f062284a968c5d09ba316a74dc0552641381e789805e9b7f34f4305805f007a035c2e285790af63c4c24c8017004a381c74d94930e520bec6df8d530c6e19dc26c93a301d23a8644287e70415))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec2ca8059001a214c2fb823d0f92389a2fbc10b00862b246c28e290f9258f2283c59500b2170c6cb805f0076042c23488850ff6141c71285d70a463b6c0d4813905f6092a291c5d7068e092a283c5f70a0d14662e9861b0a31141e28380450b8623b2283c05902b2170c2838d851b2e04741a080431a5611a443d888510fa221c3ef87c51599141e2ca81590a0e351c03e85c300be00ec234887d0f8a18042ff87ab110a1f7c43d88a726da221c08586b900ae320423b8bd90caa56ac06884fd123a143c4518733098d141e0ac807d0b86017c01d846910fa1f1430085ff0f5622143ef887b114e221c2ca810b0d7215bc5648d0f1a6e015c6408d3b08ee2f6432a816102ca141cad580d1122e247c40788e10a461a7c2744acd80fa18042ff87ab02521ae40fe820500ae34ec23b81652b56247427e88d703ae161c5a4812f1791165602c81590b8613cc35c807d1b66017c01d846910f6221443e88870fbe1f142ca8ee9159a18042ff87ab1ac6015c69d84772b7a56ac4598916959b13cc5648e410506358a564c5d713730d04125459580be00ec0ac85c308d222143ef8595050a358a2cac03b2c9a358a02cc5c309e60164683804308d22214412859518ba39041408971862e09122cac0591a0e010c2e18469110a209400684f31dd2358c62e8e410e560bec18585951d8522ee2e9942b0ec216c432248058bae0d049a546b58f5a56ca02cc0590a0217ec02185c308d2221441287fb10f6229c085800d18ba1ad427e8807100a214e1958594900f0cf49b048058f9204e43958e47035a38a23e4c7c91c420c7475747c986160c1c71445958f260814355836926520bd417984470042165235ac4fd1ad223046ae8acd1a820da419583b680b3016435a8281050a317469b46b598ba38942fbc2831a8d016662e81590b8614042fd804308d222143ef882504863894b268d36801b00342fd805f1b12047470c84f51cea1714116815908b201f402c8e870d2e39b435a846910f620642fb8cf31d050166683800d9cda1ad42e18469110223ec44287fb00b239d44028e7909fa3a1c0068e830f920c8c18d83211c32398c7248e668f931a5c2bc93890e1b2c84364400d80b239d40ac8e6d0d6a170c234887b114e1c344028e7909fa3a1c34b84e9100e39c428f852109ce21fc47888871a26116403e84a30c12206400689210c1215bc51c87c912e1201e0ac845900fa3bf471b8e5b0afa3a0a402c1591cda1ad42e18469110a1f9c43d88a726da016473a870d1a2615e42bd88051ce2126471b93ff00fe3a0c6c484b3271d20162b785790af6145c25084e519be13a466985970d3e124c5968ce1011e08743d68ace8e67145c6c78d9880b339b40ac84590b861ad4234888111f622143fd887b108615e423094011cbe08cc26d870d1a2615bc27884f31cf23a1c187869900b11c362bc810b021239d474f8e5e8d6b010c022811d1c31165613482b107cd162644788228a1f3bbc6b4819d806a59320acc1590b863cba0accf2f08ae356449a888111f6221443d850f1c6a04742c48035046a01f473785951ee205647b084f11eba1a5c0ce8ebb0d6a513c17d831b06423b8c78383691c92093c7b5857d05623a5235ace6f1ab2143c71a811d02d23b8c286c327034b0da41db419d88ae24d443d88a710860c3c790944f02c21c320accf710ff6210c79784570b1204a468e856f0af2151c282846109b650042868ebb04660c3c02cc8cd28fa513c36482e5033a069402c855902b116567378f2f08ae356449a88850ff621ec2878e35023a00d403e85d709e63d7427e8f610b2a05a477183412696005c35a83b706d23aea35ac8a70af215ec11986a3159a20647ac8603093d16562c4944f02660bec0d5942d1b4d143e28785fb0b2a13d47ae45f78c0618244038e708b2b11747978d59006e24d444288250e51143e2c48d59006e0a0c2e28595048a206c4118843114e220c73995f102c21ad475d870d1eba17dc2878dcd09e63dc22fbc9b90bed143ea3f850e8e1b1a8c17284e72b821bacafa46b59ab22cdc7ae845d0bef24d47974589821604242c48f5d0d6a3aea2cacd5905f60c7418b830b1dc63aec59b8f5d08ba3c1c22393290b2a208c44189351cd916566ac8593806e1ca2005c2830b8a0c5c739800b05c116262bc8103021613bc7ae45198ec21912286c5790d2e1a647ae94011d7501f62f0807d1ab10d8e1b482f500422daa03ec36305f6178403e8f710a32017c08e85fb1b4e1434023830d063e3aec08d814b039a3c1a28cc5e10bc601f47b8885306c60bec2ed8323061e143475d8519002a226228ccb6b1cdd01f62f08d19007234742ef85890b22164c2ca856f0a021ccc27e84f308d22b247ae887b0216229c27384e90a2e14643868efd00fa05940b085131176203c02887bf01123a5203ec5e109e63d7427e8ac90b221404399810b1a3200e42c4846910f6229c274851909ce22143ef87fb1a3a177c2b781330a9a01f42fb8b3c80fb01f403d821300a60144402851290a7178477188531ee2341c2f08ee310a63dc41428d1900720d8c17d8589062e05a428685d709fa13cc2348ac91eba221408587fb0fbe04cc0d5942d1ca5214e1b18319063638321b1c3631a311cae141824486c73a6402185891bf617842f183631ee211a443d8843070a) (ReplayFast.packedGroup 6 0x1daaa7bc5e11d09539637083990dfd3e3e3d88f8f0b0d1b5e36b85d8a97b55bc0b7549f8246083299ad335219e431425190c6a56f1cfc39d92b6a93b1c9c470505fa0da417c2558fcca91f128c235547f8216139aa3ec323271151ce01b859300ae4f229bdc7ad02e24dec37d546788261db2a24d629103d03be3f780eea8734c5487f84a5260d364e09193e4925f0ff449741bb847a364c7f2830b205906e60dc81e103750d763c8878906b950de18690bea3c70c8c6fd45858f4e16128d9c7af043653da887d1e3221e0c3c8d951e9a3be426c25291e8a85f064c1f44fab9f5647a48ef84a123d94e460329390a85701547d248278bc6242c41385fea81f364c7fd5409843650062208a550dfd4fe635f95aaa7cb0f3c17b53df843a1b840a987ad0b0e234c3ff884f123236cc0b7830f0df54f5e3d186bf0df54f3e370815327b14f063d6821d0b0d4ee61d28ba0a763128c2334cad808e32b29d6c70711c14e6e9cc846aa72720ac44793cea7230dbc137538f812a06fc062538780ae2f629c0c0351fe14dfe06a8908a6ef0f4c14e536b843644fa9b4c399075a2e8a9a2cc1b0c62303299fc223227d4ca65d18bb507322b5a990c1d301854c662b580c290f3525c9ef8878a27f1ed4a658878995b0734656814aa1df143c60850d580aa2f627d8c12109dd2cd659a85869f5f1b8437f4fab9f56476c25391d89f57128c25691e49f4b00e47d24fa9a7f24e327d2c0790faf1f5c2334f9da8b2161a7c8c67d0dfe246447f4f8f91aa240433e4f878d7e0e7c9504f7b974e2edc1f88ba49ed7435425190d29ecb3d948ec84ab21213d9625884a321253d7625290d89eb3025c0604f4998b230cc1f88c3e9b7736ec09c4f21a6164c6425291029e3b0f9cabc818f0189375601c80551216375403c4f1b844a075278bd21d00861a649ea4f1382aa540a786c2a112153c1e42182e69de71a6408482e69b6b36d49d14eef82121652775cbb716860ff45d34ee7803e0a6a771c09f05353b2e52f8a8107ee2a3a5b5c5a30b3e0da45b5802105f13b0e22b9392884b11742124d77807a35da760c5c31e413aee22d96449d330c6ca174e958636588a741c5c9270d1cb6042872c8d83171c3604e7f80863c6a03ac27900e939ee1909390987b171c61e4df1894637c273cc5c92a350b8618b82e09ceb085cadf458587ea1612739c30f267d34760918d1c9a1f085c6874cd38442334a429c54d10a51cae2e2872a9ce300f41214e6f807e3c6a733c5c32911374e21a8dd29ccb0d0cb084d2d807634b258fc03f163d320e2e48c829cc710c473d4e5f81b254ba72dc18129f1093e11a824e9ca710c49f24e198ba23862728c33f2c21211613e884486a701141a94e4b87ee572271ac21529c924de22b8936926b115c49a49278462249a48dc22d123521e63da88788f0704a43c14e278af24d12006c00d1cfd386602293a29c1b170c2334dfb8ba239926e6c0850c160a326d9c6e106c913262c195870991369e0c485409b330c5c18d8ffa9b1f1e5c3c886b70cc536260ff81f703ad356611280db0419351e2f182609a833504186830b22f5350689f832324f9347610282031a331abc17b4d13843605ba687c54d0b0533ce46488aa99c3338425684a325a1338696184a7257d19ae33585ba99a7033caca94949923034432a84c8967b0284298849c959b025c14e49b98f121e443b349718a925252476c22708a5214e0bc87328f93085c0da4733842e06da300c7ad2b5511f622c8887103211f464045f79f0a3bf475345958d320b92287c7ad043a552cade450786460c3c71041378a962cca081c10b02123b0a02fc10309dd016668380590a0e3d3c2e981371c5e17142798f3d00be042c02085951b46324478287610a1e17dc17d830b1d6e1aac36c45f780824e04122459580b2141c5c48f4e8a0f016409b8e2f0b8a08b42798f3d00be00340ac845900fa341c08580410486206c2838e910bee368c4608f37012216522fbc05900fa056422c800d00be04dc71785c51a0e141c748804109e63cf4121881b021608b404285958f7e015c6a94507808213cc79e824310461fe440d822d1dfa3cdc30488190d221a8c75b804109e63cf408585951e0a0c7409c81ad0a0d165619883cd05e60da47708317174104de08e85d700be016427981591e7a042c6a9803515923b840b4964d0fb61fdc099813705f650b46d1850f8356141e27e8f4280bf016402f85d71aa60a144dc8ee080bf01647178e4b00b3170c02c85950a0e143c30082810bee38a46c2805f007606a40858313290d1a7ea1381388bef0a142e1811d0086042c2fb46018a1e141c2ca80590b86180408e804302161f242fbc469110a1fec6a685f71a55180628785070b2a016468385c30086042c23488850ff620944b88e291b0a17de189963c8a1f341c287869f0a0e165402c85c300fa010c0858469110a21f43fd88250f8a25c430085f70e651f2601c81590b865974b26450f8d3e141c1c2859500b205642e1807d023a010c0858469110a21f43fd87df0f8a59343008d2b09fa143c0d5873382660e9409c469f8a46141c140859500b2170c6c2805f0076042c23488850ff617dc09983a1027117de27e869e8a0f141c2fb833d0776141c22385f68d3f36140d58e468bef141c28085fb0086170c2348885104a)) (q (ReplayFast.packedGroup 6 0x151c367959da1aa5a34b489089ad1e3112367cac50d9e2e9cace8bb496970ee41c282fb06d60d541f5876516965b0c84496c12d4a47cc8ee9113125246dab52d6c12d4a486c2578dfaa11309f414191a5220a42248cd892923295b0e8cf96a50506488a5a5cad1227d2b165628b492a0a2d2ab60d09904ea429ab5fc229082e5102b5ec06127d15aee7dd82771f995ae684c827d2111467e8f5827d233d44fe5d3913f176146ae2f691ab057208a41645197a32e0ee2b5bc5cd23e5479e5708be507562f428ced1e704fa4672b57d1a304fa47c28d0c357232f0da41aa4fe7a32e401c7fb8fe704f63fb2803d1a1050209cc80351a1ad5e40ea8cbd197050a09e413f91a0a32f5ad48cb827d23895ad6141827524155ace2e485c323e15ac62e285cb0ba24c1a592c41716495abe13b8ffead5b00e49ea4dd584fa3752b55c6970d324092b52c2752d495a36b468c46a02f47748cd827d1fe13ff680b82771ff95aa634b86c8a1ab43548258fef04ee400286ad0d523a609f48cc50d584ea0a0c90946cf8d9e466486a91ca8d9f09149e4882300aa220c234921086bb1e443c4876906ba1b3c33156a797d6512c5eb51ab85720b241358417075e51028c9d1ab04fa0a0c8c951aba35609d48ff56a580aa4f2601b93c90489527e11d949ead47010c9ea56a180823f72a99c60b010a54cc05a569f8b92500a9d7c7910f121da41ae93aeacf31b4c2ec4ad195a259e2b33c7910f12599a571c7910f122b8ab4ec7b11c3d1cce10b8732ab0f561caee569b88220f9aa82c7b1043a5412b3ccacb2cf15a261f78c32ab3b5674b4483ab09c15a6636f9400ad1b5a345b147678a8e1b543b347c982f215343e456978f661112b4ac5d12bc55a4e88794cba94e19fa41ed4cb27b50aae1b3883d05555a463d89504ad1f56745b0568d87de30e2acec3ef186d510ea2d959d28855a2e3d98680ad130fbc57854b78a8613ba568cacb0436085456853c3913623429d7c6cf0ce132eeac693af2a212dee65d83f107fa2dea65dcb9d07de32ea7cec7ad1f3a1802556ca65155936ce6d981e707912c4e2b28766927308849e141259626049449c84b3095e4bf29e1c0ad0aae52da131c06104c52a7e0a381dc94cf1e8c9e14a6594ca299c1fb8a9ea68718c43a24ccfa6865442428c7af199d20f641e885094cb0fc41fe8a64a4ab452c92a830b2379527ea4f802e81df03bc2c14b358f5a1b7c59a565f85d2597c1f24e819d0201eab43c0850c164fa25c6c69917195a160ed84ff03a91cce0bb8732999f1e8c6674775807a1dd2b41c4a1095e43c29f2c79d0f361e5c1c1820d293e4f92ab0c5592ac12176480885ca93f1e743cd811f293d5a0695c90cd09624aa2b2dc54d197d0d860a983608a8b596c2a2567f894a45cab3ed34f108959ee35582f4999b1eb43d78ccca8031ebca0053cb806e4f2aa04c7af281159de1d2960e9597088c10b821d15954c9673c8592945f009417b40db81b605740334a178b3e59da4b7c96f264a30641d5896892df285c51783a512dd59e65938211170120060aa8800acef168433a56758ab6154c66f4f8787f63e1ab39c61d093550c63559430ace30254049820cacd7005400b80e6879f048c1e782f08c3f187c14d5669813e0832b33c767068e1db2b2fc1ff06fd37d600a8df4a9f31b54a7c565d8f46593e2aa8582ac9b0eac2ab8878a6874d0c3a2564b829a0e0a651c5550a96328ab03c6bf0f5a581aa5ac54d02f24e1273ac559296a39d2b24c55726e513ae2b384eaac8b033c5fe45ab8b5616c433a439d873a30625bbcb7708092d565aa8b5107de30225aac3f907da2d52b20c37f06fa0574136563f916a56f2771c3e31dc60f92acec18f0535309661293849c0b0eacace86bf1c09583e3d1960eac7b04a40d9560f842e583ab1cc2330849522ea458582ac6b1f744245631808e052ab16c6150c8958a611b823b06f9588ea2c86fcac431e443c4866f0ed1583e1ff85590d7e581e8798582ac070cb43b455fb9c960fdc0bb95708cdf1854323466b8cde19aa7aed2d51eba4b1aafbc3ff16ad13ae2758da69003086c40055f586821da2400c12f07f22002af8c96112ca16eaaf7c9ff140616ea4f9c9f113e616eaaf5c1c101893ebe1c98fae8eeb172c1214701843a553446988b50ffe1b7c0aa85132b4205bc237803500f11bf638087750df957a636f86feab6701ccad955d78f4e575aaf0c0e70419575e2aa857ea1e7234c4688919121e1bec3bd90f28e671ccc2c055c981360a6a44fce5b113e397aab0d5610e894dae1d5936aaad31afcab455bf82a656ce3d39502aae755cc1d5839f15d955ce57983a5181555be1fe8b60aad31e8c2aa821d28521dec6ee556382ee4f3aaa9c56929c135566aa86faaa9f1fc442f554d8f5a161aaa5c0252a5f0084073548da91a1602a8dc12f074a1eb4a8d95cea8bb13c42a2474784221e8c2ac95610e8d4c4e039931297c7155c5f1540fa8ba160a9fbc7ad17e11cce9fb87329a03340403c41bb8376503a375c42f0dd6560cae0552d8ab20ff443c4f8f843a3e3aa95c1290a093e463d58f90aa4f054ca81552585d2375aa8dc1e726e5544e1748dd72a1707fc1c1550982a636caa64c7ad2991541e36f8512a9930874a6455018f62161a887c7b10afd35066a0910ea9935324ad854f98836) (q (ReplayFast.packedGroup 6 0x5b563188f4cada7012405e4d1f8c3216ea247c03f1a3e123a6f9d5391be55b462bb85730122184c24a56cfad86504ab66c0992d97011c06056c981320302b63c471110e3b0a676c5770aea15c4676448f8aee15cc24756c59b6213d46bf56c385420b2aa4dc46929361a5c2b9857509c533ce2b985750d2e5acc67984e2ad6715cc2b887390ab912362bb85730c121232238c5770aea11c2247c087091d5abe2b9857502161392b53c8872c1505ee02b8472811b4d8c046828f02f61efab52c6a305c95a7e3048492ac8700cc03c55598bc6015443d9643269e5642289d5012ab2144a31ac73b0b8e18d2a84c0d92a112b8e1188ae2972b08640398b949913028c644569d88361dba991d32304e15a6eb4d8323061a44f2a08d411048d563e1ea958ead37443418791b0ad1f1abc179557182ee55c4a8846b1a31645cc25091808d5b1ac4356879ead1712bc70646a7895a37ea352c6a70d4a1e7aa51c0d929451f261fe87c8ab8721d446b95c2ad13186c56654cf843e533c07a550782aa541ab3cc41511d9599e3d895c2ac431dfc341560387564f6aaffc3471d9957e62e688cd0d322c32462c4b1118957d611b82bcab3b43ec15e5519843e241a41cd51907051a0632b868110720abaa84c65f2bba54241574d398aee10c432f8d39055d554ea6780f2aa93195c47055478caa53aa75cc59f1d71550e3108496aa7b15ac3b755338daa1dba41ec2230f6a20f2a68c7af044620f20f0c83b27f6216443683cb03c25342a84c8a3107d016602c80d6a9d71ecca75843e8277174408595f8826b04ec001813490d739dc11f467d88f619543d286310a9e1c1c33e890510d6228c29581e9098d53ce085810924e101d601a80749cf7171c73d4c3d807630f2a69c5d12d6552a6313969e90a31eb4428549f8e2e5a6aa18c335286133363d58ccc9d530ccc754548d87325422a3dc65f29e51cae01b872a89d71c6427554718e2a554a9e6c413279935be2b98d6e821f11740874acf8aee2b3a59cc577167111f62f0847c909708cc4254ddd8f463772a2bc4312a8d4fb621c953c82a3054c0a853afad3a540291ac603053947de3b2875f06ad479e8f3923523ee331291ac3a9075a2c8a912c7ad0b05488e3198463a732118a750cea1274547fe2d1866ea3ef0e9c59851ab987e5a245ac51a38aba2326464887ea27f44fc0d4911e9edb17440228f6c8f3b1e74847519fa422472c13b92c4a33713fc1aa511fa21a447c13b9170a27f4294848827721c541b62e6804328f61b2a06dc68901b5402637085f91f214016a2a9005035e0a0cb5c5005a1aa515cb6081a9222609d48904ff78bf25a027eec7b12a912d26802919f050609d491145ed8bda09aa571c61327da249a41ac7b129521a023f2c2e928b51e6e304860b24651d9e2e280572791036e06d80ff0e4a1e5c57196bf0f361d9c7fb91ab16920df43f289ad106a3eec7ee84b120b209ec8014fdd987e0e3c6104fbb9f9a09ec7dd4835850a09e48ff90a72436182c019949e8fcb2b8cb5f82c905422d248d580db0ece599c2a3879b01fe1c940748fdd0fca3f0480790310c1600fca4f47e5a01200cc8368dcd106a1f9410584b12d0209f4904506da3ee09f491a5009a14209f4866476795c65afc06d91ab0ece3f9c4d647679fce1e443c487671fb926b65d38ad707562ed23cdc0db135a08d4a358ae32d7e0b249d7841b07d60a848d580e9227e1e6c8cd906d04f640228cdc28504f2489289fd03d241a4aac6ea92b89fef1e443c483352c052d2615a82c8935b2b8cb5f80db0c9e46ac1648b49174e26b44d48bb3275e0fac20d94d316852d267fb91c716923fe27fbcff7169209cc8044ff7a07a09d49064b4984fe09e48d14ae381b62b8c3c88789067257d2571d13f070a036c571854716920ad415080ff0e4a0bec07494712356466ca998ff71f723fa47f885bf007e5232a99d6bb28263ff28cdd1932a665ae401980851b9a20d43f280b50962477413e919aaa6709d41419413214d527e2588e82a91b12c4a995471857e3f7289fc0db15c60e1489f80db169359e41648417169144fe06d913f23562fc289fc2bf0a8e3f725f8cbf1244a47c413a906c97e32fc47fc827720112fc614196ae97c717e4b494b4b843a5232573c5d50c8d241e48394d08f37193c5738ad10f352b9e5f88bd707562b9a50bca170cdd2d2636a9620920f241cb454ac5812257fa3ced1cb094a473a367d471191d036e269866f142e0afc2ea86d30c4e46ac06d8fe70d9d1e6e3cd969116911b3e56287910f12193c3ce86ce958b193c1ab879d87d6106c5628ad10f365a9c5f18bea8f375a44a698bd481b719bc36987910f12036c19d86cf89fe1daa06dc4d30d9e19bc2ea80ff009a0e1450b91ab02020afc06e86d30b4e16942de862701d21e743c8879b0f12193c3cb83b92a26036c5a5876b06aa151ca4f836b041a0614568959d1fbb2e9c2708bb096970ee40269073070a0bec1f5876508360c945688383268e01fc89f900516965aec12388230fca220c058846903563f72802d0051fea09dc8334b4b9ff63fc47dc8fd312523faa367c4d3020219bc2ea80ff009a285c8d582bf0b4e169407483b901b61b3c20d92f92a863c6a367c7970772544c33785d520e61b4c2de862705f61e443c4864f15a22d2c1c183250ed6) (ReplayFast.packedGroup 6 0x44c3f080788c5b1a5c22e84db0b7e2244446888f104a23ec45684e9002253cc40a913d0c5a164c99791b126b2495a699cd332c1536a61508dcc8147028c312829a9b3f027426684989b0f14bcaa14d718b8e1a5cb2a96a89ad3221c6404d65861a0c7c191913a9a9f353c185831d24d5353e8b483052291346e0a98f67291922fe31d9355286506de0bb83f7036d14a610b854d283222fc29443918722550264fc28328e5322e04c93c48b2b0bec6fd425f908608bc34c810910321efc12f8594983b327c4664c078d5e0be258fc5d1163d04662c68d6481ef0ac4645811881e303c40f180f690e71eac438887312322404b1086fe97f310bc0a9880e97ef1ea40bc85531b0d2dd62a4847b0a57160c45f852a968b09e413e86fe93a71c5ca0e49c58f4a4d0a4bac26b04d216a47734973a996525248bc3f5122d21ae0c494710ad20764b6681da8c870a5c04d96688bfb53ec07a42e38d320efc17144298f62387cb33439f86520eea1a4c97512e600ba175c2eb073a2cc2175c39f07562c22172c1152d490b7687f86f722050b6e37b90ec85ab186424e4289847a5a6c93c830b22e909762e485c30b9a4c7a12dc5c32d6d096601e82472c2a02c212bd5a918f509062d985a50c8508fe11c95f483c30bac1bd41b1aa8a07520b3c5fd04c1034e5a28e2b086e2dd40d880d328c600f411f8de902ce3acc778832317ee301a0b3c04f086e0c2c0b381e1180d08fe5a28e2b01a600f4a3181b116ea013c21a84372b0a3acc0b381e1180e0c3417f8f511cca3b720f0c22f05b60b5412a825b139a21aa0b3c43708722fcc16a8bf481a706c45ba8b45086a10cc6cf816701a658347598e8d077e587c78041b185f62dd45a28e2b1a36013c2148437087210cc11f8eb304b22fd460f81e11b3e034cb0681291d1a0efc1e282a31e020cec1a481cd1dba3d445a982730b9e1a6410a82410362206c40188430fa2043417241e185f62d14715803d03c23cac12341e1a8c610cc21b8259183e10e45fa823f1d660bec5ba8b451c5610d440d881f26da23c412b81091bd2097474690fb2c4a0a647998f4b0c0635a42e584fb29b25a7c31b8ed307e21c1c0f0425d886e096411f8eb316ea2d14715804f077e3c0419d8edd04e62e8a12bc81b168a38ac01e9463086e09644e9843917ea013c11787bf04ae2e8a12cc23f1d660bec5ba8b451c56013c21c82db06b63b7412e8f0106760cf46f480d31ea20104a31891b103609644e2825513550966027822f08721efc12d8259173d09765ba82dd05b62d147158435087210cc1df8e8d21f65894b0682991e663d2c6cf860308b635a42e59493007a536440d882507e209745fc423f85f62dd45a28e2b009e08bc21a8437087210ccb1981671e7200f422e8c1d1bd20ca41978d71066e3b7478086910b623d4413982990b9e08fc746881b104223ec6a78da905122fe26d4c3f107261b0a6a7c2fb086e10cc60f83f10d86589c5774c1d886e0bec5fb8ba3168a36a47154bf7968a38ac6d48437086a58cc79c845d168a38ac0278167007a518c085822f087208fc40d87bf04b62e7a5bacb75009e10d421c8bf704aa2e925bac435086e30725a2ce471d66013c5a28edd06b610dc74e8ba2968b10e421982c701fe391c7598e511bd258441a08f5106723c046a787950f1a07ec1018d9f03aa06a45a283bf1d1a58947a587690e7635a462c4b45809e10d421b8b4504aa2dd2723ce472c123b726a7cd4f009e10e47a2827d173d3a7602782791a9d391e0278435086e58cc0b38ef52bbe3ce4a318f511bd21174085803b0636353c117805502d253126dcc03b035202da6b4c43521f6583479984ab1b3d348e21a843706520bc2409c21b043e2972363c7ad2b85023e305863a80c33d0caf18e47023a010c06b807d0b86115c234808f10f6018402c8fa32dc21b1c7bc8efd1c6e3a742be8fa080c33d0c2bc857b00c201fc24c8f790d8f129425196e4811f023c6b440619e86578c723811d00863e2422b822f0f7e01847b0408f9e86035c2e195e31c8e047402193a310f63e2422b96eb011e3de477e88c11d3a36e425fc231010a1efa047d6eb1e86035c2e195e31c8e047402193a310f64d3c7c4807d08ae348c2b784bf00b208bc13e95d504c21efc7d2816102ca033c043808f102512fe44287fb1e86578c723811d0f063e8c25f88cd2dd112fe7d195e31c8e0474b758783097e0c3cb7444bf9f465b8444088fb10f6210c44395e31c8e04747c480d700fa3d0c2e187831a4615bca2786c70d92084437a8505166e3d847638475097e13046f182e52ac60b9ab1bc22f2d79578e7a195e30cee35a42e880d72dc601f4b1b8592abc7578c2bd8a3eaddb55ac23356eb80ae3d82af1cdb92bc65bac7bc84a51e855bae71b8fa109623d0aaf1cf430ba25b8caf156e99d8e2cdc28256e79cde51e4b544e1d8b9e3874b5456e59b722e247d04f89821604247c456e381ae0a0c6b456e18d321a5c7c4cec7166e3e22a91c69709d136ce2e282830b26548c3e14917871a0b5437087091b66245c9eb4db3909a215c6d956df8ab2085ca1456dd819e204a0c6c19103195b6e04e849a901b20343a156d983261c841f24a5594aa1be2a78c38508a5347e22f85d31a3d06360c6802e8e3b064ca7847198e321c742dd56d78b9a2c7aa4dc5cd2935)))) (q (q (ReplayFast.packedGroup 6 0x3644ad8957075a1bf47a585f912b11d060948029003a058405f94548bcf179cabf89a512ca1ae438185e507d61e443c285b70b4a16cc2d6898b07fa066c4ed95ef0f4e1ae410e858311a624643a386fb0e820eb421889ae8e8f1b7c4f54741843a160c469891908be1bec1c2816308a64e140fc84cf2a811cbe36f899a8bcf1e4438187a70ae2117c0b98201099e179c2ac895d134626344cd8999043a10c40aa86df0849179e3c8845f0402133c0fa81730f0a1c0c35c85e50bce276ca4b83fd11a625744d1899b12320eac30045e787d61e9c22983af29f616dc2d285b30b5a262caf895411849109632f8cb08003117c23085e50e061c2438387050a7a28ac523899d12f210243a3812b25864b4496c800109d106ce08a86b909fa10947a281290f4e16dc2d280290b6616b400e95f113de08743838583285223441f5890f03ba1d04a4280c113c627ec26a822513ce076423d81730a55045635c82fb09fa04547a281470bce10948b18347036510967a284248bcf179c7a286b905f616dc2d280290b6616b422f84612be2280c4f781b30a960d048c2917d2286454c35195f50756570c89845e79e8a1ae417d9431036510962a58555146d06ce3d385b70b4a16cc2d6845f2be227bc10e87070a96160c8b7917d222223446fd890f09461d0208ac6b905f6118428081b307d60cc419e8425134a46148a181150bca1c1c4578de28bcb5b7ca14821d12b910963d3845f08c255fc29e81ff0f1e1c0c1bf96df133626444ae89a302aa1b7c1cc821d1aa906ce3d3845f08c206cc8af915d1bc245848b185591f122574abf853d043a05cc10087030f22133c4cd8acf133106ce3d386b905f6117ca7889a522de45f40d983bd084a25744ce821d0e0e160c468890f0e82128c4cb4425a2ee117c8be916f08c246143d386b90ae2085c2c188cf11a2243c21287410e0e27ba212cdfd05f61cbc30485c9094637ec8888335228608cc21285e50bce23820d9c9a522de1e9c35c80290b665a944b68993145608740bc83fd1a1e292c468829f27ea243c89881b30f8259a2b52c45f134a45f48b787a70d7200a42d983f707e225744d18a4b043a489414f88d12262243c1df96692286128ca188dfb222153c63d3845f08c21c74abf853d03ea1e14a7883f707e225744d1899b13b6055410e86df08a60e146aa54f18f4e28b44b6899314521b7c0aa821d07fa3554a7889daad371a8cafa40df81be133ab34c7410e121c1c51556538f621954b294a1181a2033c5085653aca62392b2ac4a525ad594e46b8d0eac4f142485c5621815a334a9e9c47b27a5587e38387a90e85585694290c1094a49e2505c42b0862292c505560d840a1e7ab04c68d05a157d608a934d877e0b9c9a69432abc7061c1f04a139496284aaf0c5d11cdd577e06895df14323d8450549b7936e26f2aefc0cf01b225542698a1888df0454232887b26da229c3df849108de57b2ae1ca4b053556a630484a30c6d4ec62e493b097b317441214a338b9a2f62508ca111ec228caacac5c92ad718dc9cc84668faf1f5c03d49b7936e18c44e042638bd6098aab1c347280e0772aa6c78f0ed155064f380d9138d53ee2178431141953662a4889e9a4f159469354d3844203caa65c221149356542c142418d1a09024d2cf89149226924dfc3a1074a26fa525ca4b057e276aa62c5a50b66191a6b2c5671e89353e6b28d4ea90b18c44f154738c9a23542c1546386e209baa27c2211069507622f846102f205dc4f7871d13ad5066b5c82832d814d560fa8452a687213cad8532f8b6e16942d985ad2bdd49b65f88b490e7e43528f4c22708325102525d1e913b529265248a4aa4af03445fc4a498a9a29223f8c7f101e92e563d585f91729349e22f84611a4d48ae32a9690a3d33d847d1c2c109b13e86ac685850cb93e267c485530ab229127c4c99f0a9626727c3c0ad036d3de60e685049ecf051c2824f6587ee1d127b0c67308be03942674f5183fe07dc0ec4f4b88be199c2674f45831255fa19bcdd70e2e0cdc3b5477181ca1dc209ec183027a07627a1c227082a076279cc63110693cce10e8a6710aa5232746c9ad1d193ad675a8be09e572e9c5db8bb51f0e2e82780cf6523d13bd62e986469de34784956831722e93b9e00c80170386065276ecedd063e353a76ecedd222e0c248834edd860e0c848dd4ec78eb21d343cf4ccf87ee333a75acb472a5a2f9a759c2170a9a503a29ac5350a090a26b4d82888c2b185430b879e9d63054c1cc95ac9d3b59c4af04d118ba23442746cbb1174e2d0ca968bb685bf168416f4e65ad62534c8ef85bf23b92da63dc8b689ca324dc01f956a9c8f14b42b64e2ba2260c1c8db4e1f80864e8a6f4c69905cd34ce2e185e31b6930c61df8c31051d33be2e89652916f010c257869f8d3e4e8a294c1790a512296110954c911f1b7c0aa865501a2131c45b85108fc3521409a462d99de3832144c28923c114262589021096212cc939850909e249c2284c4b10a1249e425984fd24e51426258926d0d2e12c493a850900ae178422e80330b7e12ac258926f0a2a32249158231010a182c46e881511121f3426f960a8a1312c493a80570bc21a5c22e80330b7e3ac475a84ab24de34cc284862d190212f431c922b04620214305857d196620543ea9509054657743e6827d114a) (q (ReplayFast.packedGroup 6 0xe8c4b4424187420eb460c414f805216cc21d8a4b053600042d2801d269616dc36c802d044e053c12084530f0a55e417b9327139d09060a785a5000200a42d9843b14960a6c0cb85b70db20d2412085b70b4a16cc2d689cf12ca57bc1d286bf255a48dc95d819b21a1053e1c28447029d0d2623081d31ef1053e6b28001029e16dc2d286d90b6616b422f8461139e2594af789ef0f461afc96f92d70a2e43cc4f989e303d70874b2e419b807e23120a7c9cf029e276c01485b314960a6c1f585b7005a00741ff83f51316275c11381872af25a141f087850f260bd4476836b2b3603e4060414f87f6273a083c44721a900060008004815f1eecb3c4023881e55f2002c5b70b4a16cc2d689f28003117c2308001141200140cb8023015e1c742b685050252041c0cd8a46815f278c0118a09000a15643d382170b06234448793f5119e215c0cb8001029e276c1fe952d2c9a28b438481b71c9651842f2939d015e3a520a7c5590f4e085c2c188d127ea053c094816313ad053e21d8a4b0ab21e9c10b858311a2243c467889d03d60faca0e89d7138e053c73a8f65138a254425589fb09aa57744f341eb8ab21e9c10b858311a2243c9fa88d3109e07ac516834928d60d5a1a4c43b1496283c1d78a1f136a07be12a95b083d70fdc0db8f650c4e4cc20f3c409075e06ce1748350833715640be8cf1148105f61d689ba82c70fdca2f41078b6e16942d985ad2bde1e9c2ac8179042e160c46893f50f92292c38389db020e053e4e38431019e4e140aa89ea820f041c4a882c513f5041e3d3858311ae15c44e384310cae1d1c472402394120014000802d004600a400e83490ab21e9c10b858311a24fd40cb845f08c2041c4a48f87015a25b438e89790ada05e4b1e8504820f041c2698976820f15643d382170b06234448793f5119e22f444e845f08c24f4c4bc871d12da0fdc0db8f65138a12ac4be95dd0586259a002c965265e0014008c7ff11a64f02002ca0900020bec230816302fa066c0a385050a8e159c3a3821d0f4e160c4698919116a117c37f8107000a00441178233128e25144a1815519e2541cad681390fea1fdc4438881190224d423d926f24320da495241078f4e08742c188d312321bec35e86bb0dfe233c45e88b508aa06cc3be85dd029e56b40b7803503ce56f451a8a41293214940838481294204e20f3c0350bba042c9c487f5110e229c40c84e70cb23204a83414f88aa079c0aa814f146a2904a4c94dd09ce1204aed41b38f4e08742c188d312321bfc37d88cf117a22d446b857103d614f40d9817103de055423e453d843a1e9c2c188cf0ae205bc67881ef08fb4eb452041ebab7a2904383949903d623920d9c0350d76234c45a88d708aa117c08593890fea1fdc44388a71102548c27389350e0e541c472805719023cc424387be833708743d3845508c224f4397899b02aa56b40b78129006a14142a3858311a6233c45a8919113a541cade81b30df61bfc2f0805702161af49c487f5110e229c40c87bf1242548c24580d50cb2131a0bec21d14121e9c000838507560eb452589db130e11840a385050a8e160c46a8901135e59e43dd89bd136e579a0b1c163075a0e644d94163843a1e9c230817d0a0a151c2c188d31232058c758817102aa28920bec129028e05bc0a9899082c708743d3857105f61154230884f02c606cc0be81530dc25234a7295b102de1bec11981090b8209f42f18055025200d49c485050fea151c9a788431032160c6a3819b119e196caf2417d8f4e058c0d988b5043a0bec22a8461132225040a385050a8e160c51088d1113605f4085803502721fd43fb87f9114e220448884e72a0e1804af485e11cce1af46b8847d096906ce34d86bb0df505f66788a2482c7213c45a821d05f656f40b1816f02a628920b1c21d0f4e15c42308129006a14142a38583119e236c0b1810702721fd4421817d14820604512819b8dc252346f486fa82fb115422f84610e3a159c4c9893d132205f47c095b082c722f42a3803508be1184a4c8a410e3a159c4c9872f1322579437f948d17f256c415485dd0212014413e826102721fe441541158b8205fa000c001149a260c35c8163123a04541d689c082c7235c9e041158c02290a000c6b9036613f40008a4b022a262c22f846107fa54b42ac85e507561c0c383853d12f1045622f846113460ff42ac85e50e061c1c29e8a46800304540d984fd0f4e1ae422f84610bce14f44d2800113b62b2ca4b88d311a2236c48c890f10ee058c4d18a4707fa587a0b1c16312ba1cbc1d586fa82c70ff4497961f075625e2000c46108be14f43d386b90ae200041f586fd0f0e1eec0b1898112f225744b3897d0e0e343c1fb84310cae233c47086df0dc222bc4b541638f760fac230845f0a7a1e9c2b885b70b4a16cc2d6821d0b06233c3a083f7033657bc10e858311a624643c381630c021bec3708a25115f0ebcb2f8a2882c71e1c1c2839902c622bc507965f141922be3c38431270a032406c9337144e597c5114741934626344ce89a10e5e10c438395488dfb262c35c800112ca0fac3d383f7033622bc3a086fd129a26bc067843127091bf63a0821d0b06234c3ff86fd142a254c1d6807302e122be01485b30452114c14d89d706560f8a37ec431043a160c46989190d721d049c280c9019e) (ReplayFast.packedGroup 6 0x27c43d483f1288e21b49fd8951058e255c4acd4a312b1255e9fd82c312ae256e769895989aa27924abc2c313d227c42b885b90b4e16d42d782a52bca1b7caf749558db6592a221c443288e086c4bd495185860a84164438f940a08ec11c83e1030e0e3c4c445b7807e58621c7c107071e0ff44ec438f858625441c7853d84aa26a21c7c237046a466411d9201047247e41f0818707c61c0c29e83bd020e27644d489ed13120e3c2a9821517ee16dc6fb803d061a173ca089616820f08ec11c810712aa28143d2895907c61c0c4ab4959820e28143d2895513aa1c244abc2c31352095432b8431046e27fc4b085f90dc256c473e958292ab25544a8c95113a1255616181070cae10c44d48a0512c227544f487a50e1215d44ff86df11c624642fc83ad2bd1254e11a8237047247e48d382772479041e08382c513ed254611d823704720f8c1f0878f2a1525360fb84529293089ca9f410793e225244d48a05129e247411081070b72169c2da85af13d257bc4a5c1550f4e0eb436f937b2b5a1cf4a454949929e26a4491c073123b16e42d385b50b5e57c2437c5f924250fb61509396858727c44e1886f01ba08fc15f82c307d6248c4ec89d507e20fb450280db13950b0e4d489c310de037411f864f057e03fc16189f713b2088ca258907123a12cc4ef486f90de27644a1c9a904461ed42c388db10ee250c9ed49478bf21a0a083c235046e041c7f34945939627541f9898892870e9c1d4897e90df270c4378fa292831b54b4e493f81a2533a49ec547153d24be4c483ef13a91c0606887008a2f0ea42fc8516924708ec11c83e107c608043c8823e923b08d411b88c5a8325aec7dc48af840e0af2437c0e50ce608fa3ebd2e523a20c3493247c98aae512a0b5c21900e605aa3a3c0731fdd1d062fc91d28e5f485c8eb8275209d14f60c9853c8cdb19b415e47018f5e533a32dc5f90cb51bf61d7967887cb1e3c3c3840926aa0f920b7c6e102a61ffc427891902de523437d81292b751b6602185cd1d311a6e1f283e10c46357a32dc2230caa145a32cc2b10591180604c94ec8bcf163c70145e580862c622dbc7a910de10fa2d9d6ab205a1a8c83245ad8bd658da2d2c0391d0514f611d82390e420fa2292c2170aae02b407745178f663642273c5cd08d1137e110951c88fb1ec4ae8446d844a5a12064c0c9099d11863c8876a88bf00e43eb44558d7a1aec7d4442b917256f21c9c6e107261bea212d33b21950d263c7876a866f4c0c87184a925f5079e79090f525fe12ac873417d8aee10920b6cce125aa4b1c25092e2829f086cb4b405ba6ce1f0a014c46d09be4fa2000c001265d0076110940d1149000600089ea80231df426340018002053a002c7ad1a1d000627380011a4e11840aa801d0daa00144ce821100221ff446780290a0a04a40be816e8053349c2a39225148900460008d2709ce00144ce8029116656f46938a451a4e1c940be87ad04220554ae78f9d166a04aca9185c1114e2424b544005800a000400e86d502aa00a436f872508c21eb410e805b01d200440b6817102de04a42828547244a234c46788db116a24649fd88772b7a541c37d86ff09ba015c2e0802d0d92135c48887dd0e0217e45a293db2946284a0b6c38507565afc4ed405b803a139c0148001043a1eb436a81550aea117c02d81292782143cae788d3119e079c1c283ab0ffe22d445e81790a9a4dcca078a4b13b605b4a8383eb0f7251040fa81f909fe1dac19b87030f22248c2678349296a2b3c0758956869310b42188a0e80b7087436a81550aea11842828547244a016c0f3c8d3109e233c4a581e706921f4406880cf13323d844c6434982e606044c98dd72a4a0b4ca46899083cf10ac2188a4b1319016e10e86d508c214142a3922511a622d4ade84dd11b61eb40aa857502f2016ca5a8bf9085610b42188a4b13b6283c0f38a0c80b71b5423085050a8e254410e922511a622d4a83805b11aa19343d6872514220344056937306923e740168b34869305a4078402d8b82591c490401d82aa139c01480011a4e282c4c7801d1436255450e87ad2bbe52d200ec02909ce0074016814b131e1b7c0aa8211143a143c3d6893f14160004392845509a628641a4847d0a4a3e7459a812d0256159434b85c114361b249bf94b489cf00a4000851712d2139c00085170ad62874292c15508c21eb410e8f9d2b9e1ae4a9545178ad6118436a8f6689cf0e148f4896e888324e4056831326e500a6014814f8b6e16942d985ad2be100a60aa83a50dbe000401489db0f5e086c400814f2abe0e943ff891902de0c8437d414f84361ebc1d28461088234f443888750252246446b86fb0d7214142a3856b292e267a014c2fb000216dc016814f044e15ac20c851703b23d440ee818705ee10648f4843b149600a400e84e70a4a54d228bc001029e10642b58029003a14043b785170a4b531416280c08a2f000417d814f0ad6140421d8a4b0f7210643b587170b6e00b417b878f23d24cf4273d4691635053e0a786df074a055417d801d005a052c002847d88c21eb410e8d5502de1ae43ff850511a6151c912414f825e262a000ca090002053c4ed87a90b6e16942d985ad139e2594af787471c09053e00085b70b4a16cc2d6814f139e2594af7898b2cee27ca1a4c349137e26c21a4c2411302))) (q (ReplayFast.packedGroup 6 0x269665f854b198d268e5f3854b17bd26864d0898716b126864c38579018d267e0aa95d0826f04dc596499d933633a466f8553170d266e4cb8b8b0a962e124cccecf061e3ed24cbc54d0ab2338a4bbc9870af225dc653499398a2152c62c45078a0e38546e7830d1bb1141e2838ed70616395a4c4c5b10b46191a4c3c993130e26224c9c4a1094e12a47a78b891b4526462778f3c930f38dc4c3498993123cdc7bf84af171236b24c7c05500ae05624c6c0152cc1262e34b86991e7a2cdc75b4989895a129c79b49878af215ec9ff89871e9e12cc6d14987895a12bc6e245358aaa1382297c52f0a69260e140827f20bd253672d88bd119e575a1f2c3af07ca597c1bf87851299260621987bb0d5925fe34c85c70e76182c364890926c6210c618405bac160a1402d497d8ba236024bdc5cd095a1ce479f846a92f30be417a83251bfd25de6518ca50a9e32a24b7cb710aa632a24b6d08d21a20c34859496b864644e24b4c2130ab63e1a4b3c5572c41258604793571cc1257636f83a527ad256e0a981550b71006e00d89a892b31ec4a6a494f8f722c9249dcdd1093a18843b6491da3ae0c3c8d74875844e1ee420c81891c4e15a4a9841b3881e06ca295c179042e14aa3d4c22128351d9e2e5888510fe20944788e31011e0bec39282de8e33596423a4671821613a2335c7150ed1198e1938b6b269516ee2aa8f388b734e4c13145b58c4608522d7c147153e52441ab400180021c620c6c001031906c600081b08b4f0004aa2443f800253d21aec00106b910f6000866a883b00046c742c5800219c2156c0010cc50a9e00093f2846f00049a3402f800200ba10ac0010b75052e39c858a80db165c49d402b82121a646e04027895612c490c401b93fe01b44a7814b020e0b0c15082c7082a2624013801b017a111c0158967046e0e5c15690a080db00ac2dc85a70b6a16bc03683952be101b603682c512d501b64b3810707d60b0c15082c913b20a9c4c48215087a21b49fd89588057259c11b89d100da272c4ae895b12c20e844b5802b083a253a036c23713d2259c16182a1020e24744ff83ad12d601b4163894f088e10760398ffe80db0eb44b489d50dbe055417d8967020e0fac161823b046a08dc15382c5083a26244ec8725042205dc3d787a90ece10fc141806d10e221d436a9195234a22d47318699005a541a4b5c9ff12ce0b0c1508107046e27dc16485f9088e482a4b4c1070b72169c2da85af081e10442048989140a2764a9689f2883b041c15382c50845052e11a823712ba3f9a015c2a712c209044ff89cb020e00ac00d814b083a2624162812f13ee17e48aa496792ce08d411b8fe692cf27a44b08155020e0fac1c2844713b227fc10d87670dbe09f4a00495b85860a8411d82370b5e08e44ad4965a3263ff47f4495da6c2041a4adc37b2c8207fc3c783e892af080cb06486b842e21aa32dc3a90cb525562a793d292a70fac76e42e386120b8a247c4a5091d251613c955892871c5458947418e82401a3dac7af0f6924560228bd8902700f448a425b8ba2096a111c223102507860ad81e08fcb10443f2492f8236348a491c00105420b0ca3648e3885e4f3a437c217281d03be11080ee90d71e9cab04801843a546a3f8c21d1bb9054611981508f93011476147b5875620023d4c3ab28111bae2ba86ea8eef19547c74767875646ca3a3c2311d751d0613f96b48a7b0a0c3b344df8422299a26ac7af1f5d110e1d293de854f277c15389f1140a041c1f5855528960b144ec42a7820e10644ec894313e10a962e48632820f277c2da85a709aa19dc3238107054a0a9c11284df0885149628490b689bf03fc15344d5854e0a9411d8239020e516c16180270b6a27544fb84d513e2279424d89df28e253644f644438ad6076c99c8124854f1ea44a789a9054a041c113886b23d20a9c16180cf070a10c44f68573030227a44b08155043201ccaba43c38f62137a155d3c1073205bc46942a7847608e4083945b13a90a9615589f1054a15c44c48217047608e4083945b13aa05dc1618431046a251449783bf078627644b089ff0f5a110c1c283af13a21b840b78d1b054e238a221c107047608d44ab42a593e2262410b823b0472041ca2d89d502ee0aac11a8443054a27dc4d4874113fd0a9611d8239020e516c4ea8235235e0f1c161823723320a8c152852513a214f44ec82c5129e26a43a389608a7b15c41618431047608dc3da944710ea21b40f9895511c1149629e82c2888727c44c48217088614943bb82c513ee26a411b886f13fd1dde4c489d90f92277a292c9e90a4a27dc3d889a912c227fc139827504ee4df2292c2c513b226a413982772d3227fa221c9f11312085c22189e9135225844ff827304ea09dc3d6937c8887006c01380bd129e262411b90a3055b02b44ef42ab88860b0c15582c5131227c44d4894f019e248c3f8883f055a1ddc29289de8fe326a4162894f12460b0c0678989042e1fc2155c9a9088608ec11c810728b60b0c15082cb13ee08a432b9441055625144a942ab870a0b0c1d7896113fe0aac4e84443847608e4083945b05860a844ec89f1058e0b2449787b5088621b49fd895a855709540a986e10555255e36a834e92a339dc39546298c5220623d4c2c305420b1a1c7c4a720ad041e1c7810705860a844ec8a0513aa) (q (ReplayFast.packedGroup 6 0x47414289a915d21f7c37b8885126a3d520acc11502d2047208ac9c11af6035c3c186f7138235ec09b806109e226dc6b18697049d040e3c18115020627044db8f4f01ae16fc0ac8103022a01f408e87830af215ec2378da31eaa38f46f7859f0b42168c00a80170032127c79b80870c122644797845d02161a5c2d68e6d04da0a841588cb31d2111be09b806109e211bc7aa41598206045408e80d70f061e4c3c580490bee20144db8f4f1e0a1da47aa85bf0e76003409b80610af215b40cb84f102fe3cf2081c115023a035c006813700c21e4c3c585790af6010c0ac80490bee20143b484f102064ffc2b68197098a04e43fb8881126a35d42518d5c898b042408589a509463e52081c11d022a056409b806109e213141028102898b035c2e1811d00861e2c3c98049100a17dc3b493a3110a1fec006813700c215e40fe4205864e09220fec9cb027105663c18115026e018427e815906724d820acc13700c21e4c3c581fd040a15e40ea8506822b047406b8783001a04dc030856f0af215ec3138e231c9252444db86a9022a115c2e184fd09e217944c7893510f622149b688a70ff6198c68b8f0b1e523c4425280870d2e042cb7393892a4651fc21096a30f7e1e8c38382110332562c0b086df0b3208bc495892511c212440ac84c503e5198e00681a90272040c19394e28bcb35346bd8d631aba34b4a1385e4822b07f410281d501ae26dc3548f050352003409b80610af215b427e84f10e4a3d5408a8f3c8bef0ce412445078ed215b2237cf051bda368c7a78c3d1e79093e0068d5327aa35ea104c88309cd022e17d83ba801b003404582fb26c101662589694801b270402c800d1cae3ca418e89c31c290166006813700c20164714832309fe379a02cc00d063e0c8402c41d1807e11a202cc9c31b9d0036237813700c2003402c84f7166e3b5a02cc00d08de074476b80590f320824129838301160bec1db41d18f2608140e883e7001a141c08e803b01ae093c7cc8ea71af63d5422e810b046202144c794b11269141e3c9820503a20f9c00680d700fa022c17d824f1f32372c7538d7b1eaa1174024961b126a198c7da887b1d0e4d3c2be827d2b221a441ac82f2849f0bec2eb899883a3093c006878305f607f410281d103aa035c08e955d0a0d17962e18e7e8a0f074414385f71b9635ec0d4898f0076021c7cc810b08ba3d542e184a5126a21ec44285e50f7e1f9c3e78984849f141c006c11d064200346cd81d185f60922006c5790f06074474f811d06423c44085869708ba035c2e0807d007600347458231010a093c40a87cd131e3532127c5790af6182c3098f251c463c2a006c11d06423c1408e83211dfa3c2c043803b01ae170473f8d4d01ae263c43d857901161e0c0e88e9f023a0c84788810b08ba0bec3df822f001a0da4158824e83a311bc75783211bb1022e4dd89c11dfe022c76d831f06420474712408b93760bec04581d1049638920e8c1d11376270477f8579026e01841918e071bbd07464dd89c11dfe04dc03081d11c4a0c8c27f8dde83a326ec2bc846f1d563a7c77489c11dfe3b8409b80610eca3be404580d700fa1a5c22e82fb285a365c49b887b0afa3a241e6934b002e00646c5408b938226ec77f846f1d5604dc030808b0eca176409b80610eca3be439285a101ae15e474f8ee9023a3b840e88994939f009414e49958216170403e869708ba34542b785790af6125c772860909464e3443d887f114e206447895231462265451d8a390c66147c379965283a304dc2b580608117168409b8061011617540e881d31376365c7708ef913823bfc06b85c100fa15e42378eab1d3e3ba434b845d0af6125c99a8ee51cde18244418815147a1afc51d41d18af204dc2b68060811726ec4e08eff026e018471283231bbe074404585d89397065c2b64999abe62cfa237c46f06120c1c1828d071c2a1e0c72b446f93960c3c237850793823ca2237c9cb061e26ec23789c11dfd11be4e5812905a604dc0308507139611bc2eb8e3c88df0c3c6bd8035061e0b4c11982fb0af215ec1248e491eaa372c4cc8457096238f46f785a10b46005c00c849f09de3e147cc8f71010e182423749cb938617ea283c4fd0a0d271e00a9576811704dc0308579011526fe00a826c937726fc06b8783023a0c6c4e380591eaa399c44287df070a26ec4d48d7a938f26fc08e831b01ae27047aa8d7b128a24d24dfc13700c2270427f89be938704dc27f8060938304dc27e8060937f26fc72b831b1b9d26fe18b83191c2926f6187947693530a1401a807b033a26a24ddceff137638524b7c96f0ab2152c5b749bb82d235ea4dbc9b7008600e469849b79bda00d46a949b586b60b924d9c41905a122de0d588b6834b0ca40d249b18b861f8602187e088cb010c09c942708c926be6098c150a96306a4d0c6970d32268472049a58af23afc74f8f7493471b242cb941493432cdc7104993861e57e2210d38d008610824c3c9451c1904de4c38c53026e26824bbd65b16f904de4c3878b0af2264c1c289af026e26c44bb9679134a0e9c4d149b1930e15e41d089a2935f264c1c2898723d226bc175c2eb198a2c8c1d28c96935f151c4d74993930e15e44c985470f261e2c0fe82051362261c1f58419267e30fa4d8c76b0a0207624d7c7930f1653e24d4c05502b1) (ReplayFast.packedGroup 6 0x328a68ccd17258926f62e089bc9a2f410413e921088cb003c2324d15a41209f48184d0f87ba048c17c4d07a53240bc8de853d253915163908544932306344c84d058ad60772671c0d91a7133861aa959f05f12f1e81c92b30506470a5ded3fb04aa528a5dccae117ca2f84594d5d317b92c1e5e08bbd17862f245dc94d9178d0e6e1208b0707360e8c5944b0798320eb41d48b06997f3ad45e84cb3886a0832658c38107060c9c1dd4cad802a007c9ca824c937b09f44de4ca9a33a3fca4dfc24b1132167c4df4ca786e6057a652c5c90e72488a651c6210e45325e3118298991f11ec06b4c5197b230965fb8f6a963710d41ec8b1a97b72fbca668bda980f2f84a668bd097cf2f9c5fb90b521a604545104bf789564cca5f3d2c722ce04549344bdf8b3e53fa5ecd215209a09f49734b97849622645c5c5a11713005c24d4b85892e581424c4b7d992e53346524a4b95c22f845f2813717a1169e03385a68d4b1edc3b446418d4a17ec1aa463f8c7e19041538a4a8c2f1d3c30b864a96d7306458495a119490036219800d0d4a1412513c09f26ed1bbe19d8cac852b0a541e686ef0705109e3528a2687d3109c1f48422967f027c14e4b378f561bfa596c7ad0f463412518c4e90a090a262e685d1295247d20ddcd4105124e1c0dd413b82d204ea2ccc4350af2166451843d387a6190a1ebc3d70a663b9a1f4c32507d1048609084ee87ab188c1ea4b25ac66141258dc20d023e268258cc721285d2c4e35295929427007c5094b0d84b60a221eac3d505312b3e10e96069597018c1344a67844a075a52bc7510e2a550c0924a4d8a8204923aec7510eb91aa673481f92b9216a43544a4b8dde15e2523cae1168e04bc5e04a45a39246b41879108948715b4278871c9483013401749eb9132092c00a89ea947b3e5cb184a3b8ab233c251cc5ad04dd28de1b88578946b015c2f093e894631c6c10a4a2d89ae08aa515c0491eb128a610e8a56929b15544a64a278d5a141202dc6f700b528662d48a18944b439c37b90e28ebb1d742bc4a23acfe4602510d07f210a128c84046ef8dde1bb410a4a1f831a150a50ec0c102be1aba50dc6210af128662d886f0942b16845664a13804a057a508c5fb26810f4e1e9820c941f1d3c3ad8578941b357c2d093dc9417036cb164a098136039a502c03f1381280e586813893c740049089201223a278c90b49ff8c2a1e0c32549fb8de21e0a4fbc0a1191d27ce04a80bc93e3155c39949ef8de218524f6d07d21a6436c85a8eef28a6139a4f5c59f04dd27a62f79462936f26dc86b49e784a6013c2fd83770c2a08524f2c0952bd5278e01c88c093bf09bc2d382370419276e10081f903b127660e481c10419275e8cb83ba93ab19dcb3249d1864633ba4e5d2a10646452a4e1c5e11383170c6da49bd80aa178cb0949bb8636475a4dbc6f721b526d635780c084e316b413840fda1321bdc84e40f981fa03e410649a98cbe56224d2c11f02bd26862fd82f4893f14ec310849e933714e44ab48bf8e7e162a1efc60b117d0a7e1ef829e93331c540ca4995a74e1a1474f418f87ae08320c5c18f031600ba4c8c0a109391a8e3518df4931f561cac6491d9a9e247488543e585d210241f2498b92460af24c2c2b10145019618189b480c70194031820c92fb015c142897c930317049a4497d82d200d403d49518b9a5222499c30f1ddd2306466942709cd203638b840d0ed51f3e04f820c8f3f089c0c3840b03a91e661918e1a8a83126c24c86210a81003600689808f270034b47478b801a3a7230ac00d0c291e0e0068ec68c870034321471f801a301a386c00d1a311abe00696708d5b003435646a5801a1a92354c00d26451a8e0068d588cc700346e945fb801a1aba2f5c00d2b35048600681208bcb00349f645af801a24ca2d6c00d28891666006871e8af700349bc4117801a045a2bcc00d0f3d0836006820c8adf05dc384880c89d300343568fb089bb106c2b586d50b5e1dba0fec00f000602d20accb97133504de1d5883c82071374371851081af0954a84407d8bd62062030c69712f90036081800d1a6e01f46c280d71386373c0198598801b07f400689c31bd900360ac8037045a01f4081800d026e01842bc857b09d2388c6d18f3708b6021c2788f3d0216035c4c7895089d3003409b80610af213f42788da31e9e3d54a018f3d2926262c08588211aee23ec38641599aa601f4695800d02b222144128e3082b3578449b8d5d1c6e35d203ec07d026e01842788d6309fa35ec34b8d53020634dc006897d026e01842bc87250ada074c6a6873b171235d203ec10302b2035c4c7807d001a270c4db85fb0b3208b42e2872b0ade206c4118825114e116c09b806109fa13c47aa8f3d1316042c274881709161f322ccc00d026e01842bc8e2f0b8613f427889351cae390444288811342042c3fd88fb0d922c8409c41599182040c6ae8f3702b238ea2b7c5d1001a263c14193c901d21744006857b00fa0a0c395881d0f8a34fc26c4507903a1f14b3244c58d460b9a237c1791d65093e01b8e8483fb003470d4159801a035c08ec28319dd040e081813709e2018208ac5cd1379040e08181151dd204dc0308579001a270408181151dfe1a5c77085cd09fe26dc273888111f61b243928ddf021622143fd81fc822b056408a89c101ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb44d44f61a55240c414191be9a17342cb1846cd8d9a1b4410a4f559f5634449558f4fa54e129c9524f4ba5564a9c25990c49e8b40fc1918fd887170e2c5824b7b80e640ba2a6cb7b0a993b6e0108eda9d632ecc7588bb69e7b2a145d4807315e93ce63af86489d4b03fc7524f378c461c8a798c5ad01753cbe08f82f49e53344494b446f97622ecc5a1846f175d3c9613282c69e4319cc26c446f8f6211ba788cf111f8109ce13990029e234334141908c9abf357c5d84f0b8ce61dc4072959c9e0b294c1d68a8c826f2ec456b8bb5026e2e9a77fc4d714de4f045d488d5015a53ba68ad6811bb2345466284b104fa483277ec07315093be66298c4d2782529c6f4439798ae0eb457a4395872a2c041cb8aee9ddf07340614ee9992a19bc15e4ee78ce63afa772c4d701853afe07282bc9bb33afc4bacfbb050a09e48534299856225d416383e50532376414b4ee18baa325276ed44103ea527a4bac2b112e93b6e00f819500c53b5e34b96ac9d9f00e40218fd89d8f06a409a4ebfa19a3f0413e90a09d77047c17c4eb785a20b1c07d82bc9d6b4ff40ed46cb81fe4c82362c6cb0b1a1b125dfc04b04991ea62a595c50f52233c0f488bd29312ba60e68a3c95b747a4168438d98322f2456c8137177d0e2e1c58ae9071a2b6a1c5c3a507153ace04b861f856a187a758c63117513abe15f8b9f0cae16ec5d44eab95da01cc53e42c988660b22753c6572d2135566aa824116020e8c5764e9d979253345df49cb939646f274cc7bb11d93a5608f82f6871309041d183889a0744fc8cf41218ada04842824cb7ad2e11146668d028a9b153465b83f719a10b2621c82c785920b1a748c83d188d3a2e9818dfb23d53a26a37876a9d0f2f4441e8be08fb31e9c3ec4e85926649d273fd103286e426a73ed271126645b20c6c18d1af539de26b86488593135c164495392a60c7c182927892a7478418491b0923b254c48e4b839942474a172d25d05ca4b02149c29321c206b483f454d96f62e0a149c1af035245ba11bc293046d149e0bc8526839707fc2a641c38396070c1064e758c322cf2737c1c7037e08325ddc59f29012c1660c8b0518322eec1cc8ad89cdb0bdc2d5870c872b4da41ca8c2c87c7010ca43411f823e0f8a70ace150c9139a626b87830c91395e097886e97cf0c840978be6884b4cec2128e570942431a582c3ad1609398e8aa91c50616496272dcd1122b528865108a23944612ac258916a892f187424b4cb3acf61aac5e7c123023e32cc1794b1d8c3a12721c4c38916390e2e120838b179d35565da93b915ad286e3dc8d548c3b187450d4b05872e2c1272bd33b2189392684f85092409390690e8027804e429271dc77d2a1938deb6c8c8891b323642bc478381b61e0a718c3d92cc60be26a7cd4f15e50fa63c880db07d138be62b8af5187e04dc62946b78cba545a21ec7970f221adc21e4e298352230250cca190af107ee0fd81d49c4b195ca824e2196862ec45db886b174938562e987530c2a191a703d4230b59381606d8a0e9c07182431b4ca199420c7418291449943499c185916496d72dac6508155161137b66f68e0323b612a48484e038942129484b4deda126476425791e496b331646298c0d16b216146194d8196a2306c1fb8c088a9b07dc0ea424f8506093a295c54d0a5525fe184897e8d5312c46f641b1820e06c215dc2bb0d51282e26b8a0a9183010c46049978b96023a38dc557132d0e4e3d7839285df1c6c1774d0f8d663602596c7ab165920363dc880c945f1acc68743cd865a0f342d185a1145e0a722d6c2530b5937f62f7857882cf08bc0b34df780725bb20bec43102f911062ab84409bdf1eacadb4ded8c165652046c231011937a63d594aa95c7116c5714d2b87ee55c2413c27d104d0d76083835c9887314c41e8c3e97bb0c7418f915896bb2d746214b4781ce08324d6cd2b13591ed65708bd117ca2f745a387b51781379e18f8309236912d625a93c30b05377e3df9656997f479c65f4ddd892e12646ecc5a91ba7007c13645b58b6a15e221fd629087d373e25192ae9323264410643e382460832177c2ef07c5331681884b1207932e66738cb9267e33126e5c6d105592c9659283548a6714cc2b64dc5844a159c0ed4d978aaa365a6dac66b032936b66d18fc709463f3a6d1c4b1094a41826cdd45d0ad9365e3d394352bad36463d395d8873b55cc580839d1891363e57e8c77075631126c5d47118d9357660d8d5d181531ae6358af287f70fecafb8c4a90d70fdc4354d6395e62bf46358d629b0b1edc3b64b6796ce3112199c04b066622625efc26b17be09a26c0c3d105e535ee05084988177018c13640b9817202ec0174d77982a30648778aec9aeb312c2aa8c3e9ae3156463f4d65985209545ff4d639a8221e26afc83d174d35761fe8b509ab31c5c3524d558e2a15e26a9c83d18ed353e41e8afc9a9b1e443b64d419606155457a4c6b96060fc45784b67aade31e25aecb5d07fa31aa1fdc3fb07f22d9a69ccd391a7f34f48e9827f209534f614082851fdd34e694e91bd050640ba69bcba7299a2ec231bc5c908c618da698d405206134ae6958c49074e2c02695c3a9075a2bca693d449048d348e129826b0b5b013c2d64d1b837e03e2647cc5317fe2ec46148c5f191e31b2015c02b048d328e2bc86ad0a5e) (ReplayFast.packedGroup 6 0xb448f483b7044e0b241658b9d1312006c5ee932b267a0d245e781db070606141338265028a277a3cec79d172237b267fc2bd21f610925eec56b0c912e7668286488b4f4cac99e85a703b5272e71182d50ce6272c75f4aa5973a2f1a4e5c01f04dd26ee6b4887a862b272c55283151376442a18ac3150626445a4e5c9cb17ba47241909108998720f42c38def19852e767b084af1e21018603084af1ec12dbe82b89cf178d2c468de8e1b252d2ab679491bc954b0c5c188831922d1018684690d1218a01848644aa399360eac5884a6dacea2a8a3e9c7d321a929965568a65154a0fbc5364b6d96da15242ab8b6e97331afc5364427884e13ba12dd0a704b647842e091dc886b08847ce42f1886a0bc25c8c31f060a5852224c4490f792d3676d826c95870864a8e4aa399d2154467f4a6b957e29ac5618585154520d63be883495a72e445a68ad3173a2e640aa95b28363089c0d84b7996f229ac5698b9d173201ccadf516d964a1a1487a5161843a0aaa8a1d2c3094a4b4282bd0571c363fd2898c30f24c91bee3d686fa943710cc50d85650691438601c80431fa5048610081f502414286182831d22852c369788c9f20ad06ee58681ba968f018c1b78b46a11f133c26c506f840207e40ea500b86d60db47fec3dd12ae0832795cf2b063e3f568378275244d3cae18f8d09850609dc80547d39e5642841848ffd232a09f48db41d1a11e34248e9919923963fbc42287d303a134261a990a722612ee613b8fd48f3b1e7499690b3094a4384186926096532cb43d387b11a1119d633a8578948f291c5dc4ae196522b82898c2431a22206c96292112cfa4102230c78908c1444608f871e972b2ac46728b2f19b22e54673508fa11e344486950f59d8a0d521a4c787069143ce0d491128d9f1b3c7114f2ba1aa42848034b3d967a3caa877d285094a4302870d65521b5433e05688c49fd746dc8ca827d1fd5264613289908ceb16b433a50cda00609dc82c50c7a722262a859d1cb24ba0c3496446b3ab0a4d04359957887bb08341ee8e9490e706a487c414f90e6053a853c25b0b9e17149844e079c0e09b2850c305063e40b41419292a00b40145a44e8ba1363a2a254c4a9095e4afa84fc5f90cfd426e98190f9094a4c42849c21d245542460c4853e9bdf17e46f74a2faca228ba83fd1e120ba09d490f4bcf83ba50ec69247d7979e1f5a517c26b159628bc2d650079ff647cc13e91a49ffb3fec1848fea9fe710c4b6e4fe9815a03c26f3d113064247ca663d07d094a457a0e8c25b03a116ae2d58640979f379c8f78305251d0bd65e782f4932310e426c87710c3213344c84cbda3a2442c0d5908e954f17e498047d9997a2a9c5918cc700e61f627ddcfb9050a42627dac4a509624c527d8cc6518820fc461a4c998c424fba585cc1916160eac64c4faf838a26d20e0c1c903821e2a7d4d0e3050a3f124ccc26b0b5a1c5c134c253009e09ac1348acb0b5a007c01089989f47509482d84b31f89273e13f828523d50f6e31183db139e1c7a7ccd335188515166ff86390a89038e0718f868a8b064c2a24f87951602b45b04f75a1e2128c87140a3814606440924f71858e1a2415e4733815a1cca7b3c04300723f6a7a5c2a70ed11f3e39d8a8e8b174e6c2c5409b81361f3a79bc11b0e192c6658c80a30e390e561ca93289e670c6c56c4f2b899a0832782c4fd03b93bfe625883d18f12d5e663883d19d129e695b92bb0e7a4ad253bc3db1e6d29d69e8964501e929ce30e93e294e312c482b4975896225d235acafd16022b1c35a8afa94a33dc4235444394e629e453b8a5114ea1e8c10e82ab088629c2582ccc51f812906541883d151525d601f8bcc915f00fc35bc60b1799038634680e083c32ed45d88ad716862edc7998ba281c753345ab40e19dfe25d435b8f75160a006c3448f05057a24c41ce88af01c2038c0f0832f065a2902782c6b7058d3bfe35b8f869a2b3d2c68a84af09624ad268ad0cf095a432a4bac6b71b362c144d6933509a218e235bcd9b1eea2c14160844d1a2a3cac77f84d712ea355478282fb082e102435b80ad075a2d9268ac4d7266a34542688479176a2e7c5d88a6f1ece2eaa77fc4d7176229bc1108efe9f2b13bc04d952e9f131a94335954296af2d5c0568a829eeb3e247ba89ac9f133dd47c3cd9b160a34546af4f85aaf237fcaa14f81a87a37fc6bd4f759b361a3c58284d708a623b41078f751dfe25d478280ad16ca0eb45634eff89a2135c77f4f7f89fe1dba7bac4d109ae345477fcbb517622b5c5378bab1686034477f4d9b89a2135c5d48af518a6315c6268a8500e6007214bc5f10b3106466cd856d1486064414b4d9b9486325c6cd4f4fa9a65544b224dcf9eea3d3c2568dce9ef31e3c2f84f75a5564ad425092b0960b1a3c7728b05135a3caeb3c8d54960b135c58286892cde3cac1638f75145601244c54f7587d63d567f38d369e572c1477283eb083259e41248fe717522ed45d88ad7176e55a45d04b059dca135c74c82c70cd21344582863914563f9c5258f5509fa3dac2b58f2a8bcf4e8c2f389c0960b59bc15e892300923f9c6af46b789ae19dc57e896312be2c0c5788d41158e0e2c35b48af926222bc163438b8442085c527438987160e245824f71a7320a927b5c4ff09fa0d5a1cbc397175122be457837a9ecf)) (q (ReplayFast.packedGroup 6 0x4c4c563417d8f9e05f2299cd230a662b2a5e4cc5f18823ec443c4637a1aa2fc45e28b930c6d2f1680b907f223e246c9dd86349727386c5c3c4a3195116d6156868f0be216d2015d07304b62fc446284b10a12405c83f802b223d2dce839825b1e0228840f38e1b048e2adc40d828310863a1255dcd1715811f6641e87d893c71f8456089e320ba09f490f49e396ba09f44f1920323f625fc90e47e184ba1f845bc83e315762dca5bcd18d0962420a55dc3e31182042c94347e195760f8c3f08b73821604249454abb957609f47f184b11f6d2aee89184b120e91f8646083e31c92042c13e902485cb288455b94f3006a04e43fa87f91086244473e82e5126639ec93b40b184ba254446087e107c6010c4428abb00e6003c08587e7016242e25b6c25d16da2542560cac125892dc60d48cfe96db21ec440884311f624ccb54962725112cae01f8fb695b32b6459540ef9bde03ba514c83d0aaa28a25aed05b204241044bf9012965741c4256906a95b32b644608fe3095a3f7a56cd02b095a409a560d30924ea49144bf9306871f416c1c79052957f12b4251917c9577368c7df4ab7a0b6414c2558fc48393030c0e489b492a7254c8594ab398b231e42a48c7294533344665850f165526861108a2885e30bc44d04aaf913e2a865b68c1494b32abc52c8ab10a1e2aca549ca9315e92a265408a7b150e2a2454594d915092a7688e830f24012a6e18483212231227e6078c0d17e6304c44f8c089533030c0238fae952b30645768c112ba63052549cc5718425324629453f8a8214fa548cbcb15b22f246788bc494d33f0c13e90a2884f109c2824a658c260a4229acc0b182a303429a8c1a803b314c6268a85003a315a4f7c0cf01b22a1a4a5c433075e27ba2a6cb6714ca15344a58b5c8307060c2824a6384aa5322011c14700462c92530c76500c125be5a488c521aa1f4c4b781af16e529765a488c521aa1f4c0d78b50922f2e945db8ba3122e2ed252dc68d05960b44223806100363a4c4c48d1f0ee21362527ca4100e6358a435cba9173e2e945d5889f175d1c6e22b845925d9153e5b68b7082b31c6c0ac8b871736153c5c941ef84d617b4a118dfc82fb07bc55c8abf152629a45508a5d15822adc36f815502ee1c243d1817c83df1604469884f03de29845278255152221ac54a4a4f949e56c4ae08a5a94c32a644358a9c949f2aecae08a9a83df2de45318a4f03de29826f7c1ed2b41252e039894a9b8b458c89892e4896b088425a40018af217c4000499d8fae1e744ce4d699fb64594141910a9a4b1ec44cf4d058ace2a7a5c0cdff07c2080427449cf939e419c1408ff496ff2e042a48b7e99ff437485590df2d3642da663ccc722b52b3e18a8d25264d18fe21b863e8d471a8c4c64a6d874a2b3a38dc71b14d9338631c8f84994b18e47c04c5b813e38c260fc1891b892ff6205952896d310345b442bb84020aea24fc0a1093d2f8e2a3812480531174014416f873205ba12fc30f04bd1c6622c871888ab115c22a463f8f6e18fa52bc74f14ad00363dd800c852b08e414a49e78476279a49dc0991275252e10e894a979f12b465246538ca2194c40c47a998e208843d44b9598ee21ac61d44439d4e48ac5fe42ab9746110c5d88b43176a2b5c10987ad05552dbe38181af035a41ea5afce9118e92c2e1ff8bb693bf0fcc5d249cb8866118440687b90e1904fe00b8c5a805f051409f802e830707640c1818909dd109e219846114361ee421349798c3651d2381d14b253606ac86142d596c20fe462240fd954648ac585406189b2277c16584d9099611e44bc855f179e192474982d105aa0bec39284f509fe286c4a789cb0e060ebc0618be31a722dbc03093f1172901860308b5f1f52386c84a80fd1f723b5c84e4b5f9f0e06bc2a48b5e97c72ec45d98b43175e1ec429545518aa22d824e5cc8913952f7630d94432a1d2f3e4bc814705a92f0660f883d18512e760568ba892f325e42ea86470c3213644efc7710595264697c8ce092f30b541aa89911d26262432489792c4a0b441d787b905960ad437883da92f3136416a835513220b441d784331d262624165844f0ee2039408f897913950f6e1ed857893230b541ab83510baa50fc00c82d1192a19bc7498649003610cc3dc8edd28821c7c0fc8d6905950e260618ba114fa30348678b5085ab264416889df0712192427f846109b2286c21982cb089e03942bd801705aa423a1c4c9df1322271c32482d11c9a030c7498989288207dc0fc82cb09fe11841a4880d1a4a4c9c1bf838904de33fc7f38bc0932319241688991076e51040fc82cb1d26341426c87710ce6286c4e5499185a22e744ef844f05961924a7180c313220ad41598be29323006c26c8ee7009a0dbc4c84b9d973a306432482d10c4e2f745e74d6993ce3ba25e7d44103ee0dfc1a48547179d2f7632482d1288207e41658bdd1a0b0ad45f1ca1b1912423a5eec1f903ea2624324943d274e0bdc28280250aca0b5426c8673211d2f3e5d08c1517c6305a5cec64905a21ee4a718989123a0c541db836d06d6136421982cb089e19cc0728ffc9723186ca8795c91e5e510a1c5c21d07152d565aa8c0a93bf277c5c880471eb219240e78461038a3a4c168966f086647a44da90c705952e464ef966f1312192416887b928ca15acac049df8c92) (q (ReplayFast.packedGroup 6 0xf7625890af220225fc85e438b89624b121c4c2ef21c643fc25690f885df0bbc98384af26390bbe25984b126050b969a882ab9f6a43fa14bc0fb0419088e22382c683df0b2410641d19936138465541a597d2551c5f5419398da1544629419199823394aa38cd483070bbc10a4173841a047c62d40e792ee155c5bf40238cf2527200ec22313410036111817304322aa2000c00d0046296c27f800126c21dba000c02307761eec1db9611001a296c00d868919ae176400081a51e6e0db414b400194b6003401183bb09fe335c2ec84470d121eec1db961102520e1400d801d15320dcc1b78001152a1f5c3e98140803b003401183bb09fe13d4160844f088e1a242688a5b01ce5a14a1d894927fa049400e40e799ae0edc1ac83bb0f7658440948677070a04fc4e380e7030615e41b98371041a06440c98159093226744b78a90832329740e884df16162d0a0c1ca5b0bb20eec3dd961100361e3c0c18297000225bc24b899d160d060e1db961114b60e145a3849f152a04944ce8b1916b100360068023077503be2b381dc816313a4aa584ee801b003405880c32cde15ac20c84268163296c3dd800d12862da421984d100461a24223844f05823e24352876f076e1c442b58aaf01620dac386954b07b902c652d801d1442079c5f380b0801b1eec21984d100461a24223844f05820edc00680c3131a59bc0778183030e1a6c1b5878a83070924386891d135e227a077c56709d6060a006c023076e0b0422784470d121eec21984d101de1e7c0c8856d0a0a003474f84e91f2a2e020c8c1df06da5b62077ca5b01de07bc28284e90322367c09241ef8a8e15b40cb96851a3a35ec44f80b1003b2a2457a8ba900e60072058ca2103ce0c8418780b10a1249a2077c3b714b603bc28281dd274e064409285370a5e328c7988373041a59ac44c8a5d123a2e820c8c1dd16b103be1db856701de361c29885791e620dcc1b6820d2cd6226448e838881df151c52d838503222d6451081e701de0c8c1908ad71e0226fc6284191870a06441558a4683232d446c08c09182a1ccc53e40ef825e07bc0c88ad320be2adc35f86f51b4603bc5cd42ab96d62a5c0398b0883df04bc0c88ad300e61afc5a74191973229aa0becd65176105ce11189a1164d05065d78bb10a962eda090c2191fe502c685a88c121a500ae29b84988047134417d802306720c9419d84470d1e1a24058841b0186296c1f583b905920b1c1c28c43005634da058c6890d1e296c011844709a20ee416482c7070a02c419d832506720fac17d8d37148200ac05280c32642103c2828d63149e136c82b80f114521fb4633963f18ed00ae1ac85d900562dcc1b8826711b1038e99f8d7481633a1c3ec8ab119ce33045978cd500e6214449f402394b602c42ec84d1070a006c01183b9024213fc27a8329028e05040a4876f083a030c34782c71246038c15e8639024a32fc9368b5681c70b1c061838500360dc4133859901c5048601183b9086e02c452d85d905f619dc1c2801b06aa4684176836d05d20ab42f882150c0616bc347861d0c6e2e9c6b18bb1176a3dec9b5402394b602c426884330f760ebc01184ff028e1dbc160844f01860aac299812502422d2446284b317e10486691849f1595008e1d787bb0866176433b801b06aa1a24160844f0c8228bc0b981210186263401189a5038104864c8812082e71da47bc8f4a8243048431c819122d904861558533118a2fc44b290d50962182c5e240b194b60e1419f832705921a2405880c3009259bc51580c1032e578c04c8121058e0ee44c5836f03921dbc6b18c431482357c0398ad9071d04864c6966f075e113c50e40b18d1e0b24193833f09a20bec33b8a5b070a006c0b982c707720a841ac80b10e4a54cc3b4856b1f12250c38884f10f1e048414c85b50b7a310c6af817d03ce288462881a916da429455b882721c504866218a411abe079c5108b6d156e0b940398b71015a1ad2058c17307720d64193833f09a20bec52d83850242065c54f8d0509e22e14058829902fb310c6af81e70fc20b92058c1972bc6358c6218a411abe079c510807301622d72090c173058e1a2434782c9064e0cfc2688385145a048431c82b301c615145218a3082430e1409080e39ac6310c77f8a411d1a01cc2a680e31f8505ce344868f05920cfc268867714b60ebc160844f07c205ccb158cad16d21e7c2a28a43141228c20b9c3af064e0cfc17d8a5b02e654cc5b4856b128626642a384f10a66323c544838b0b0223543268f4f015a278c5a14173875e0c9c19f8ced05f6296c0be81970f3e2a7c68295a50a8e13c40f781730a66323c54482210b02236c4f18ad71746495c5d5417d864e0cfc17d8a5b070a04840be43e1970a14bc2bc865d0de216c42d183e08cbb167c2d483e1971209320bec53302fa2e142978d2309be2aec3e78ecb07c235040398fa289bf2b5c5a18bb1176a29bc4d389ab176e2e9432e84de957729a45ec84b115750f863e7838b0b0223543268ecb1e9e02b45a98b65158e4c4c5a141218a8a0f84177812094d329a486b453395ea30845d48c57150a4c4c629417d83ce28840928a430a662f8c0be8c5116862ec45378733174905f63e7817d168629bc5d58bb7015a56623e7cb6118f20fdc61b417d8716160446a864d02fa3d3c0d48b5316ca) (ReplayFast.packedGroup 6 0x2b5c0948385175a2ecc6928bb080970524269844703fe012c0238019002e00540af83af06de0dac0a2850109ea13fc46290d516921f4c29f81af0a9d052626980fb029109c626b825b2d263b6457f4149845210cc1068447057e006400b84d70292192450b81450a0213fc50d880d032905260a28501002e114422384ff008e0afc0258015045210cc17c81250292126cb398621076e16c4805827114b90be626b8c5718aa2bd477c8ba885df182c14740d795ee2bbc06b8aea85db00fc20f951e858b0b1c11191e88587308caee8bf485571e246a642958be61b0a134c7ef01e109762568f6c84b315e41b6879284ab00dc740423f861e3bca11bc2b10532556a0f0cee109ae296a0b9ce8906a905661b8826a81c70dbc1b8820d093e19d2051c0a301c603fc0ee856b09ae038c05180ff20de3c6c0c48159075e0b1c0ee87bd02e60c9c2a3818503960894acf83851c5e078414c90fb196210740f386db1ef62d7c4d78eff09a617e439d8bc90caa3e420f0ce2f09ae1ef41c2883906e22c7420e8f7b09e209745af81c38bf226ba0b9c10706aa4684176836d02e60af436b82c482e70ad44cc415981c6028c07f906f044a567c17d83b9057e114432181c3064e2f7c78d81dd0a8e062426993fd191e21ac0ac8237083a079c46c8a210e7605cc13e825b1e2e39220e1c22509ae134c2d58990831b2e8c5da8ad722c22ec2071c0a3032e0bec1c284d701d20fac20a83390836103c1dc80ff044603ec3de818d0a8e070c1b9836f03c234dc4628bf10956038c15a90fb0af232a4ac785cb00fe0962071c2bd0c9e038c4ab41e189ae292c43c8bf0831b028c20d841501f6088c20780ff064a38bc0c690fb024906365338189030a362426b87bd077220e41b88b1d0249028e0f083af058e063405180db03c203fc06e83af0ede151c1c284d7026e040471784d3047e0af431c8b5f135e10742fc854d2a2617c211fc3af1c5e151c26b836f0cb208343f284df083a5134b4685f90be107860c680a30ede151c06d872505f60ee411482bf0f722da4134866b0ed203fc07d9111192e0d542698b8502b3323c4358237157628840f388d902b205cc13e825b20da48720b9c2ab158105660f3815904fa096c836802682b30f7456040a3831a0bec0ac832702e60ebc15f80ff09a62f7c0f08237014608fc11b8bdf09ae09545c296d90f9e096c63f8b6504ae2e5212dc4d70bf230ac57f8a631801095651081e7024a23645f185c1148609f43e78e4916521a642bf88d3109e095444f90a9094a487212ac2571d46009a11fcbd914d212c468b40a3847e028c12a82ef217a4404857897f21fd0956278825c847f2f641c58a68846f3084549825517f5078626b853a82e70564193818d070a03fc2698172831f12c4534417389ae3a3432d8eff16be26bc31885f925224c1c87f931f25ce38a48c64159831a135c1aa82d3031e08a41d782bf09a603ec228811f0b5628bc17c817302b215b45a481e082e737fc390861f02e5063e0c68355020e135c1dc87bd23420bb4174836b06da0b1c07d8101041a17641628eb70af2188c59f418d85f6135c19c818f01b6105c20880ff01f60404269818d1d6e43ec839872504b608dc5f880e91c5e2e4c48b423781d2292c0928f0111b2079c4e384f119de387402b92ee831b0134111823f07720dbc1b88265041a1d740c681251c5d063e19c85d909ae1124223822301fe03ec08083b908460a8402682c3031e0fa411b829487d3088c223832507d1063e1b7818f0b310fa61f481ff1071277e5d88ba513e22d0a12ecac116f209740218469110a1fec1ee90ff263634b498f49cf91b20a0c78049bd8f5a26f2017c107005d0a6e311829a84e315e41b8827087df5a341f7922b211126f63d88c7a81c73bfc31880e31379190e0e58643039617aa1ecc36b07b208324e3c8d927923c020b7c4d7178226bc6668d4f22c205bc10d8c4482df26bc666916102de31144388cb6937b3f74a758c4481c753ac0718c44935f354c624461f9426187c50c829a9343155c0c9499d806a26f21c1ce95070526662fd8a770af125de4c486470c2e1864a5b4879a81621e461f496f9f7e1424815495789ae2bfc63a8c7b26d6311a491c9891d2627ea3bdc1e7083a0c8451046f98ef61be23bac5cb29ae1dd21f4c4d707d23ada48bce411e023a6c46ccdad156d227e830827d24412146a2c8b36866f426cb418336893b0a0413f9058853f028424e8956813f027c4ab8623053d1f8614190528fb3182c2a2478b9f5642840b646b598a630fc8d5887885130a24a0143fb87f6247435a47339742277c5a146b5a8b62d5233ac61d0ce91a6e12e85bf0b8e4c2232ec0a1093516f6129804f0c2a16f232dcc5318aa313462b865b187d18de4e78bc68a772edc5d48bab17622d0c5d98655042e16ea24ec53b093917c6844968d221e1ec446a89010d0619541f7cc4116b60fbc61a45bd8eb61d3c50782b90ce916d65b48db48b330ae451b43d9813e0f646be8e948aa30c3c974454d8f0e1e3c57295348a9709742a593090b8e4c1a2a5c5bf0b824c2a0c1d365030515162e3863b27324e321fdc3fb1ab914de48b8ba08a6712b4b4a44ef975238845db8631176513ae6508e2b1705137e2988d7a85cb0b947ba84279f6a12ac97d441d984a3d721f0c5cd1e7d)))) (q (q (ReplayFast.packedGroup 6 0xeea025c2c901f6040426986b30eb21d942b584d7057e285c49183af0396012c48e80288d67135c74989890eb21d942ea86470d6614fc4a5824a8d67135c2ea866f1d6d1ac63b284ff06ad17de7f3838d09fe0c5229fc22908a50d6ea718fe7062a0e320e5c5fb0a7d00f601e820a8053306460a8029182106c65eb8bd521262f4a0acc78f0f0e16b40ac4067a0de06c40e5806686971e1c1b682f082e71abc04b836b0d6504f620c856b0f72089c0a395330daa1bf454f813d292205ca13cc3b9082e0eda03ad0150d86490c35891a900ea17dc8fe834b24a60cfc919827900aa03a451940758d6246a4897807524660d04929924f006a17dc8fe805501d209f403c87df110a25449214075a25e17dc8fe80e900ea1f6c3fb816905f60d6c07f90ad1d8e48ea1adc5f723fa1ac48d480e90d860ce41a3832d068a48cc929922d225e0d6c03a963512651b0e92785f723fa015435891a901d209f41249243215a170c7d294e3096249422fbd24f0d8648ec35891a90bee183489745f7a4861b0c91d86b123521c742fb95ff049248cc929832d02d20454916471da486170c361923b00721ac48d480e9215a148c929846910f6210c3ae8285246638f4223833907620d8c38e475d8b8600e423488850fbe163c925471d86b224cc91646c38d8642b492186b123521c749ac912f03522b2492988c10a1a48b238ec6c3215a490c35891a924661c7489781a90626493c897816913611c76919940724a6493c36bc2850d8f1bdc5da46c3a4861ac48d4949124a2172402488992c5e493c17d9253126a1cec44088fb0d921b1434c86f7245a0c9c91946b1a48640543588283249d1ac692580570ba203a49e5413b84fe0c5c09d465985f60472327c1a9093d190e18d84208b9f173c01b831904fe0912232c7c32cca3204b05888f1a750a36146920708ca46ec32182752059190e93c92930c86208c44189352059190e23291bb122a49e22c7c0572c850a3614692928a23065c6c1428d851a11948dd902d0c9e0ac491882a10b26206c9b18887124e49f432d8c9f0cb2320410c9556851b11948dd902d0506171432782b124620a8476a8ed10c8639c440d881d26c61f14146858f0bfe144493e4607905e3732288c5931036221c14180370b8a08b422c85e100ae327c6d986591902582c07680eb0f56195436f81550106241447295b50c0e142440c87050ee9020e45c81f30106144232dc5c50506141c2c946598b8a0a0c02b82548c9f40b49498465237649f42c98c9f103a03a43e2929308ca46ec14185c524fa27541654643810e0214358928488cb190c2328d5524b5190e93c902d08ca496c32c865b252a190c86085090b9240b423388850fbe21fc93e803308ca496c0ce88c324d602dc9499231130e193a358c9852461190e07f86430cb7119492d855f205a45240b48ad70cb30a149494465a526196419c926b067e45242329491218206a493c85c303c248c4042849f0cb619d60748a5a8cb7077493c90c1205a296c6fb8f1b1cea43ba32cd4e308cb4d64949929508ca49ac2fb90c10a1240b42df92790446119c150887b26c64d3c6e6890b2462193e11b920688cb193c23282488c9f4524232902d252a430428481a924f2172417684670012021c042887b250a48c49a789852ab6481c94982a104fa351a232d279067e452419c926b0c9e43040d4929505f61724284914908ca0bb2327c0ff0c8740b494a92790092030404c928509463cf205bc08510621f8c4789617016e0fdc0474623a746119c5954621a17e264c84245898b12164a30fd623278117c63c3954c83f7080c0fd45a7a382128c8e345138e2e519a263c6b1157e45bc253916a89174504251913c890f23249d1402f83b606140174485820e169a0bac5690e2a1ee420c876a80532bb410e87ad139a272436f81550be2305c6aa93c11aee144c7ce8f13166a574446785e10b821a5c02b85f9006a042c44e88bd098e1f543fa890900f24e24b5485590052320438c8891111a004c45681750ce2122ca6e402989b615c44e486552b12579423c8c090e3a304c24384850051131e08580350bc2221c453865310323204338848501aa131a2f8cd5509ae29f457687ad1e2601cc5d042f5889e0bd21fcc40903290b565c883d917b9012e219804b0af5039e55082d501ce0fe424f45b18f1a1e543b545ab8dfa26422bfcb9518fd153e2ad855718f114fe80582f486c7168c2cf83628a77135c00043838bd60e0a24fc423158d11f623d94c0889323540f694be88472d945a183ad16c21eb410e858711a624642118b630bf22cdc3bf93ae88472d845b287ad043a161c46a864d16860eb426b8a5f00e655eca81441f8d32042450143e9ab4207b4a7e414f8756053a1eec7b1295a37a21c5c6c72c050c963d687a718fd063630c8ef4822f012c0c6804b025208a4219838509ae03a426982bf08a203ec9ac81170af62ff44a48e6d0a02057c6f683370f3a386c5868c150a92304a0c6c229086603ec2698eb50af5057e26b8c5515ea313c6928c52828b111c0258433028a08a407d857b022e4d6427f80ff1292134c5d882bf17fa2c1c26b84511cda076c9fe8129070a14043ce8ae117c9052626b818d02921ec49fb414997d61eac5f64145875e04a41c284d715ae2ecc5d18bb102a611f2025c04b09ae) (q (ReplayFast.packedGroup 6 0x9560f4893884731124ad041b18c16294206fc49f173a29ba025c62707a60afc06f804b070a134c0d8883d1761012e025864904aa186c1cf809a809719241e982b104aa09841bd837d03fe012c11c42619dc2037c1e982bf04aa0984993834f071909861e989891d26192415a84390de2283a11cc04f0691037e1e982e90ac6005ca1f82b11fce0f4c15f826105d2189c5688439056a0ac487d80df07de158c00b943f004a007c324825504720ee41dd90d50e9e1d9419d8a0f143e1bb4ac042e984aa0f4c1588649057e0fec1dc83bb05d21044a8981e123360d221fdc3d305623b847f343d387a619221fccb6f0e06432c0d4915287a709541e9950f101a0b1a1e9c25501f90986324856b0c92095430d8261073f289c0274261844a186c07f95a284ab174c64a408d882e538a03cc41507f1017e8ba805f232201e425884a3210e460c7f2917b231e017c8c8917506c6445c141932480f3095488b8fe522ea017c8c885c908ae119c8c7917b10f621fc2f0805726c6221c478847708ea01e413e912504c2421c11b91370d5215f46e6867b0dc6338c382808e80f3017c8c891750b92119c43f88f1110a1f7c43d803908ae384c70789c10c5a01e422f867b0cf21b7c068821902aa356c4c39125073e182464183fb0afa023438293d8873f017c8c8917508ae383c8c18b39130a44dc305808c84ab3f948ba805f2322172470c918f22f621f414185e1073e015c3e28f6d19fa45641d2845e821f0a0cb4a405f84aa017ca48908680bf0f4c12a8fe500be463c142810f0cea4562087d1751fca00e4706827d110a44943f38237041644da02fc3d304aa3f942ea9175021e262432386030c32460c8c785c31c1a22143ef843701d2296c02f44378b1e45ea1e9c2550baa45d408784a50c8e18648c1425584aa3f940749117231e327c8bd425584aa07148434255a22e3f9412a8385021e19241e991e922ea463c13f85932d2a127c41180ad22f61f742c743d3821e0b4212acfe5222e463c2e2825522f5043e21b913707a6043c84343d38d1a46447f291750cee1aa2087c43d222e1a348c891751fca00e41e984d70cee01248c7810f138217848bd443d8d1a46448ba85c907a619dc48a881d0f8a463cb32917a886f3f9433b918f087a10dc88b443da2ea3f948c7868d2322172401c83d30cee08dc89288271a660a842588a0d210d10de32d917a87f708dc89b43d3a31e3f94141827d222e449434691911fca19dc11b9175226e1aa41309086873f0e1412ac28300ae00dc12a8243279636cc32d821910361eac6ad96a6821f12c425190872d92460a02fd15908ae00e4706898710f62214892936d046e44dc1188e61012214548bd85e100ae043c009805f2311098602480ff2d92460ca4891910d3645d413086771fca128c304956a84c3012407f96c92306463ca48919122ea0b2c1508fe509464ec443d826126c6449411b8927226d098643d934f0072178c02a827d1a6619dcb61826086c7026416ac04927890716346864901fe360c52d8ada83270bfc14640c7893e064c4d080c682e7077424f40018a0213fc27a80472d925b2c0b980c3039a051c00083630d1a01820b9c0472d925b2c06180930a0213d40e6800111da3a643c4908e8003051c0e281cd01260a7400d82c914b600040b985d905aa13621b1d53d073a373c0b78c5885ab10f4267429d8186051c12442978b3e09b2101d2690e7249920ddcf7105a105be53c92a125361ce494f415f835a048e021869e81cf07fc10183d28137026c14b80e682371ee429f409b81fa026c1948327023620341d78b248237026c193832901fa118426b83b913ae0ba475b861b21f62cfca5990f4813703f407f8a9f093e5afc4d6811b0baa54e40dd809b16de109434286b482375afc4d68a9f05f60d24588811b0e2e597c0b7411ba3562a946af40e781fa16c426b898901fe039c0fa820102463a544e586851d3e14141cf8129073a10940af40e781fa03fca59846d132a1414754811b13960e7c1ce84250f6a18dc0738d38852f03f430c84d30cba388c3678ca509da4e2a0ddc4d727c1026ea9c8ec4809f026c3a783eb01fa135c07484d31d26262414e804f0866112c20682bf129e106407d8e950176538c7f38029037604a427a937508dd013e26b804f0baa390ca1f8505003225da027c62707d6135c4c48e9305aa094c0278a0f0de20de40808296834b135c0d242d589ae3f9c0d2c1b1299a363c0d241b189ae06c456f429d87d6135c06d8a1729c60afc7aa87970eb6135c2de4279a07e0c3480e409b81fa4d8413c84370e9e036c4a784111c0a0b541b984d71d6e040430d809b05390d6e4f48eb683a3173436440fd8ad61d943ac835b0a7e012c129804f0e9a16b431384d701d2134c27f81d1192a19bc49189e706a2092c1a88ad1062a0fec60c8c1501fa341a0e8c7650eb214fc56885470c4e17548fb83151832305491288d51202074484f922b1785074626b8aa303a10d6e025856b0aca094c027874d0eb216b43b284d705aa18543c1864707760d8c11482bf1dc62d3216ac37102b20afc1dc404b8eca135c4c4804b2c4a3b8408084ff06b60b5406d878306aa0db449142d58c3651d4b1283bb057e0b521adc7590eca14fc358835a80971acc3ac8765009614fc35885f68097135c0258eb701b6) (ReplayFast.packedGroup 6 0x540446793fb113a3b4caee8e5f050e11e45d7841d1bfe4fac39940e39752019e26982f901fe051405d8451088e045c12b84d309ae0834033841d14423c044e7831d07662bb460b8777181d019e07f80fb028a02ec2288447022e083402684d3057e08a426b843301c62fc446280670962340c24f40e382b2038c30e865d1595083607f814501761144223811704ae134c15f955d1132092c00b85a109362f8c46c82e50ef609f4576821d0b02233c9fd8bf32946303a05dc14509a603fc05d88990496005c2d0849b041a096c99a88d9050a0b9212dc4d305f1083605d814509a603fc5d48899002e092c2d0849b19ae55741d08a21266a3ccc0f340bb81762b5c05d825709a603fc15f8fe704a6135c57f8af515ee2bac3d880d92a121a0423c8149939e0eca05dc25709a60afc26b821d01762ea47f38253189a2fec62a8149294502ee12b814509a603ec15f82290866096c23c82711fce094c15384230aaa18dc6c384df041a3cc405d8acb06ea11345dd93270051108e632950918090a9e7f3825709a603fc15f822908661ee408d91e914ae127c798855709be18da138c2bf04ae051426b827107d615fc20691e9174213b44ef8bb3174a127c25987b102ee395a138c2bf045251042bf425b81fe0a9a12bc14509a603fc15f822909ae10cc12b825b089a09c2153c12509fe0a9a1d0ccd71132092c5c582a7a66a23640b48a2084e330545ff8c5f18a62ec457e83a104e2538c9d98aa484e34cd468a968108f2361c26f95091e6209f46628dd884b7095c11484d728821924a058c7517622bf40f18c7684af2ec415f8bff09a6317c32f838509ae31d463b82a70f5617e447f89192bd2319a0f1c3ad2b5d052641f88d72a01051626982bf09ae0be40f196bf075e051463b8bb518f6300c5808c63185a08743d8827101b2530c729414583c65afc1d784d305f203fc15f84d704b605142a3814904ae2ec427c82c38aae127a12bc7ab0bf2095c138c557027a108a0a4cbb3180231d45318c2a828b0afc26981e32d7e0ebc12d84d7028a2ecc63a87ad086d051615f84d303c65afc1d7825b082e10cc1388bb10292051410e8ac90886189c05142718f5610dc2fc825797fe30a412b93e684b7135c56b8aff15ee2bac5778de904af096c47e41e389a60be407f84d7058610540f18b0115ae2bfc57b8b030bf219f460f8afa83c7134c15f84d704ae078c63b8c7b043a110a0f1c25701fe134c17c82c3082a24f426b8649057e08a40f183af0afe0eb495a933509be56920f1c4d7165a0e5413881e309de14fe10e8bb089df135c21b8c7517fe515c614425ba7f621349ae425789ae192426982f901fe0afc12b8eb128162cb41d693c111a6233c48c889d09de0ebc12d84370c3e539439c8c2e89df5a0499a85f908f23184aee8c00886f4f0446a890111a624641d684d704b63b64a72877f054e30aa138c27108862ffc62f8c79185231dc5d880d90f46515a138c4d718f609c45d942c3893e134c17c82bf0afe13bc1f283950a9e0b0c21b44ef893e13bc5788b0307ee14fa2a7c57f05f2153c1ca82c316022bf410b82708587153c10882c28aff135c75884ec8587135c161827118ee110c63d427189ae09c463a8c5f18521954804427189ae09c2161c4d70586095a277c49f042216f426982f90a9e135c32480ff057e15fc27783ad0b6211441d785d90587502c9e0825b119e0ecc76c889d08f21b8416145d989ae13bc24f854f0c9217643e7827184e2110c3708c2a8bb310749718bd91b0e348a2dec49f09ae192426982f901fe0afc1f58447081214fc2bf84ef0b630eb499a968108f217e46308c0118fa263c63a457f84ae15fa29fc4d715fa2bd457f93b71605045e27f81170a7d13e68f48419028a0772276c4d715ae2ec45cf8e25176511de23b8447057e30640ee84d70ad62e845f98c1715da305432b85f9268a3e3a23bc899088e0edc782891d06d2019a237c657055d0a9e3d58946842b1dcc37c4105842a0a9c30a876c80a702142e484570c1606840cc80331d062f342338df70f4a21ec07593631b9a195c341890503e6041402984be884f23ec64e43b3884e128c255813521c5053e1ac8932826b109c2518135261213f42374135884e128c23784610c120ecc8b8832320b2360c0cb81d3258a505c39d88231042207c3fc88fb10ca23c409a86c5080e053c31a43b3884e128c237846109f24c0434b9059006e03fc99083b3258911d604b93be88df109c25184a72605118621384a3094e1184981446d82121a645874461884e12ac25191dd21c600748b8843d81fe0a7200ec427094612ac8718c5d084e128c25590e30d964b1421e846125520c4c984801d0e7641640618197006a05fc278930088c3012440292c5145649149848449040a49d2224c32102121a649a6443d894612ac07f90e2884f10f48788627084d10f607f80c325f612b4988843d09fa4c5a21ed2fb095a4c440e992d3032e3a948bf80430b920c8439d817f09e24c3a21cd3831162209448d443789ae569a208c92f1421039e10080e681fb1d7c07e43fb8b9256a21e9c5c32cc90d2e3cb834a814310344e9401d8c4e1a6a006c01d001900ae050802a873f116c38d404b89ae012a1c6d00521a90dee2df85e6869f1edc7c442e989ae012c9b2945b0c8909863b0875f22c5))) (q (ReplayFast.packedGroup 6 0xaa6370842f02a60424119804308ae216c42f8859109e24640f988e71d46539406a85dd0cf21814154866086bf05dc3a2892d199e24ac25f805103e50d6e5bb823e85d3210c11f42e58c12021ca0a88f71b710b8e13e8d32857f0424119801300ae4af2098c3bd018902ce3fd87e70262004c03480b2854f1774af240078466264c20f8699000e00d4364905b20a6416447d897f0c12404c2ce85e3046e400a14ac295035a06ac86b429590e64b82148c8f30d89075611381d484e32fe448f94e484d7171c2e692c684b706b40d490fc84af1cec2e389a2846b08342cb8544845306a401d81090d320efc6e3813883f725fc22492fc83c317340848699162906460c885d506720cfc52d84d70096282ca1f94910592019c00a8eb713d239a40d2c1dd28aa127a0c8ca5b29221754505804b09ae064419c833f03ba07eca1f8e6900ce00541ad419194b6524419c81e109ae175411a84d300ce50fc00a86470c323a4c193825b1416017401a862706820cfc17d838505923adc4f4826f1cd218541ac8ad107de135c56887a10c4e27b40d282291972330c0c842298952450a0a6c3e109cd05162ea81218c32324a088c5c104ad03e64f280f9039101761388049049a167c0a2833f00ba0d0470480a32d9246048b98457052a029402f918d0b820c9c8a3869904663f8c705833922ce0bec11482a71456030c060814d272244d4af1807f22460efc30985e304fa212c46f8add022220c40908290845300e42e093a310f6221443e9363269e08a43ef87c506b209ac891827d00aa2604699890b00f61bd4561426b846e09ac89a82a1077e02445324295828a0d0419f805d1c12028c138804900be46342e08fe30672459c193914727ba0d8c2cf9173230200e414a827d224608dc9c89135077e024430982a7274621ec9b1822905220d64150826a854f07242634295a2e617049c3917884e301740a2833f210a0d0402f918d0b823f8c19c832722e609c414a82992246178c13e82a70c46281443d8677269e3c3416542a784c2288a14ac33f028a01748b98fe300660d0402f918d064e451c19c916705f60a541ac82291d850a5602f91730066139c1dc9167228e44d41df805f10f6210c5c6918726c650cc8c0888510d210ec2008403032e06bc3928e47231509c619f814500ba0d0470480a28453210c9a7884505c6448c11b9134828b175452d8a0b064e0ce417484d705920784a48805d06820cfc02f82fb09a605143248eb707721c941b88e6903ba2b441f7822884b7516c75c818284af1cf408b4229a2763f6c8ad91650d32170c08b40c5942a4f7202ec341067e017c17d805d0e7608a412b80c5041b171c3649479126d031619f8327018a41e41a0805f00ba08344bf9076841b0c9c106833904c1095e12b820d00ba0d0419f805f06720c9c12d826199125b6487d425b92fe44b212bc33f064e44f2114c0c506820cfc02f805d0e76171c19385970d3241e4284863b11ea220c49b913c841b03141a0833f00be017439d85c70c4e0c9c510820d0b2e1a6431d9079228244f447a803f1106523a106c33f0c4e0314510834100be017439d85c705f61b24488890d110623c431d8609210224dc8b540c586c601241a0833f00be017439d85c7064e0bec10683b3091608cc34c8229012e28ac9ee80c509ae16840cb8acd077a4f342028bb7140e31f4431862b167508a634c873b0b8e0bec12b916b225a4d7c1df82290e8e23bc48482950c69095e251897f225d0836106836306820cfc02f805d0e76171c19382fb04e2095c130808f04b623d489e88831c1a3f5a130d127225e0984896427180920c9c9ee89e518b216846eb8acc84c31a6439d85c70f8e320a12dc73b0b8e182c04788ef04534d8c421822884af45148bf9133077e0f7a114c6991861083619c834106c60cfc02e86270ede017c39d84c718b1043602494b880bb0cfc19c805d021a07f61b1915e8237189471b8acc821b0d0419f805f06720c9c89d86990466182422d8fdb0b8e456c8b28f6709464ec45e68e8310f619dc39288190bea3ac202ec33f067201748ad407d88b201f202ec339067e41f408d912b1fb600cc1a0805f064e44ec34c82fb12f604341e383c5010a171c2588de11bca37dc07680eb010a171c25884570c1600cc34c823308ce3a0c1768bcd10f61cc40da865326c6200c6e693fb0fa22384a8a85e900ba0d7a08dc339067e41f47ed80330682017c193913b0d32171c17d82870236456c258897b021a08dc88e90fb2c56457c1508609010e07f40768e831a560bb20fecdd522c9046e19c833f077a456c086c339067e41f47ed80330682017c193913b0d3237846f282fb096225ec49b887b110a210c3f382e7001e04340fe81112a3e03ac0768810822f1b24a3c893481c73f8c81590711182416a05dc36f1595019e15f822909ae10cc07f80fb09a6051412b80670c4e538c3248a170f7202ec22381cb022e046c2218c1701c6247424f8f3903b9046e0a2806709ae19243dc80bb01fe111c08b94e3009a095c10b8477093d038e02584d70c92516c62a8c39182e2bfc2ab83f3123a04bc13040bb89ae019c324814529c6189c12b84d3057e046c8f493b3093e13b410b86370886155c62a406784ae051426980ff057e135c05d8451088e019c0718ad7043a2e7c2bf8bab1766) (q (ReplayFast.packedGroup 6 0x115c02e8007006a007408482331c1a21ec05190db00924b3c02b87bf00fe4f12051c34106720144964800725d2383443d845700ba00d400e810904660c9c0518057259d028e25f87bf2482021c13092d680a30bec19c805d003a001c071814d258a028c17d833900ba007400380510322038c0a68699021208cc193826b006a0bec07c8bf7257e116c30480870166034c40b40f984d600d495e845900ae178413096872471028e17d833900ba007400380e3029a4b140518339032209ac00e869905f61b24484888705f60ce402e801d000e0144071814d006a042407c92bf257a116402b8c81097e12f431c923881f30bec19c805d003a001c0c8826b01c6053434c823308b6182440c80d38bc24af2051c0e30e4a0ce417d805d003a001c0288191029a06ac961819701a60d0419f92c5014615b427881d10a2a4b0425e8cb51152222464092bc81c70144003801d0322017419c82fb258e230405292c71252115c78f8f2304d61a640848233032e068407180a9083a03e4392811a81f34b8c01a8e470ada4b3496e851500ae130c9c140e388ae1a6401a8109271a108443d888102c2210c47d823f2bfa1b243d1835e80a30ce40c880e321b23c7c791801d0d3201740038035021208cc17d92c704d6115c9738117126a230408a96a30f4621ec0cb816502c21bcc42183c7047e378c91f817706be01442ad93d90c1e177422a40e381c6065c2e3801d0d32001c02e833905f6053486980f90c160ce4962805d000e00d400e810904660d8c95f839f257a024451a414d8d3200d44bd80891e2a526c2788f0e81f3434c1e392388113171c34c8035029a2544b5187310e4e21ec044887c81c7171c071860b02e2007434c805d000e00d4084823306720bec06990d3258a01241b192bf08b602440cc9211057e244c40b93050bb64b0c9c880f88333116c048956c82e30074460805c81c7007402e88c100ba001c01a801d02120bec09c87f5108608fc1de833921a6031491c40818086115c34c81090962083449b842102461cc4393887b110208440cc884311f624cc11f95fd02a65444370885b10be216442781f311ce0d9c040860504bd001e00e819100ba0ce41a0800720e241340719019077e08fc424888312a2416a071c3390322001c826805d064e0d0419f80e3032e06a41e38fce821b12ac9d5400786820ce4003904f0b8e00746a5805d05f60e14820895110f62214440887d0ff623ec0b84007803a017417d81e10d32171c39d811b000e09c47e2400785f601740f0801d0d321cec08d8007032e043208dc043029904361e3901308920434829400783c2007402e88c10e76171c00e819100ba0ce419382fb12fe404c08d800683c3078402e801d02120d0417d83a1009241742e483c5032e06b483583c720360f2c70f887b10fe4d8c478966d04050f2e2519063013214b424c84d3017d0f1e024863c878b41742e4810905f60f8a1d0cfd1035241742e482e78962048a138c03b0352107a101c10d20c507861a083270b66017400e810903220bec2a581e10e764174021846907c621ec1fb8f0683c30d0419385b300ba007408482fb03c24174832804308d221ec43f8843114e23c41738cb5077e145480d8c831912418a0f0c341064e16cc00e805d05f625fc3648e7312220ef4441895120aa404c61e80c51f89074629d84d882ff14b4644401d864e0d040c8805d05f6080c00e9291205649dc14685c1126a21ec45388850ff6220447d81e1006a042ca9193892d521454590401d864e0d0414681d10e76080c0c8805d067e0bec13890291d9249d401a80a3003a42f42588234803b49d4146873b0b8e0124515922f0fb2007404c80bf032e13c40bf928684e30c9c1a0828d03a2080c0c8805d05f609c481083a101fe01248108043051a1cec2e38a2b201a1f642519023013202fc0cb84f102fe40921d0c73b1f7e25bc11a427180ba00d4138832706820a340e8873b0b8e017417d83a124e230f40bf8511216d0e86278820284e309c4154c19106820cfc153d63b014509c60e8832706820a3402e803505f6171c234887d0f8a1cec08b859110fe23c443d888720da1a5c2cb820304e217e43198509094613c493f8363217109c62ff867709b212f464084f124f50746101832706820a340c8805d06720cfc9349267203e3ab492e827103a2028c15385e124bd0a9e35d925d006a49a42e3846910f6115c2be92291456098411b841d24c24804304822f08a9074617d80350b8e11a444088fb1a1a0742138c3270672407c1a0828d032249a42e3926704060bec08b869703a1080e1938341051a064419c833f0ede0a9c934820324ca49742568270854f0c9c1a0828d03220a9c39e873b25190a9e193805d03220d0414682a7067e0aa49469277035a12bc250862106c64a0a154c2a9094e12b4292836324dd0aa693985092176128c1b19280854f0ce40c883410ede0c9c146833f054e4a3439d8270854f0c9c1a0828d067206443b7833f0e7a09c628284db19d633a4599850f19b90786278928883a313c493141718d32074439395fd0f46210c49986e1022a054c4608211047e05dc0f084570112412c154817107961ff4153857c8113230408a8211108608fc0bb89330d320424119804308ae0aa41e5860b1032014413885dd11c5014602880890f7d) (ReplayFast.packedGroup 6 0x3dbc1f08d7887f7172423443e187c239542bb857500ae11cc445889507f637247a983ef06c63e0a1fdc5770aea015c239888710f600cc7a983b58b920ed21f0cd7907c2206c4438f6f02f715dc2ba817a87df128c24643e19f5a164c6bc437386f20dcc07043df80ce26b21edcfb91fe212c47fc43d593060f5203ac085010e01d21eac8d9050a0f521ecc5671b4d0f56230943887a746fc25891c6879740c4b4a8fec878b011c0e7863c804719ecafd81630d32200c40c85df0045052e256814a8783061c20581d8843f087caa943a18efe2cda1cfc17f0e2a09821c8c06304510e0e64080571a010b3615c82cc86bf29141af805f06160a321afc30d12d50d6e0bb83c886ab04bc02842c9a13243cc8e940bb859202ea082c2c902090d461648eba86830b241c142598592096219fc2c907b1072e16481ca86730b242cc41c985920722058c2c901610c9e16483da86270b2488842ff85922cf217ec2c914e5070616481c085d30b244ec42e7859226d2172c2c91e610afe1648e9485530b2476d429385922c7208fc2c9023d09c61648e6e84d70b2430e42618592125a12fc2c91c29096e1648a0e847f0b2432042358592346a119c2c9162508a61648a3880c70b24031420d859227fa101c2c90d4507f616484e883f70b2438f41f385921c320f0c2c90d5d06d616486ac83470b242fd4199859216ba0c8c2c90af505fe164857882e30b4c35c812901d9059617f83172289058618c805e82bf099c163415784360e420a6c3070612017a098c32109621cec11a40ed86aa001c1a84051a2b601447ed408384ee5a52028c08322ce1724028907d0962119c43f88f1110a1f9c43d936d110e00e46f08de50262457c304808709f6321c1fd8c8309260bb4068865501da1e942a981790e0e06d44018809113a22f43e888e112023244a4c850b2c161a0a098c08322ce1724028907d0962119c43f88f1110a1f9c43d888726c604c4885803908f2053488e8237225637349d0820b011e033c32b95090f4a0abc8ae93fb190239620a6d1650106459c2e4805120fa12c4233887b269e04c40ab910a80a304c4885808322ce0534098910b0106459c2e4887d0f8a01420abc945108a452c1ac8007076d01468b28c5d01a6017c8a5805122b905369d881fc8263459411e8d690106459c2c98e7922b9020e7ed8083038a41f2041d16522b6170c22b81312216175401980a50c4e37846f2868d0242457c6638087274621ec442887d110e4d3c9b687df0f8a045c08882a12296242c142911d056244ac1188ac522ba015c1e9858f2c1634ec3e184c10f7e1b7c0ab8082827312bcb4a4131a2ca0a0c72d408384321eac43d88872c16320461395b50106241208dc1091d81039e16482b107aa0b1c225844d01ce3cc208bc2c700ce0b2a08ac31105fa0c4c8834111800e538a07cc3a527f1038e09a91f081a7001c12440c58cd23c8205fc3b3260d02ce37b805e812b1b8437d405d8b8653a2028c6f7050a1f0a013c45d021636ea00ec3bb000f007404a805100ba001c01a82fb004e02cc2e3873b0a22107a059c0270092025400e819100ba0d042a580b3017e01fc062823f10921fe460e40c5803a025434c805100ba0bec08d83f7118102fe04a805d00a2001c01a801d021208cc0c880bf018a210c11f83bf02624932062c87b12a102fe22b80571bbd02ce02e8095003a009c05f823f10860644028800705f602ca05fc051003a06441de83bf018a491a059c049006a04243fa8139032e0f1c92394b903f5009e00e80950d32014402e8007006a0424119819106820bec2a58027016606a405f9307045204e492387f5110e4bd422c80570bc232046dd8819097a122431c92fc817f02cc0d4810907c502ce34c8035021243fc872811107c611a408d81a310f61cd449682e8804f014404a873b03220d042a5801d00ba0bec01382710e761a6408d90e2804f014404a873b03220d042a5801d0d32017417d80270166046c4bf90aa81671cec138402783220d042a580b305f6017404a80510e7600740d4835b077a264c34c8007006a04241198339064e098411b962b0542009c02a85e304fa351c4d5882902ce237403f9234804f009c17292188167014404a81910682152c00e805d000e0cfc17d83850e761a6401a81090466107c23686c9022e0a4c0b08909121a36846ce884311e224cc11f83c10166437c0bf90dd08b6182431a88190cf6194c2ef85e3190902ce453869904661174a9195ed0a2a322486e86090c6a206433d86530bc61baa04ac09503220d0405f930b00ba014488181a9003a042417d80b2817f0d0404a81910a22017400e810905f64c2c059c54b07c5025604a8363064e0ce404a826100a20174003801d03220d0419f82fb0a9602cc05f90b1220243b41df860b0bc258e427890f6817f00d408481a905ce08cc92492f7077e182c0428c8d08b2015cab340958552014402e800703220ce41938341067e0e1405f876f0166012451580c101860254af18f4318d629040398d5e817f0aa405f804914564f742cf82c901820724049939103760ebc50940bf83220d04154800703ce3cf2059c25b02e5028e256815e80a3014419c834103224bac96485c900ba007408482fb014612c425190db25ae012404c80ff017e065c1f140a380a20ce41a092e92592))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac11d8dca82b7028420986ab08360bdc179815b08321b440fd837701c20b420fdc6ab047607c41c082ad0599028636880a080430ddc2f7826f004207ea050c41f0f6e15ac28980a12a665872050c56b083e1edc28988611ea21aac11d9535020a028421783bb02bd10be195815f82be0e0220fc56b05a2028635582270f72114c050832b2a6e0bda011c0230ec21d7c28081dc804703fc011418d9d6e063416340238d1a1d843a982d1044e296c22940038006008a044c0030111014e00180528103000c040441d800654ea202c00329791006001937087df000c3e843e18006203a1c1c00311f10d9e00188e4841b000c47041f18eae1d2c0bf41e59f56131c18e816c83af106c1ab406380c609ba0c6c339077105ee3d68a53043a5734370839902a61eb43ff884f123256b41b38b4514dd016e3c784d72cde030c2cf8f270c2e0834331968913160af402389da8067072c48e400380063cb40018f6300b600cc0bd8e3280b7000c6ab40338066317402d417b8b8632ba0bac41d1109000e00181751e76016c019817b1ee6075c0c68c5d1c7d075e02d80ff014a3e4c6c1868d03c9063625183ef112638620bdc00302ea358400181751e76016c1b18e3f083e05ea0bac4f30065000e001803308025abc45488890705000e001887b110e229cb57818c800715cc2ba817509ca138c001858d08d105d6454888902ea06360bd83e11a5d05d6454888902f605d46b6405b83e2063402d843309ae15c421c418d880a00cc0eb818d085d10e67c38c52886715d42b881f1086610bc66c443387c207c40ee80330ae615c42e987610c96185c30c94e119be075e0eb805b094a12bc7bb442f83ae016c25884af1f3d10062808dea83af016c2ba857103ae2e3c67684d319b202b455c41d783ae15cc2ba857119ea33b42b484d119b233e432496d519ed075e2008f410a8e07741f5805b0f0215cc2ba857119ea336467681890966134426981d719ee2ae411395191991100679680331e8e11c444888251aa2164ca038e2c87c31404019438388e205ec6b6405b8066016c2808d7e80b700cc02d887b114e5abc2798db080b7368402181f11b6e2c5c6e1805b1b5600cc2e9812083e313f4019405b8066016c27e8db680b700cc6d0804300b6370c2e9868d192a3634b68889711962b5421741758866399a019c455087207c40ba83e10066173401c840108860a74230846d07065b347be84a12746116c44288250b9d11b60f8803308aa00e420084390886011c0ba8f9f00b65b247bb445b87c217349d18881119605d42b985710706157477b873d0dde3c8a221c1f10066115401c83e108b6110c0ba83e11ebe0e0c7b4446182ea0f8472283831c9d116e0ba83e11c020e0c7054033887207c4019817507c215cc2b88da11e9a3d0439c845b118e35ac2b0445b910e11540bd8f2c88ab35440f88d6702ea0f8422a804308b5115622a843908c2011469a829d1a5d11860ba83e108b70e0c6b9445587c207c401981751b8636dc2568cf30802010cb624439887203fc0198d28887307c4019843908a90e0e2e68382887300e421c445581fe3682221c17b276a254221cc0ff08030f842e6803302ea370c6db8383895a121cb5941f182ea07c47a6838307c210040e98f030e7615cc2b88c6d0ad231e2200c40103e20e0c27f8deb07c20124716857309e210e479d440183e20e0c27f8deb02ea3d341f0857309e23cec9c188ab114e22544848e7b1e0611d474796d129723cd20f8c4ff03e10ba61748d8283e30f84200949b08860f84200949b03e213c46fc41f192a221ec278888703e1110e2788f5a880300e40218d2e870700cc6d084ff1afe00cc02183e11b4a5b1c6de405b87de224ca47403382ea0f842ba84011e9a3cb42a58f471aa211c402d88911dbe20dc41285931c5a001c019827d1cd608dc4df8da91d1d00ce2ba805b1dbe11c444888250b2638b49ac8deb000e221c47480330aee0e0cb3280e90cee069c781832117411006221840107c200fc0ba84552d8e3da222ac5cd091e00fc25883b510f6220444388cb08e23d5c22a96b31ebd11562b985710a5a337a221c175080a12c47d344058aea15c466c440187c200fca4d81751f260ed443d88871eb607c62388f8c82eb0f840ba84550b9a07c4200803f091e1014a4d8f730c32191c7c685d51c7e3d6c23888870f9110066d8949b007234a20f8c3e102ea11540f885cd0aea116c52d8d951b7a369402d8d2883e30f8422a85cd03e2101432487250886100422dc4d319d910062ba8a5b080214b47cd8f5f1ace016c77641f18d1a0f8422a85cd091e00fc324872508863ddc3b28f0909ce21ec4429363104a204c71c85d50c8e32543018e97191a07c41df849f1d7a06a46f9445587c215dc2ba85711e8e3cb46a885c100b63b7c52d84d302222fa41418e2c88931a3464a44438ae615c4b6b84af234510de2e684e727aa21f42c888ea88674ed4238417581fe05d2217c5730ae212842ae41f18ae615c46c541758d1a05d405286271b06079632487810ae607940f887790ae251c467d87f3157905d63468dd10c92030c0ba82d0883f221c43d95b887c335e47b78fad07c239542c48470883b20942c944058aee15c42688c5e87c315c462983e11f6617540908f83292237242528f52880315cc2b88c6c87c3) (ReplayFast.packedGroup 6 0x439c146805f02d251da0d9c97d26de59920bacfc51f6e3f447df86f70db22ed20b7c2db21d503061248ee508aa524426b80490182024c04c8ee5131a3d641248007015e0a7462e93dd0376167c13781b3082605d407683750392373c0b78a4b1e920fec5bd8ab482eb104c124800709ae0a747728c5d131a4f742cf80490182024c0578f59037609bc0d985a30b421a3c344809905f619dc1f581d302ea373c1b983fb02fe1c8c8488c0709b62964039903d206240e4202903e882709240038ee5015e26b2202cecf179e165c4bd42e7814a0b9a010c787004102ee0ff80ba80fb08bc03e429f84d60a7a0adc41308090116011815a806f011401b446d868a0d1c02f43b5844e16aa0dac7b90b6902c60da80b0809f1d8402742f196360c4a0c1c4a31c05041e083818283270bc41bb819286070c0c18d91068603017c146830106bd0d461a880ec824325b409083b52139118e13c8a8c88bf09e453e445b9c76241a224c7150aca253a21fc7a72c9d10ae224953c883b507c3664405a79a135c0ad8d5887f72cbc5918b3123ce53421f6c31b063244521e8c29302490f3e1b781ee876b0c0c8454105820a0d4c9ad8ff0870f19a433286671ba659ca1bdcbe1165e0e9c66041238212048a044c30f01110d9e097849e85cf04a42a381ab02e50b8e0289255062e0c048d742a586321bdca7b41f9a88207e415282cb00c2174c32386730c32423a152c06709b10a3e11e8d3e84f302b424f423581fe0002119c2791fd904d609a918c84170114870419f808601049c0419382fe0f440f9403385f600cc18a4175846a071c1734139863a0c7c02f41218632064a087c03b006a3f0a075c6491e72298205ac0cf01ea5294aee407581fe27ca001d14d016a41ec00191571d9e3f648aa80eb024245442528e0d10f622149b687e7021e44247709129158a01d425e84d8821f3f6405a907b02424544252810e8243170c05a907b0006455c7ec8935110a20940a29109050639c2075c0030d1a455a05ac003038a455a001c5c9000641ec7ec8ecf22aa0fec442887f104a23c43949109016a026407591510cee56a2075cecf07f621ec9b6800320f601fc04c809722a21e6c2518491097a28fa05ac00305aa41ea001d15501d612c401f85c908ae02d42a38ddb1fb238340ba887b110a21fc02f9363269e1f9c41288f10b2644240908237225208c430580850d520a3c2db820b011e084c00140eb9fb203ac88484b1021e4552075c4b10c4e0e1a05ac2331fb203ac8ab80b520f6453401f813922aa0ed443d934f22a6148c02f8dbf225208dc090d11b01c20f0448540eba2aa04e42ea812122a23f6431380b520f6453401f9153095e376cb4588850fce067c02f80eb223608dc29191290e5a452a075c0872d1622143f3890310f64db49a785c3007e12bc2f1827d00aa0b8ca1588451a8e18b422f87ab01d6054c3708657083a35bc3088492833f02d483d81390baa04848a88087229a454c7ec968b110a1f9c481887b269e170c2578ddb054a446c13e942b108a57540758153033e0bb2152c0b520f63f648a691532d1622143f3887b0b8604e42ea812122a200fc2578457046e538c89482310c261cb48a5832d229e44e42f09520846702d40eb41399fb2442405a907b22a645548a682830271075e1fc8172823b4e841f68dcc816b45348a980b522ae12b408e91091c3222144128fd90b26455208ec0b522a645347ec91571d9e0fec44088fb110a1f7c43d888722aa12b41b191510c120a94119837b0cf219ec2e48ddb0492317417d805f12f65aa421b914f0b221b7434a96011a7610ac1b340b58d1a262432491551fb2453407f94911b0602d4b3791090046531c0eb82f706be0472152d14d22a612b42e4824918ba0bec02f873908c60a942fc94ba84671ce439f805f2bfe452a0cfc19f080905d68a68523221205d48ab82330cb222ea119c7610d0e1a2c32c823282eb00e40ba83fa870f4534767915707f621fc478888111f6452c1c3824918ba0bec12b805e870f4534767915707f621ec9a7887f0b923f6483d80b7225208dc88d80e1070e0f061508116870f242c8aa437d844e0f020afcd0f079e0e42082c03f007201147dc40b98d320c3cb5140a1814205847a240a19fda36647e9405b870a47a421f856b08b602e400d8387070a47a41a482c705a21edc334817f0e22016cb4e80a10da60df4133810480b70d243db866902fe47a431f815f04ce016c99e4349aa6a008c1a444618e921d540bf40b98ad602e44a0845b870a47a41ce40b9870a47a41c38023017210fe20d839c817315ac8f48349005e005400f8f25087d00be1129537020e02e401781dc870f0e148f484dd070d115620d856b0d1a54ca224c02300c1110e27e853a881b01cca93421f8f5e034410f40b5809602d434684490ba6018205ac68d009658249d986490c36289c4bc844b089a146402582cb056a47a420684170e9e158c87d8543002e07f40c8850480eb03a403a80b484d309a44524433a7fa1502148c73b052218d2217c7af043d107e5c3901687d31a240bf43818b4e46fa0bdca8d14fe05ec54542f39042165c3e54037806e5a820b0c31702c10b363d68073075a0fa2156cf0b05950966195833f196508ee9cc899683f716b4136415b8142106c20987570e9610640ad825905a2)) (q (ReplayFast.packedGroup 6 0x7ae01b8246838701cc5d441bb9d562e820cfc19f0376017c18f8fd283770c741908ffa833f014439783231fdd066e312866c83330f4c846418d8c6215544b941818a06000a0b7c5cb1a4d05760cf910c82af54d40cc41558a0640e2088c19b201d040e1d7835081fb1e9c2aa8a488047192401180c281f306cc51e405d8bc6017206ec369145d0356227822a8193113c0f740a987fe0d5204dc3d52669013e22781ca8097553c07a402f94b600b601684d70c9203f407f84d300ce00bc02d82251c5e10944fb804f03b500be07f89ad09ae134c324802d01fa38bc24f842513ee1b3c02784f507f100b603384d3005a39dc05483bb013603b427a80ff005e0e1436784d7000a357c17c89af0bf20cda017ce77009600bc1dd80db09ae1d640c6402f877639dc26b874d0e2a1e143c7802f02220e1417d80ff09a6098406380051abe070c74540a99cee012c26b875b0e9e013c0fa81ff040226241dc82c709ae0ce475b80db27c900be73b8067005e106c1dd402f805a39dc03382c701ba089402584d701fe03f40178a9f069205741dc402d80ce0eec36a8e7680270de41c840119f760a0413f8fcc800b2bfc00282a918f5001657f80c918aa31a44fc89f518ea001463e8c7b0422563446987ff29ce234444d88cf117a246445a8a3b025604b43d385570dbe1fc435d86bd2b7a541caf480570bc2004433888b1115a004c440859d015211a424184b68023537c4aa84810e31001607c8c1718ea032462a855704ce31a457f821102aa27e44fa8725089231bc0bc8c7b137a1b7c0b792251696001476c88cf025a04ac3ff88b50b822274a73950702061b2402b802d121211ec5ba80d5002103e663a80c918aa155c6348aff02aa04bc5a540c998f6127c63a8c6918aa2bfc0aa821d0f5a032463e805b01f230ac0ab8c470f7221d420c86fd18de305c2a48b4b02de04a419086b90ad610aca9e809b1b89055e0648c7d00b6315457f8c692c0613844388549116a31bc0dd95bc81f32bfc07c8c470716580c43887ff109e24640ab40f9819231f402d87ad15fe087462a8c6902aa21d420c8c6f0a922d2c0b7829102521ae4169830f01da305a064c7ad15fe08746348c5502aa07ac2aa88d311b6246443b80f92c06305c6238415019230ac1cc8291169605c40b740c995fe31540f588db10ee580c6238c690f5a234c48c80f9182e233c45e8555043a05541f286fd18721e2421682c318de2534387818118c211e406483ee858731a457f87ad18aa07ac469891901f2305c46d88772c06311c37e8785116a56f426d83d885530eb45d9429986fa06cc5fe4267988e099c2704297a8e63fa20abc3ab02a613541c981572b622674689400590e2234cb018005188e11246374291aaca21549124267988e2bfc1d58c7a83930ffc0e4425588be3032101c35f06020c6418141fb9faa401a0f6c2a903f507664df80e083a70ea42fc8517088a1dfc52a40f38a8e03cc0b381d3083247a40e68baf0a922ec20e9c0f302ce016c6af415d858e05741328eb7068247fc4dc416782ce2eda0e6c227031225240d981d882cf15545d840f385862ec2074c0e91762151c0798ba72896159477540f381d215940798a6f093e2ec45db816717420ffc5d481c98f4e0954acb4167893e2ec45db958d11aa193446893f511a6213c3d380f314de03a44d58ba901be565c4b48fe903d207b406680cf019601c45d2964908120f94b6c8ba305a62b5c0b4812b06ca0d84374816681e703a424f8bb1042e135c5d985651d5e2eda074cbb10a8e03a45378067174e26b427040e981d2127c5d880df01e61eb45da41bd819e06f2079cbb117522ebc10b89a71356151c2c188d50c9a03cc0789551019a033c065807117562e7c0e484790ee1072610b858311a2226c46788bd02f24dcc29384b70972042c2e48dde837b0b045cf41bb89b6389a0bacfa302e906ce0008147039a073c0de802f0406057403383b082eb3f2c538906882df56aca2c92248237041c02f805106124512083c10724ce0c841464107860e154200ac0150daa0054392800701c20a6417d80c10cee041c3b786a503a6046c1428bb50dee0b7451290b10c1616940f384d11b0d046e7e78fd11f7a1bdc148410781820d141968175065a0bec36b90e708da046c1464015818219dc00a83450a460cb42a58175050a2ed437b816f036611b200ac107000e03841608bdf07ca03043dd829908a607dc0dd854b03a60724268824d002a005c1368e070b52145424d82668393030400380e1020e1eec160845303ee06ec0e98bdf05320f940fa81c906ee1a240bf854b0b420a5c00f84d10936508428a826784ce3f3c7e88fbd1f8e236439d896084cf030414286d703ce2ea20e9c9b703a63f0a0e4c0c101da2efc27a829709a213fc00f8a4d072d06ee5ef80072c5e0cd400a837f0f1e07ea083c00701c20a6417d80c1058e0a840dd81c90bae0cd4a0382db050a041c02890d3023642d2083cf7b020e099c49842db9f8a3f3c7e18fbd1f7e3edc2e1860b077e0424051828b1f9620cc27b8847098a3f220e4c0c1000e06ec070829905f619dc0e486f70dae3f3c7e18fbd0523182c14841d3850a2ed20e4c67721ce3f4488190db216200e4142860b174e2edc5e68f7b07fa079c2688ce1093d06ee17d83450a460cb42a581750dae) (q (ReplayFast.packedGroup 6 0xc494e8055010e0144962802d017a4ba2016c031253a4b1401792e7005a12b40e7402d80ce00c494e8055010e01440698077005a4b1203bc07700624a7402a80d323a6019c0438051008200bc97392c500fa11ac91e87671bf65a5427993e305f6328486a95cb0d56336a03bc031253a01540698067010e014497480772589021e0d9860080ab4b14018929d005e4b9c1d9805500fb00c494e80d323a6019c7ac804700a201dc07b92e880ab00c494e80d323a600c494e802f25ce0ecc03e805100aa010c969923d0122478c974846b1bf6086c6f8887b09ee0c2c3d2936326da4b6c17789271cc2148428f83c910ba4f9a03ec031253a019c0d9829d1a1616548e94055a5c248f4018929d005e4b9c1d992d31e32010c235887b10fe4db44788ac51cc2147428d9363012217243048df119060bbc49386550e6e03649a98401120a23f445193fb10ae51ec15795c70d3a01f2018d2c501120154052803118ba4ba202ac0870112015401ac05109fa13c4974803525b500b603b802c8113015402891d3062e02246fd92c481130224962805500a212c425683b321ae4b8404c82d523a613c496d813b20950226973868d00ce03ac011808780aa014403fc29502e5019603291d280ab0e1403f92e700aa34e496291d309fe019629992e080ab019c14e90d700fe4b9c96284b109ea4b6c49b887b10fe4d8c42188f1280e4ba402a8067053a435c03f92e706660474933923d00ca08dc909407f870a157c34686272096019c8e98d39000a4b142e8867f25960b44482805703f2235c9e596951762059ca4a4077a3c6474a01ac035209501562e692c4806b4b14018803500ee4b1425884a525ce05149694035a58a00d4085845d02d24a740178007020e4b9c49b887b114e4e0c28a8089076e0eec933836d08a21434909822f00aa1efc03f808705264b4a083c031258901de08592c5040a4a749c6887b110a1f7c3fd803508ba1ae42108133020e1434909822f00aa1efc03b80a70372435a102c1690c8500b627e92e880471a34016802300c1025e1588159012d03de01792e700ce263411e92c501ee435429981cf89fa4b8205ec0310f32474a018d0d7006252441b183b325cd00c603390d7053a01440218049271a21ec442936d0ff652441b1803125ce4b4c96d81b9001e5a7c28a8d8300a2065c4668e9f24cd003e007807f275202f20dcc6b9037100c603390d7053a01449c6888111f621ec2e686b929224b9c01896a903730c6c0838205253900c643f88f1110a1fec86b80670e724b840dc8f591456360c1e2803123a6065ca3e805083731ce439387310d2e173422b923d0462182c40c93a10d2e173422b88a70ca6435c9708f1926a6100448286e710164f1c0dc8051039e127a10dc23b08d5074e6228a8b127e317a0b7d3a502de20842cb84268233042c08c83e2813f02ec04f81ee822b0b8c08a8003063a0c1c8d6418fa36e074c845868d0c92063c01791ad00b6127c10d828d044b1bdc62b421b8ebe1d848da81af235d063e0c7908b03a7019c346802f235a192402d80c2831f019c34691b1095e03ac8da416f8e7605ba09fc03f1d4104060c78d1881ff20d46c840fb95d204fc1e8406787be040441e83df00ce314a06dd3590a09019e03381d301b600b407d80ff077613fc3b78ae91a2903fe13f80fb005a036c112800301fe34542b58c1506ce2bf20e9c2db0d720a6c08087b315fa31dc10d81d317610a6e1ef827f907a04060338c4500ce2bcc26b8005043a019c62484d318820f745d340fb81f6040403380db05d5040607d8067188503ee03380db01f60f7c29a40fb80ce036c1ce822500ce00b407d810125763bfc35f89ae81f7135c002806701f6089401680db207a03fcb408301050655740cc422581b60aa2080c4d7000a019c07dc6311dfd00e601c846881b7089436a80db02020cec07d4101854e03ee11280db082e00b426980ff05b9036e07f80db060600bc00384d305360ebc17c827f026d036e1128303005e1dbc2f880db09a618e426f839f05361ee411280db09ae03ec08083cf1d6d0c2649b84671f810c0e07f84d3044a00b4b5f82dd89ae00144d6813705ba0be2112c4d7000a0c0c11284d709a6502c0338b671762311457e8c5f074e551a181c225093e0c0c5db830900ce312a184cb03074e13842ab8c588607089424f958d11b621dc71a8067187e127cac688db10ee38d410b84d7000a16ec32a84d318810b6e26b8004844b0894181805b05b6135c7584225861e0cd410e80ff0606016c16d822506120c9a19ac30f01fe0c0c02d82db044a0c2403384d7000a3dec5ea8bef0436116c079837a864f019c26b80051ef65a44a668bdb0efa365c5e8430f85b62b5a184c40f030e5692181c2db0603019c6af42db805a03fc03382db07be135c0028c4305bb3fdc4d74111a07a40c40888fc085b703fc0a382db054f00bc15342db867a13f454f42d3a08241b482742c3a3da425c25891da8553019c1dd429b80ce0ee2148d47b0b72528a13fc9cf049f0ecca1c4097812e093a133c451089e0c9c15983af067d093e75982c7053611440bf422b86d2113c2288a2e84230214ab38dcc81030c3c0404201896239420ffcd15084a07fc34681450c922a94b0480f323d2037c86541ff805a34520fac5c50b36093a008c0111e21) (ReplayFast.packedGroup 6 0x144173904909fa012c17d80011f8600c402882e7209240bc01685c3209e1bdc02a904d126e220447d807e80ab36bc39282d2809700047e1803100a20b9c824902f00ce012c826868d1e7236bc827856b06360952025c0011f8600c402882e72092008c7f7802d0b8624dc44088fb2aba40bc016904f0dee0c6c03f4031a05e008c7f780011f8600b4a03904f0dee00c48268937110221fc47d88f109fe412403686c08063008c2af8fee804708f40008fc3004634e486a802f209a00c411e8d39005e413402a90d500023f0c01680670cee010480882b1059e08ac80f830d0616413c28080508047000401680891046220c7e18023163e4122011c0011f8600fc01180592099008e016802f205e13f482782a5208500060258067000219dc00984d1018601540258fef0046413c191831900a206cc817402385f6008c82682df27de41140c190408003019c000804b1fde014403784fd209e0c8c02a406fa082019c4c680c3004641340258fef005a4124256806f010640bc80082d1059627a426c8451039a0bf43b8404b8096021c1b1904509464102043d041005a16fc069902f00ce030c0cb8087044a413a043c067053a01440248ecd04a20bec091901e8097524482640418b7e182c11885f50082027c82040418cf619e42df80a50c16352402086990d3a1a84827820d124a012ca038051021e0424043904109623a0c45b8742810f0b643e09040809719e46a480410d4219ec34e838310823fbc13b80872081010634880670cee407c0258d3921aa0104165836905f60adc17a82d08097407c2df8085014a182c058850d20824004080803f126e3a0c176813f10f61c1410993631b9a585c151804b06b502c62df80850c1640bc13d9041096200fc04389371d060bb441d887b10b24d8c7259616813f115c6904087896216fc33c8937027e17a430340559fde00b42e28e172081010601685f9183234e40168d3d21aa3fbc2e28677005e413433c867b0bea17e408b82a100ce00bc82686770162027c7e190110c16352402a83b906b20da480f80b500821a8434e820c80832b8c822808700a201040848dc1048d02d603387e910da03c47088aaa80ab08b403383af151a28046168b0101e2054c3f687e90ffe213c02a816b102e010472e40b18122306204fd6cf202102461588159059e0ebc2278451057617b404f40898b8a164c7388fc280ff3434278904680df014418b828f04ba4102034c68d06ba011400986d50be202447cc89ad008b011436a806900de0114009850109fa35540eb406f808a01a420b876300261a3428091e9093e35540148d15000604bc57a4069808a01a458084d714a60e1435c8afd04423e7457c406981620edc1ac804515921edc34684d105820e1435c801309ae01a40378a8d14f62a1c5458a852782187c46793fb294609f413b83da80df0e1410c807314ea01bc03e8bff18be314c05a847911b101be3f4889d18c6300c62b8e5f18e21c542b284470ed901a626b8bb5173e2eac4f7865f09ae29bc10c89ab134e01fc5d88ba900de01a43d693c101e656242648089119d02c636a804481370864039809b14ea318c6018c2d177a1fa204dc21900e601f453a8c2902fa4d0c3f640918f6e13441cf404581221a3420b8b6905821a9464b87130f6e0d7402280ed03461dbc009872509ae19dc04d844f000e0ebc081822b076a41cca378207093e03a4aa590d517e2259417f913f029206c204dc68d0122105c3b787b70cd6151c1608b690026135ca20820f09a20d3c4358a890136315c1cb8af518a601cc03e4091808a0b043468b690122112c111841909a21a343db894309ae1a2405880e10a0a1d440f6409185821a345b486a50e2214ec0ec8acf005101163468045082e3dfa022c68d19ae0b043db894309fe51443b78223083203ec06386371751004e00984d72631004e34680131b0a055c38a93e3008a3b948f4805b1b9e310a022c4d70186004c0d989db0d1a1dbc1558d850e2a055c9f18717008a1b5434682c109ae034c1c286b9099e2a2401481e518ae314c21a8c4e808b1a34009876f1b0a1c5c0ab8acd09ae011400d82c72a6610741db401389ae030c009841b08320eea009c3eb0f6e135c3468eef01860304b37815b058a071c0df841b083219a407081f3056e09c400993bd0406024464c8b7d1d3a0e6c6e740138e96004c0f840918d1a4ef4389871527c61dc2044c47f08624fec45994a30b72098c4ad95bd10560fbc08987cc80ff086407a87ed0fd21ffc9fd889d29ce0a4203ec239278101de03382d080cb1d8430c80c315ce048202ac1530dca08343508364806b5a548e24031806200d42588c54806b12c401f868f0d1200b482189c3179a34e4304860b208a404487d8c89056205640ef4031896200b42df8e0d0d5221ec442887f110e20944788593234e473464084bd0c7204348e7402d806a00c494e802f25ce00b48e992c500b2412c25880671dfa2bd201ac05525c213fc01a4053810a12c42e4805305d90156018929d00ca001c02a8cd700a1019602a805100ee4b140168031253a00bc97391d30a8e019486a807d247a24dc43f88f1096237ec158806702960c3433b926704560b3a03ec05500a200b4018929d005e4b9c9628dbf00ef140497440558a8e04a4028802d014a01fa016d0d700ce)))) (q (q (ReplayFast.packedGroup 6 0x13441c280130d1a578c717805900c6030a02ccd83014a016404c84f3086501660b68fb100b23bfc4d780d1085e03f4622406d807a01741c28d5e80c70adc174405d807a02446c1805d0886073202ecd83007a02f406082c10f760244009868d08860a64703805d028249b4559405d802602f43dd82c11b0600f422182991c0e03045a48013014a2ec404f81bd064a532a02cc08900da0fc403f404780020a0c016403d9b060304009868f0d12038405e8d45007a0b04b3c8e9904da08d40c98bbb040600a201ec0e109a21a3c6c180c1058e0adc02c89ad001200f464593ef008e09ac1bc837704e204541a6810e80b302f426880e10d1e08a464c8931007b13440528009007a30fc41e8ce700ba087c66a403d81821a341c0803d0506357a02bc5c51f9643a4283872a807f2bdca848aea807b399405f83b301c64c3495c931500ae1284170931d09fe04d2007c32300050026818800900c240f2004c03d001e00fc3068009000100fe01e80591fd900f611a800e8013189c582803d1fda0f2c0048fe6807b17243138b05061221fc478800f280e40fc44088fb1142095a007c03f001e00f401f806309460d8c81a403d846e00f2007c03f0006020481f800f1f82148c000955d0c9e13f4ab14081807e000c8188d43010a00040478fc1007a0a1c040901d065a0f34125408fa062018c25686cb2071021600190310262003c7e04063801e00fc02480032062021481f938d10f6220443f884311f623c40478001271e030412680770492167c225832d00c6053c80e408f8642095a042cc5d007f3fb4818803f00b33f040048fe700b100fe7f690311d9e000c2e4800f007e40e42568b170d4e21fc17d831d061623c4000901d01ce403c9d08677022e01dc15b80650896047a01fcfed206213f43cc903e801f003c7f38fed206200fc27e8533207100fe11a903f1fda2744001400f9ffe40ec2f1822f2062172422b843d009209249ee836300063b3c62e82fb0b4640d481f84a30c12523c43d888526da20643fd86990d2e003c80e90372d3e049c28a84f12b0100f601f90311f82403c305803d207602142e48627160a24dc4ba87c10222080443d887f0cf606a40d081ab26c623c46e6808f019e1c243f5403f807a40fc8188627160a000ca038fed00121d04b4a403d807a403c8188fc11b7e021401f85c90c4e2c1449b87c10222080443d887f02ee4d8c05b8dcd019e2d0201ecfc1201e182c3138b0520624e344ba887b0cee4d8c1e08dcc8013189c5828fc102ae19dc1299031007e172481d93a31bf621ec4429363110e1f9c01e900f01ce40cc000831f063a40fc001815505da002449084bd00a905560d78154807b373401e85b7019e11bc10985fc82af189c5828fc12062055c7f688af201e039c000815b117e4e7c81c903f1bf60c740c0415ba06223d44418e1882af40c401f82370d6e403a0a9cc5318b2012c4ee8fa1186505460ba828503fd052e141921a82935b6c0f74121885254043bf8850814f1564a4a88d1121e4fd4467885711b61e9c2168f651c9605dc0db87091976029c3a1869902a204841f780cd042105163498f1c80431e5c01040bb83ee02ea09fc0612a7904ee0c791b88103171c040410d803a275a083c3f70add03ee14082a481d7172ca4982f329b5031e34783e8811b085c109808680cb113415c8192806b00d495440619b5e041c6d7868d00c20434346806100ca36bc04680c680cb1a3407580611b5e04ec09f81c5005e01dc406841700ca042c08080df07463f9c5528021016208ca032cdaf0d1a01dc20b8117027604fc0e2802f002201543b880fb004201945d0413f8d1a097c12d806082771a3406281168217042c62b41078ec21a34017810700ed04ce9b981e92995048e2238000812b4f044698919109e1eb41cc8153291a02540b895d0816702cc00141218862033c1f040b195ea070c0254037841600dc0ae40918162201c29d406780ce024208ec06702f501960338064801f019c007411380ce074a087c0670375035603380d4821b019c4d9410b80ce118a083c06703f10406033825481d7019c07540fb80ce0ab207bc0670871037e03380de818b019c06240db80ce074200dc01b03150366033908e801b019c00640c780ce5822030c06700c1030e03381c0817b019c4c640b980ce290205ac0672da502c603381a6813f019c537408980ce2a3a043c0671515020e0338a5280ff019c541406f80ce2a32036c067150101760338ab080ab019c26c404b80ce2a12020c567039900c698a828320c1008e6b88c7680034104025904f00da01440008fc3006200bc826893710fe23c425880231fde001c1c2802d0b86352402093a120220204aad901f11320ad400c834b04ce0072020c6770062008c7f7804b209e01b4028805500023f0c017904d0962001c01f802d00ce02e480f850d2002017402090112ab60b4415982b5089e114419f82f080db00c401193591fdd01560008fc3006200bc826893710f6229c44184b1007e115c016805509fe13f42788051209e411c9c186970a2a01b480886b70be615f2036c031005e41341c280231fde00b42e1845700023f0c6a482870102407c2869001045e178c40a86091912411202ac00100aa13d40d240558062008c7f780db009700c40118ac91fdd00c60008fc30062) (q (ReplayFast.packedGroup 6 0x1c424f807d174a2ed402a83af00520fd4536405580e200e4022853f016e127c01f8bb500fa2e94384842d000a5254468889b119e22f446989190f4a00f45d686df0a1e257410680290caa051c5d5877108f201545d484b50e1e12e407f89730156046435c80b280fb089c0c3807500fa13fc0ed40b7807a2eda038c03d176e2ea4002809f00e22ec201ec045007a037c05b802900722ed45d48bb1093e03cc400403d976a21d401c803d007e00145d48bb1013e2ebc9e088cf113a11f43b88baa816f011409e8045082e0184074953280f700a409783a500f502b620a802880f7018c001406b87ee01aa038c7a700ba565c03880cd019602b4acc855902660724110843f11a2226c46988b50c620634a2780ff097612e43be865112a221ec4428437110e4db445387df0d76248424a807b2a0e51fc29440b181624f0446993af12320e8205ad113224209d47f040b18442087404140af985e2c0c63c809518fd029e0028afd16020f7457b409d80e652bcaaa409b80e601b200ac01521a9018e031935901f200bc014812909fe140401c809b024a036c02284cb099a111c227845103961f5c4a984af095a39fa04dcc57189e3e2c62940639aaa08d427f81ff18a604a40318039133e313a025c6310095026609c8de6812f12747b040939606015c044405d84420172047d413248902161c4828302e901ae0bb87a50ab2161403540818ee200fa027c451009d01fe091800880fb01d43cf4051862e014200fc01f238e003c95d4077856e00fa02dc2b7196500ce02d8451089e00c60198031005101d611a804980ee4f7402482490b3e10241f2807d1bea0f1c05a807504de0f9c0498791057a00fa03ec0770492102406980492cf21e140a2407780ee360c1be8187044e020427e80bd00fe0f9407689a500fa17aa03fc02900fa01fa03bcd8306fa01dc040c40b1b0501fe17d891d076e0dac064407d807e0394012407789fa016e18a83570051015e63f8bb7059a31e2021c3e5005100e657a800515fa020c01c8b031a8218c44b98ad70bf22c0201cc03900b6020c0368ad68073020c13c8d830086015c318862f1606127c57d89670aae256457588d1113601f423c84b7004a12f4030856521d205d487c89bb0071015e0418279004a0f0c24f8aeb0aae256406280e511a2226c25c847900ad010e24f808312e2234444d93f504f2152466987b102f24dcc429807712c6257c5758b0100fa11e402184b680fb1dc401240438c5618bc0bc8971119e22f446989190a921ec4251804308d214ac293887b0e16520c40c8441064217cc10a4077810609e44b888d10a92226c25c8479010609e466980250ee22baa035c06b025621ba035d49511a24fd411080a7025a058a02cc06b00b101a64178936807b011403b803d00d101de20c813e80db00145808afd0bf20884090406980c21064a9a82ab10ea1ee4113893b053e076a033c69708c900360068066800b00340024063801a26f202bc00d01b101560068eb0808b003403b403f801a045a01ec03d08c21d8c3af854c807b00342658054805708b42f085bf0b26196c16b881a804b003402a4015802a2fc200fc16107da47d200ac73b0027401c68481fa801b005400680130d1a366c2218124802b00541cb80150162002200ac00d00261a3499a800d002a007c14280130d1a009436381e6804b0034009868d09fa049200fc00d00261a341274015801a004c34688d880231404782400d89a200440068015070a04dc4d780b91a9e01cc03e8c5f0e023112008c01500220e1423c8045075e0b0408e801f01362ec45d58b9f064a26a200fc0d715ad005600f80090162007c004801500261a34008968103320a0c01f80af00d1007e1cb801501c2094c00882fb08f226b43dd80452cf20b04211849f1bba156c00f84fd09fe00ac7b5401f80261a3433b838900da0b0c06f80568023355401e86db003e009400a800900261a3433b849f011a041401f80111ec203dc080810b2c1e1eb42c388d312321bfc14191c70332162a01ec025003e004c33b849f01c20e1c34780c7073e09846c3872103fe00f201fc013175203a40ff4025803e038423c8253004a2eaca848b9f05820e746af4025803e0094160839d00c5009600f868f04a64ff423c8013058e089c01f82e50482361c00481ff0161007e1dd807f089e111c1608689008a020400f82df0a75007e24d865d003e009404e8ca703dd020602287bb002a11e4009826104d605fc24d8d87002e02744a48191093e0e345cf8bab1762263c5db407f870e0eec3dd844f0582056405d826b053e052200ac015000e2e5a036c0130d1a05441c44015972e2e1407080690f7659e400a860d068e00aa034c9ad00c500ae3dd82c1089600aa00ac0e1172e2e1431c80691bfe00546c384fd09fe03b401080c6802b004c3468677093e00f41c4815103fe037c00a40638012357c05c80731a9d00ae29782e5005614c4282405d8aae0a5a02cc0cd01e900f64f08152806308fc081401d8a8e3eac00e803d094200c201ec38f05064c1a00ec3b3095a129c3f04013807a017400e809109a20e1400980a50d1a360c0d9806d00b22fc41638e2f00c64fbc0cd844313b5018e20f83b3050602e477f89af04d21e8c0894059807a025c02e803d0122360c0d9810d07720dbc1b480bd001a) (ReplayFast.packedGroup 6 0x6003800305f6018c02284470002034c227906f0f3e0e14008803d0016005415f85a30495002e00182fb00020edc003806301a60114223845103aa06240c28371004a0a4c0404001801a000c17d8063008a113c22380070016000422380128017111c020800305f6018c228844f001600f41db891d09d60dbc1b884fd03c200142fc8c57052600743c5400d8006011400382fb00c6111c008891d0016004a003c007089e111c00b800305f6018c0068019000313f401e800101a600dc0018bf1001e405c5a4926d095a3a0c301860b12ca51d412c4019888e034c17d80630025005e00b8ac900060bec00b8007088e00f4031800d070a005401f82fb089e111c1db803d0496226424f80510b4600640468ee705ee029c5b480a90125005e003800305f6018c223800d002e13f401e838d093d005e003800305f6018c223800d0027004c01e4015823600540a6828d06422a6c13e8fd6802b01fc13e8a9d242d004e00090d50132067c009827d06424412007c00121aa13ac7f583070045003600182fb001a018c0458447001613f408d82fb0116002c031844709fa247406a89eb06de00fc01e82fb056e07bc44c8005093e005c00c85f9036a2c040548c7e801b0034564800d000e000c17d89eb08a2113c0318505007e0dbc15b82b9067207bc29c81fc801b000c17d8063000e111c00584eb089e003401f844f05f60edc1b781e1007a114415b833903de001424f80751f2e17e461d8195160201bc63b85850e2a015a006c2fb076e00f4031804d00020dbc01f82b704ca001424f81ef0bf232f41f9801b1875002e11582b70572013a003c08b000701140018197005200f4223843b000e002c27f800d09fa000401b901721aa005400984070412219a006c045001613fc014800d09fa0082006c029008a111c001800b09fe113c003959f20de00fc15c84fd0065002e00080450006065c014803d089e111c21d8007001a2fc486a926d1692101c4338883001e06cc7329017006e002a007c1dd02861212006c045000600a401e83af088e001c1c2801f03663994010832b001e0034002867b0bf22c04616806f081a31da010c447000e00ac076401f875e00f422381dd0686007a001cd830042011422384ff005200f41d78007070a000c08e809b00fd008e7e9827d220900860148007008a111c016832b0686399400780210daa008a007c00123aa47b48ef9115001e04ea011c029075e02941a1832b0d7200f42238007001a001424f8075015e19ec2fc808d0046041c61d402180520d0c010402d8052011401e83af088e007e000876f000e0e1408e809300da01cc00f8ff880571144227844701ba0adc15c807500610086022803d088e001c000849f000632f2006c001001a477200fc0011ff61ce47fa400f821206b41f1400d8002444c01691b723d6042405140038002001424f82c90bf22c0403780731fa606a47dc400180c200f400182fb000200ac00f4003807a00a40078001807a0114223800305f6018c00040038042011401483af088e114401f82a1000608f41588e65001a07ac076881b26c6014c6c180bd00ea1b54114826f0082508a006c03f054213fc11a80850019008670d8034803f00a403180208003000c00082831941003617d8353047a39941238dfb103600d49b1800d003d00ae1408283001100860018070801712b49d140018006000418e83051fad000e01f800b000600840148045089e114401e8047009200ac416841105723caa015c029063a04e402d802a80930084014800b007a011c18e831f00060114227802f007e0a8411e836900a22fc401a802b0026259407c88610c1623141de8069051500ae11e802a804308f4001802f1cca00fc150800b05f60cac19481eb10364d8c022843b089e11441d7803d0042003415b82b900620124029ce1b003f01f414180548007002c00f806300050146159833e806b433413a814a805702d41418bb8804308f414481eb1042219447d8037001643545f880150026100c1de96331c3605bc36296a9154d000e014805100060c7411e8d391559007e01e800f80be0bec70d400b80160cbc031400b8016003c1989360801f002c19886ab1b2608f40078fe7008a112c226815f06ea01dc0f7400f9a22017c01e400b812200f4022803f0896002c3a082b7023e386c17d80648017002c01e804500921134225803f001e007c01480e7056e0ae4010811f062605fc1ba85e503c24e3c1eb80791336141200fc23d1a625014139400b812201840058d111c3608f40508161003e0a0c13a80030646434477d920f00a6039c91b400b80be018411e8289006e003c122808f006a002c11e8289048a20743e288230fba206c44392ab255a431495196810956116401580670a7900d601a800f847a05840078ef0806b08f401b808f0512090c40e87c5104223ec40d822d00164aac95690c5254600d407581f508b259942f086bb0c51002e41088fb10461f740059171033a4bca047c00920ba416407d905080fb3f1482d8dcd2025017e11e80968017002c02f80b303e90146188805080e308f40b28e6280ab4c1c04790e2807b2ec401e80f3175100f604f80b700e20114002949511a2243c24f803d07d6102c5d289c5175100f60388039008a127c01e807d00aa2e8c5da80950a6d015601c8045016e))) (q (ReplayFast.packedGroup 2 0x1cc166805d18ad0036005800d013e0224007c00500de0184041804b03c500360498039008a0884002966711aa193401e805911a61ffc039809d2aaa0b3400480f1025200ec06589fd14020e540528043187601ac24f8027015a03bc3d4400b95fa021c5d8807300120eb463b400785f601ea001c2fb1aa9) (q (ReplayFast.packedGroup 1 0x3c04f400380c20004002803d0006026c0044005800a00bc0004005808a0014005800d23d2127c01e8039002201bc2fc83ad0161004601c80050f62) (ReplayFast.packedGroup 0 0x61000201140018005001202248f4849f00de001c04140098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37081 : (runProg 6 (evenMask 217) (s37081,get4 s37081 0) p37081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h84 h86 h88 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37081 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z6768 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4307 u22 22) u86 86) u124 124),Z7321,(R u79 Z748 79)⟩,⟨(R Z1521 u22 22),(R (R Z5324 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2671 u36 36),Z6155,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,Z6893,(R u1 Z195 1)⟩,⟨Z985,(R (R Z4787 u22 22) u86 86),Z7608,Z985⟩,⟨Z1879,Z5419,Z1879,Z1879⟩,⟨(R (R Z2883 u24 24) u40 40),Z6286,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3829,(R Z7035 u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1291,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R (R Z7756 u98 98) u116 116),Z1291⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5868 u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6494 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4116 u76 76) u124 124),Z7150,(R u15 Z634 15)⟩,⟨Z1392,(R Z5144 u112 112),Z1392,Z1392⟩,⟨(R (R Z2476 u40 40) u44 44),Z6032,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),Z6626,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R (R Z6808 u68 68) u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4436 u102 102),Z7375,(R u15 Z767 15)⟩,⟨Z1549,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1549,Z1549⟩,⟨(R u113 Z2743 113),Z6184,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,Z6920,(R u65 Z238 65)⟩,⟨Z1129,(R Z4845 u112 112),Z7642,Z1129⟩,⟨Z1929,(R (R Z5553 u102 102) u107 107),Z1929,Z1929⟩,⟨(R u49 Z2930 49),(R Z6340 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R Z7065 u116 116),(R u65 Z447 65)⟩,⟨Z1307,(R (R Z4993 u76 76) u102 102),Z1307,Z1307⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6526,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z682,Z4180,(R Z7185 u116 116),Z682⟩,⟨Z1408,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1408,Z1408⟩,⟨(R u113 Z2526 113),(R Z6063 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6696,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R (R Z6829 u68 68) u98 98),(R u1 Z43 1)⟩,⟨(R Z886 u22 22),(R Z4676 u107 107),Z7443,(R Z886 u22 22)⟩,⟨Z1629,(R (R Z5365 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2790,Z6212,Z2790,Z2790⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3737,Z6970,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1217 88),(R Z4900 u112 112),(R Z7691 u98 98),(R u88 Z1217 88)⟩,⟨Z1990,(R (R Z5721 u102 102) u112 112),Z1990,Z1990⟩,⟨(R Z2986 u42 42),Z6426,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z3922,Z7099,(R u106 Z495 106)⟩,⟨Z1329,(R (R Z5056 u76 76) u124 124),Z1329,Z1329⟩,⟨Z2344,(R Z5980 u68 68),Z2344,Z2344⟩,⟨Z3198,(R Z6555 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z706,(R Z4252 u84 84),Z7230,Z706⟩,⟨Z1454,(R (R Z5226 u84 84) u102 102),Z1454,Z1454⟩,⟨(R u49 Z2543 49),Z6094,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z6719 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R Z6861 u68 68),(R u1 Z104 1)⟩,⟨Z940,Z4753,Z7580,Z940⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5394 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2829,Z6246,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R Z6997 u98 98),(R u79 Z340 79)⟩,⟨Z1254,(R (R (R Z4928 u76 76) u84 84) u102 102),(R Z7727 u116 116),Z1254⟩,⟨Z2102,(R (R Z5809 u102 102) u124 124),Z2102,Z2102⟩,⟨(R u63 Z3025 63),(R Z6456 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,(R (R (R Z4058 u22 22) u76 76) u86 86),Z7122,Z567⟩,⟨Z1362,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1362,Z1362⟩,⟨(R Z2371 u42 42),(R Z6007 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3221,(R Z6588 u99 99),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4279 u22 22) u86 86) u102 102),(R Z7256 u98 98),(R u15 Z726 15)⟩,⟨Z1494,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6125,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z6745 u68 68) u116 116),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R Z6777 u68 68),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z4312 u22 22) u86 86),(R Z7333 u98 98),(R u79 Z753 79)⟩,⟨Z1527,(R (R Z5328 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u49 Z2706 49),Z6162,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,Z6901,(R u1 Z206 1)⟩,⟨Z1038,(R (R Z4794 u22 22) u86 86),Z7621,Z1038⟩,⟨Z1887,Z5509,Z1887,Z1887⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6304,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,Z7041,(R u1 Z414 1)⟩,⟨Z1295,(R (R Z4970 u76 76) u102 102),(R (R Z7767 u98 98) u116 116),Z1295⟩,⟨Z2204,(R Z5872 u124 124),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6503,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4126 u22 22) u86 86),Z7162,(R u79 Z648 79)⟩,⟨Z1396,(R (R Z5163 u102 102) u124 124),Z1396,Z1396⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6660,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R (R Z6815 u68 68) u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R Z4492 u107 107),Z7412,(R u79 Z792 79)⟩,⟨Z1553,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1553,Z1553⟩,⟨Z2755,Z6192,Z2755,Z2755⟩⟩,⟨⟨Z256,Z3699,Z6930,Z256⟩,⟨Z1148,(R Z4855 u112 112),(R (R Z7649 u98 98) u116 116),Z1148⟩,⟨Z1933,(R Z5577 u112 112),Z1933,Z1933⟩,⟨(R u113 Z2946 113),Z6402,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3875,Z7070,Z459⟩,⟨Z1317,(R (R Z5010 u76 76) u124 124),Z1317,Z1317⟩,⟨Z2318,(R Z5955 u68 68),Z2318,Z2318⟩,⟨Z3183,Z6532,Z3183,Z3183⟩⟩,⟨⟨Z688,(R (R (R Z4190 u22 22) u84 84) u86 86),Z7194,Z688⟩,⟨Z1412,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2530 113),Z6070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6704 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R Z6835 u68 68),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4708,(R Z7452 u98 98),(R (R Z911 u84 84) u86 86)⟩,⟨Z1645,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1645,Z1645⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6222 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3745,Z6976,Z300⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4908 u76 76),(R Z7696 u98 98),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5739 u107 107) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),(R Z6438 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3976 u76 76),Z7106,(R u106 Z505 106)⟩,⟨Z1333,(R (R Z5069 u84 84) u112 112),Z1333,Z1333⟩,⟨Z2350,(R Z5985 u68 68),Z2350,Z2350⟩,⟨Z3209,(R (R Z6560 u98 98) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z712,(R (R Z4257 u22 22) u86 86),Z7237,Z712⟩,⟨Z1470,(R (R Z5231 u84 84) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6099,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z6725 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3604,(R Z6879 u68 68),Z146⟩,⟨(R Z964 u84 84),(R Z4764 u112 112),Z7586,(R Z964 u84 84)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5405 u22 22) u86 86) u107 107),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2841 127),(R Z6254 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3793,(R Z7005 u99 99),Z353⟩,⟨Z1262,(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z7731 u116 116),Z1262⟩,⟨(R Z2108 u42 42),(R (R Z5813 u102 102) u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3036 63),Z6472,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z579,(R Z4068 u76 76),Z7127,Z579⟩,⟨Z1369,Z5102,Z1369,Z1369⟩,⟨Z2384,(R Z6016 u68 68),Z2384,Z2384⟩,⟨Z3225,(R Z6595 u99 99),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4290 u22 22) u86 86) u107 107),Z7270,(R u15 Z732 15)⟩,⟨Z1499,(R (R Z5288 u84 84) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R Z6130 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,(R Z6749 u68 68),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,(R Z6782 u68 68),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R Z4336 u102 102),(R Z7343 u98 98),(R u15 Z759 15)⟩,⟨Z1533,(R (R (R Z5334 u22 22) u86 86) u107 107),Z1533,Z1533⟩,⟨(R u49 Z2717 49),Z6166,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3651,(R Z6907 u98 98),(R u1 Z213 1)⟩,⟨Z1049,Z4801,(R Z7630 u116 116),Z1049⟩,⟨Z1894,Z5521,Z1894,Z1894⟩,⟨Z2912,(R Z6312 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),Z3848,Z7049,(R u1 Z423 1)⟩,⟨Z1299,(R Z4976 u76 76),(R Z7812 u116 116),Z1299⟩,⟨(R Z2212 u44 44),Z5887,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z6512,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,Z7172,(R u79 Z659 79)⟩,⟨Z1400,(R (R Z5181 u107 107) u124 124),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6666,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R (R Z6819 u68 68) u98 98),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4589 u102 102),Z7422,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5352 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,(R Z6198 u99 99),Z2767,Z2767⟩⟩,⟨⟨(R Z268 u22 22),Z3706,Z6945,(R Z268 u22 22)⟩,⟨(R u88 Z1156 88),(R (R Z4872 u102 102) u112 112),Z7665,(R u88 Z1156 88)⟩,⟨Z1943,(R Z5596 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2955 113),(R Z6409 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z480,Z3881,Z7078,Z480⟩,⟨Z1321,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1321,Z1321⟩,⟨Z2330,(R Z5960 u68 68),Z2330,Z2330⟩,⟨Z3188,(R Z6537 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z692,(R Z4200 u84 84),(R Z7217 u98 98),Z692⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z6710,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,(R (R (R Z6839 u68 68) u98 98) u99 99),(R u1 Z89 1)⟩,⟨(R Z915 u86 86),(R (R Z4734 u76 76) u84 84),Z7466,(R Z915 u86 86)⟩,⟨(R u88 Z1650 88),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2808 63),Z6228,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,Z6981,(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4917 u76 76) u112 112),Z7708,(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5752 u124 124),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u106 Z3008 106),Z6445,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z3988 u22 22) u86 86),Z7110,(R u15 Z517 15)⟩,⟨Z1337,(R (R Z5074 u22 22) u86 86),Z1337,Z1337⟩,⟨Z2357,(R (R Z5991 u68 68) u98 98),Z2357,Z2357⟩,⟨Z3213,(R Z6566 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z716,(R (R Z4262 u22 22) u86 86),Z7244,Z716⟩,⟨Z1480,(R (R Z5259 u84 84) u102 102),Z1480,Z1480⟩,⟨(R u49 Z2551 49),Z6106,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z6730 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z153,Z3616,(R Z6883 u68 68),Z153⟩,⟨Z969,(R Z4770 u84 84),(R Z7591 u98 98),Z969⟩,⟨(R Z1786 u36 36),(R (R (R Z5410 u22 22) u86 86) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),Z6264,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3813,(R Z7013 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z7737 u98 98) u99 99),Z1282⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5830 u124 124),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6482 u116 116),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4085 u76 76) u102 102),(R (R Z7134 u98 98) u116 116),(R Z590 u44 44)⟩,⟨Z1376,(R Z5111 u112 112),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,(R Z6600 u99 99),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z7290 u116 116),(R u15 Z739 15)⟩,⟨Z1504,(R (R Z5310 u84 84) u124 124),Z1504,Z1504⟩,⟨(R (R Z2645 u99 99) u116 116),Z6138,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3397,(R (R Z6754 u68 68) u98 98),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R Z6791 u68 68),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4392,(R Z7354 u98 98),(R u15 Z763 15)⟩,⟨Z1542,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1542,Z1542⟩,⟨(R u113 Z2732 113),Z6172,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3668,(R Z6914 u116 116),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z4826,(R Z7634 u99 99),(R Z1071 u86 86)⟩,⟨(R Z1919 u102 102),Z5534,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6328,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z7055,(R u65 Z437 65)⟩,⟨Z1303,(R Z4986 u76 76),Z7817,Z1303⟩,⟨Z2302,(R Z5914 u98 98),Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z6521 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4160,Z7177,Z676⟩,⟨Z1404,(R (R Z5188 u112 112) u124 124),Z1404,Z1404⟩,⟨(R u49 Z2520 49),Z6058,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3258 127),Z6672,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z6825 u68 68),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4605 u102 102) u112 112),(R Z7434 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5360 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u22 22),Z6203,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z275,Z3722,Z6965,Z275⟩,⟨(R u88 Z1162 88),(R (R Z4890 u107 107) u112 112),(R Z7685 u116 116),(R u88 Z1162 88)⟩,⟨(R Z1948 u40 40),(R (R Z5678 u102 102) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2965,(R Z6414 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R Z484 u42 42),Z3885,Z7095,(R Z484 u42 42)⟩,⟨Z1325,(R (R Z5049 u76 76) u124 124),Z1325,Z1325⟩,⟨Z2340,(R Z5966 u68 68),Z2340,Z2340⟩,⟨Z3194,(R Z6546 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z696,(R (R Z4231 u84 84) u107 107),Z7225,Z696⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5208 u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2538 113),Z6088,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z6714 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R (R (R Z6845 u68 68) u98 98) u116 116),(R u1 Z100 1)⟩,⟨Z925,(R (R Z4742 u76 76) u102 102),(R Z7575 u116 116),Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2820 63),Z6234,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z6990,(R u15 Z320 15)⟩,⟨Z1242,(R (R Z4923 u76 76) u84 84),Z7719,Z1242⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R (R Z5803 u102 102) u107 107) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z3013 u124 124),Z6450,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4040,Z7117,(R u15 Z531 15)⟩,⟨Z1341,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1341,Z1341⟩,⟨Z2364,(R (R Z5996 u68 68) u99 99),Z2364,Z2364⟩,⟨Z3217,(R Z6572 u99 99),Z3217,Z3217⟩⟩,⟨⟨Z720,(R (R Z4270 u22 22) u86 86),(R Z7249 u98 98),Z720⟩,⟨Z1490,(R (R Z5266 u84 84) u124 124),Z1490,Z1490⟩,⟨(R (R Z2593 u98 98) u116 116),Z6120,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3353,(R Z6736 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3620,Z6888,(R Z164 u36 36)⟩,⟨Z978,(R Z4783 u84 84),(R Z7596 u98 98),Z978⟩,⟨Z1871,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1871,Z1871⟩,⟨Z2860,Z6280,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z382 88),Z3820,(R Z7031 u116 116),(R u88 Z382 88)⟩,⟨Z1287,(R (R (R (R Z4946 u22 22) u76 76) u86 86) u107 107),(R Z7744 u98 98),Z1287⟩,⟨(R u106 Z2169 106),(R (R Z5859 u107 107) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3093,Z6488,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R Z4104 u76 76),(R Z7143 u99 99),(R u15 Z622 15)⟩,⟨Z1387,(R Z5125 u124 124),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6027 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6616,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4303 u22 22) u86 86),Z7296,(R u79 Z744 79)⟩,⟨Z1512,(R (R Z5316 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2665,Z6147,Z2665,Z2665⟩,⟨Z3418,(R Z6762 u68 68),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R (R Z6769 u68 68) u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R Z7322 u98 98),(R u79 Z749 79)⟩,⟨(R Z1522 u22 22),(R (R (R Z5325 u22 22) u86 86) u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2700,Z6156,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z199 1),Z3639,(R Z6898 u116 116),(R u1 Z199 1)⟩,⟨Z986,(R (R Z4788 u22 22) u86 86),Z7610,Z986⟩,⟨Z1881,Z5420,Z1881,Z1881⟩,⟨(R (R Z2884 u24 24) u40 40),Z6288,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3830,Z7036,Z406⟩,⟨Z1292,(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R Z7763 u98 98) u116 116),Z1292⟩,⟨(R u106 Z2181 106),(R (R Z5869 u112 112) u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3124,(R Z6495 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4120 u76 76),Z7151,(R u79 Z645 79)⟩,⟨Z1393,(R Z5146 u124 124),Z1393,Z1393⟩,⟨(R Z2477 u44 44),Z6034,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),Z6627,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R Z6810 u68 68),(R u65 Z27 65)⟩,⟨(R u15 Z768 15),Z4440,(R Z7392 u116 116),(R u15 Z768 15)⟩,⟨(R Z1550 u86 86),(R (R Z5344 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2744 113),Z6186,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z6921,(R u65 Z239 65)⟩,⟨Z1141,(R Z4847 u124 124),(R (R Z7643 u98 98) u99 99),Z1141⟩,⟨Z1930,(R Z5554 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2932 49),Z6344,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,Z7066,(R u65 Z449 65)⟩,⟨Z1308,(R (R Z5003 u76 76) u102 102),Z1308,Z1308⟩,⟨Z2314,Z5938,Z2314,Z2314⟩,⟨Z3175,Z6527,Z3175,Z3175⟩⟩,⟨⟨Z683,(R Z4184 u124 124),Z7186,Z683⟩,⟨Z1409,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1409,Z1409⟩,⟨(R u113 Z2527 113),(R Z6064 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z6700,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R (R Z6830 u68 68) u99 99),(R u1 Z44 1)⟩,⟨(R Z887 u22 22),(R Z4692 u107 107),(R Z7445 u98 98),(R Z887 u22 22)⟩,⟨(R Z1630 u24 24),(R (R (R Z5367 u22 22) u86 86) u107 107),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2800 u102 102),Z6218,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3739,Z6971,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R Z4903 u124 124),(R Z7693 u98 98),(R u88 Z1218 88)⟩,⟨Z1993,(R Z5722 u102 102),Z1993,Z1993⟩,⟨Z2987,Z6428,Z2987,Z2987⟩⟩,⟨⟨Z502,(R Z3938 u102 102),Z7103,Z502⟩,⟨Z1330,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1330,Z1330⟩,⟨Z2345,(R Z5981 u68 68),Z2345,Z2345⟩,⟨Z3200,(R Z6556 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z707,(R (R Z4254 u22 22) u86 86),Z7234,Z707⟩,⟨Z1456,(R Z5227 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2544 49),Z6095,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R Z6720 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R Z6862 u68 68),(R u65 Z126 65)⟩,⟨Z941,Z4755,Z7582,Z941⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5395 u22 22) u86 86) u124 124),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2834 127),Z6248,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R (R Z6998 u98 98) u116 116),(R u79 Z343 79)⟩,⟨Z1257,(R (R Z4932 u76 76) u84 84),Z7728,Z1257⟩,⟨(R Z2104 u42 42),(R Z5810 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3030 63),(R Z6460 u99 99),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z568,(R (R (R Z4059 u22 22) u76 76) u86 86),Z7124,Z568⟩,⟨Z1363,(R (R Z5085 u22 22) u86 86),Z1363,Z1363⟩,⟨(R Z2373 u42 42),(R Z6008 u68 68),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3222,(R (R Z6591 u99 99) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7264 u99 99),(R u15 Z728 15)⟩,⟨Z1495,(R (R Z5282 u84 84) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z6126,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z6746 u68 68),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z6778 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4316,(R Z7340 u116 116),(R u79 Z754 79)⟩,⟨Z1529,(R (R Z5329 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,Z6904,(R u1 Z207 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z4795 u22 22) u86 86) u112 112),Z7622,(R Z1045 u22 22)⟩,⟨Z1891,Z5510,Z1891,Z1891⟩,⟨(R u88 Z2900 88),Z6308,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3843,Z7042,(R u1 Z415 1)⟩,⟨Z1296,(R Z4971 u76 76),(R Z7768 u98 98),Z1296⟩,⟨Z2205,Z5879,Z2205,Z2205⟩,⟨(R u63 Z3136 63),Z6504,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4128 u22 22) u86 86),Z7168,(R u79 Z656 79)⟩,⟨Z1397,(R Z5164 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2510 49),Z6042,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z6662 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z6816 u68 68),(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4496,(R Z7413 u98 98),(R (R Z810 u76 76) u112 112)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5349 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2756,(R Z6194 u98 98),Z2756,Z2756⟩⟩,⟨⟨Z260,Z3701,(R Z6936 u98 98),Z260⟩,⟨(R Z1151 u24 24),(R Z4857 u124 124),(R Z7650 u98 98),(R Z1151 u24 24)⟩,⟨Z1934,(R Z5581 u112 112),Z1934,Z1934⟩,⟨(R u113 Z2947 113),Z6404,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z3878,Z7071,Z460⟩,⟨Z1318,(R Z5011 u76 76),Z1318,Z1318⟩,⟨Z2319,(R Z5956 u68 68),Z2319,Z2319⟩,⟨Z3184,(R (R Z6534 u98 98) u99 99),Z3184,Z3184⟩⟩,⟨⟨Z689,(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7199 u116 116),Z689⟩,⟨Z1413,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6706 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,(R (R Z6836 u68 68) u116 116),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4720 u112 112),(R Z7453 u99 99),(R (R Z912 u84 84) u86 86)⟩,⟨(R u88 Z1646 88),(R (R Z5372 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6224 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3746,Z6978,(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4910 u76 76),(R (R Z7702 u99 99) u116 116),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 Z2006 104),(R Z5742 u107 107),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2991 u42 42),(R Z6440 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z506 u76 76),Z3980,Z7107,(R Z506 u76 76)⟩,⟨Z1334,(R Z5070 u84 84),Z1334,Z1334⟩,⟨Z2351,(R Z5987 u68 68),Z2351,Z2351⟩,⟨Z3210,(R Z6562 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z713,(R (R Z4258 u22 22) u86 86),(R Z7238 u98 98),Z713⟩,⟨Z1471,(R Z5234 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6100,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6727 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z147,Z3613,(R Z6880 u68 68),Z147⟩,⟨(R Z965 u84 84),(R Z4766 u124 124),Z7587,(R Z965 u84 84)⟩,⟨(R Z1737 u42 42),(R (R (R Z5407 u22 22) u86 86) u107 107),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2846 127),(R Z6255 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z354,Z3794,(R (R Z7006 u99 99) u116 116),Z354⟩,⟨Z1264,(R (R (R Z4937 u22 22) u76 76) u86 86),Z7732,Z1264⟩,⟨(R u106 Z2115 106),(R (R Z5816 u102 102) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),Z6478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z586,(R Z4072 u76 76),(R Z7129 u98 98),Z586⟩,⟨Z1370,Z5104,Z1370,Z1370⟩,⟨(R u106 Z2393 106),(R (R Z6018 u68 68) u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3226,(R Z6596 u99 99),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R Z4292 u22 22) u86 86) u107 107),(R Z7287 u116 116),(R u15 Z733 15)⟩,⟨Z1500,(R (R Z5307 u84 84) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R Z6131 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,(R Z6751 u68 68),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R (R Z6783 u68 68) u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4360,(R Z7350 u116 116),(R u15 Z760 15)⟩,⟨Z1536,(R (R Z5335 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2719 49),Z6167,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,Z6909,(R u65 Z221 65)⟩,⟨Z1063,(R Z4809 u112 112),(R Z7631 u116 116),Z1063⟩,⟨Z1896,(R Z5528 u112 112),Z1896,Z1896⟩,⟨(R u49 Z2914 49),(R Z6314 u99 99),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3849,(R Z7050 u116 116),(R u1 Z424 1)⟩,⟨Z1300,(R (R Z4977 u76 76) u124 124),Z7813,Z1300⟩,⟨(R Z2214 u44 44),Z5890,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z6518,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4144,Z7173,(R u79 Z660 79)⟩,⟨Z1401,(R Z5183 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2516 49),Z6054,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),Z6667,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R (R Z6820 u68 68) u99 99),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4592 u102 102),Z7426,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2774,(R Z6199 u99 99),Z2774,Z2774⟩⟩,⟨⟨Z269,Z3716,Z6959,Z269⟩,⟨(R u88 Z1158 88),(R (R Z4874 u102 102) u124 124),(R Z7682 u116 116),(R u88 Z1158 88)⟩,⟨Z1944,(R Z5606 u124 124),Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R Z6410 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3882,(R Z7079 u116 116),(R Z481 u42 42)⟩,⟨Z1322,(R (R Z5028 u76 76) u102 102),Z1322,Z1322⟩,⟨Z2331,(R Z5962 u68 68),Z2331,Z2331⟩,⟨Z3189,(R Z6538 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z693,(R Z4204 u84 84),(R Z7218 u99 99),Z693⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z5205 u22 22) u84 84) u86 86),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2535 113),Z6080,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z6711,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R (R Z6840 u68 68) u98 98),(R u1 Z90 1)⟩,⟨Z917,(R (R (R Z4735 u22 22) u76 76) u86 86),Z7467,Z917⟩,⟨Z1655,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1655,Z1655⟩,⟨(R u63 Z2811 63),Z6230,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R Z6982 u98 98),(R u15 Z314 15)⟩,⟨Z1235,(R (R Z4919 u76 76) u124 124),(R Z7709 u116 116),Z1235⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5791 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3009,Z6446,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z518 15),Z3992,Z7114,(R u15 Z518 15)⟩,⟨Z1338,(R (R Z5075 u22 22) u86 86),Z1338,Z1338⟩,⟨Z2358,(R (R Z5992 u68 68) u98 98),Z2358,Z2358⟩,⟨Z3214,(R Z6567 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z717,(R (R Z4263 u22 22) u86 86),(R Z7245 u116 116),Z717⟩,⟨Z1481,(R Z5260 u84 84),Z1481,Z1481⟩,⟨(R u113 Z2572 113),Z6110,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R Z6731 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3617,Z6884,Z158⟩,⟨Z972,(R Z4771 u84 84),(R Z7593 u98 98),Z972⟩,⟨(R Z1787 u36 36),(R (R Z5411 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),Z6270,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3814,Z7014,(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R (R Z7738 u98 98) u99 99) u116 116),Z1283⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5837 u124 124),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3073,(R Z6484 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z618,(R (R Z4086 u76 76) u102 102),(R Z7135 u98 98),Z618⟩,⟨Z1377,Z5114,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6607,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7291 u116 116),(R u15 Z741 15)⟩,⟨Z1506,(R (R Z5313 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2652,Z6139,Z2652,Z2652⟩,⟨Z3399,(R Z6756 u68 68),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z6792 u68 68),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4404,(R (R Z7359 u98 98) u116 116),(R u15 Z764 15)⟩,⟨Z1545,(R (R Z5339 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2733 113),Z6174,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z6915,(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z4836 u124 124),Z7639,(R Z1072 u86 86)⟩,⟨(R Z1920 u102 102),Z5539,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2926 49),Z6334,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7056,(R u65 Z440 65)⟩,⟨Z1304,(R (R Z4987 u76 76) u112 112),(R Z7840 u116 116),Z1304⟩,⟨Z2303,(R Z5915 u98 98),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z6522 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z677,(R Z4168 u107 107),(R Z7178 u98 98),Z677⟩,⟨Z1405,(R Z5189 u112 112),Z1405,Z1405⟩,⟨(R u49 Z2522 49),Z6060,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3260 127),(R Z6691 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,(R (R Z6826 u68 68) u116 116),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4613 u102 102) u124 124),Z7436,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1606,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1606,Z1606⟩,⟨(R Z2778 u22 22),Z6204,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z284,Z3724,Z6967,Z284⟩,⟨Z1167,(R (R Z4892 u107 107) u124 124),Z7687,Z1167⟩,⟨(R Z1950 u40 40),(R Z5707 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2966,(R Z6416 u99 99),Z2966,Z2966⟩⟩,⟨⟨(R Z485 u42 42),Z3886,Z7096,(R Z485 u42 42)⟩,⟨Z1326,(R Z5050 u76 76),Z1326,Z1326⟩,⟨Z2341,(R Z5970 u68 68),Z2341,Z2341⟩,⟨Z3195,(R Z6547 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z697,(R Z4236 u84 84),Z7226,Z697⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5222 u84 84),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2540 113),(R Z6090 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z6715 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,(R (R Z6846 u68 68) u98 98),(R u1 Z101 1)⟩,⟨Z934,(R (R Z4745 u76 76) u107 107),Z7577,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5391 u22 22) u86 86) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2821 63),Z6236,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3764,Z6991,(R u79 Z331 79)⟩,⟨Z1247,(R (R Z4924 u76 76) u84 84),(R Z7720 u116 116),Z1247⟩,⟨Z2083,(R (R (R Z5805 u102 102) u107 107) u124 124),Z2083,Z2083⟩,⟨Z3018,Z6452,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R Z4044 u124 124),(R Z7118 u98 98),(R u79 Z550 79)⟩,⟨Z1343,(R (R Z5080 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2368,(R Z5998 u68 68),Z2368,Z2368⟩,⟨Z3218,(R Z6579 u99 99),Z3218,Z3218⟩⟩,⟨⟨Z721,(R (R Z4272 u22 22) u86 86),(R Z7253 u98 98),Z721⟩,⟨Z1491,(R Z5267 u84 84),Z1491,Z1491⟩,⟨Z2594,Z6121,Z2594,Z2594⟩,⟨Z3355,(R Z6737 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3632,Z6889,(R Z165 u36 36)⟩,⟨Z979,(R (R Z4784 u22 22) u86 86),(R Z7599 u99 99),Z979⟩,⟨Z1873,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1873,Z1873⟩,⟨Z2870,(R Z6282 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3823,Z7032,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R Z7745 u98 98) u116 116),Z1288⟩,⟨(R u106 Z2172 106),(R Z5863 u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3094 u44 44),Z6489,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4106 u76 76) u112 112),(R Z7144 u99 99),(R u15 Z630 15)⟩,⟨Z1388,(R Z5136 u124 124),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6028 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6620 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4304 u22 22) u86 86),(R Z7297 u98 98),(R u79 Z745 79)⟩,⟨Z1513,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1513,Z1513⟩,⟨(R Z2668 u36 36),Z6148,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3420,(R Z6763 u68 68),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R Z6775 u68 68),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R (R Z4310 u22 22) u86 86),Z7330,(R u79 Z750 79)⟩,⟨(R Z1525 u22 22),(R (R Z5326 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2701 49),(R Z6158 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z6899,(R u1 Z200 1)⟩,⟨Z990,(R (R (R Z4790 u22 22) u86 86) u102 102),Z7611,Z990⟩,⟨Z1885,Z5442,Z1885,Z1885⟩,⟨(R (R Z2885 u24 24) u40 40),Z6290,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3831,Z7037,(R u1 Z408 1)⟩,⟨Z1293,(R Z4966 u76 76),(R Z7764 u98 98),Z1293⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5870 u112 112),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3125 63),(R Z6496 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4121 u84 84),Z7159,(R u79 Z646 79)⟩,⟨Z1394,(R Z5160 u102 102),Z1394,Z1394⟩,⟨(R Z2478 u40 40),Z6036,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),Z6628,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R Z6812 u68 68),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4448 u107 107),(R Z7395 u116 116),(R u79 Z786 79)⟩,⟨(R Z1551 u86 86),(R (R (R Z5346 u22 22) u86 86) u107 107),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2745 113),Z6188,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3688,(R Z6922 u98 98),Z247⟩,⟨Z1142,Z4848,(R Z7644 u98 98),Z1142⟩,⟨Z1931,(R (R Z5555 u102 102) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2940 113),Z6346,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,Z7067,(R u65 Z450 65)⟩,⟨Z1315,(R Z5007 u76 76),Z1315,Z1315⟩,⟨Z2316,(R Z5942 u116 116),Z2316,Z2316⟩,⟨Z3177,Z6528,Z3177,Z3177⟩⟩,⟨⟨Z684,Z4188,Z7187,Z684⟩,⟨Z1410,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R Z6067 u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6702 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R Z6831 u68 68),(R u1 Z45 1)⟩,⟨Z888,(R Z4696 u112 112),(R (R Z7450 u98 98) u116 116),Z888⟩,⟨(R Z1631 u24 24),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2801 u86 86),Z6219,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3741,(R Z6972 u98 98),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R (R Z4904 u76 76) u84 84),(R (R Z7694 u98 98) u116 116),(R u88 Z1228 88)⟩,⟨Z1996,(R (R Z5723 u102 102) u124 124),Z1996,Z1996⟩,⟨(R Z2988 u42 42),Z6434,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3950 u107 107),(R Z7104 u116 116),(R u106 Z503 106)⟩,⟨Z1331,(R Z5061 u84 84),Z1331,Z1331⟩,⟨Z2347,(R Z5982 u68 68),Z2347,Z2347⟩,⟨Z3201,(R (R Z6558 u98 98) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z708,(R (R Z4255 u22 22) u86 86),(R Z7235 u116 116),Z708⟩,⟨Z1464,(R (R Z5229 u84 84) u107 107),Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6096,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R (R Z6721 u68 68) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R Z6873 u68 68),(R u65 Z128 65)⟩,⟨Z960,Z4756,Z7584,Z960⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5396 u22 22) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 Z2837 127),Z6250,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,(R Z6999 u98 98),(R u79 Z346 79)⟩,⟨Z1259,(R (R (R Z4933 u76 76) u84 84) u112 112),Z7729,Z1259⟩,⟨(R Z2105 u42 42),(R (R Z5811 u102 102) u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3031 63),Z6464,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z576,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7125 u116 116),Z576⟩,⟨Z1364,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1364,Z1364⟩,⟨(R u106 Z2380 106),(R Z6014 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3223,(R (R Z6592 u99 99) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4282 u22 22) u86 86),Z7268,(R u15 Z730 15)⟩,⟨Z1496,(R (R (R Z5283 u84 84) u102 102) u124 124),Z1496,Z1496⟩,⟨(R u49 Z2606 49),Z6127,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3378,(R Z6747 u68 68),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,(R Z6780 u68 68),(R u1 Z10 1)⟩,⟨(R u79 Z757 79),Z4320,Z7341,(R u79 Z757 79)⟩,⟨Z1530,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1530,Z1530⟩,⟨(R u49 Z2712 49),Z6164,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3647,Z6905,(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4797 u22 22) u86 86) u124 124),Z7628,(R Z1046 u22 22)⟩,⟨Z1892,(R Z5519 u124 124),Z1892,Z1892⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6310 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z420 1),Z3845,(R Z7043 u98 98),(R u1 Z420 1)⟩,⟨Z1297,(R Z4974 u76 76),(R (R Z7794 u99 99) u116 116),Z1297⟩,⟨(R Z2210 u44 44),Z5882,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3138 63),Z6510,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4132,(R Z7170 u116 116),(R u79 Z657 79)⟩,⟨Z1398,(R Z5166 u107 107),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6043,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z6663 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z6817 u68 68),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4508 u124 124),Z7415,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2761,(R Z6195 u98 98),Z2761,Z2761⟩⟩,⟨⟨Z262,Z3703,Z6938,Z262⟩,⟨(R Z1153 u24 24),Z4858,(R Z7651 u98 98),(R Z1153 u24 24)⟩,⟨Z1941,Z5587,Z1941,Z1941⟩,⟨(R u113 Z2952 113),Z6406,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,Z3879,(R Z7072 u98 98),Z470⟩,⟨Z1319,(R (R Z5024 u76 76) u102 102),Z1319,Z1319⟩,⟨Z2326,(R Z5958 u68 68),Z2326,Z2326⟩,⟨Z3185,(R (R Z6535 u98 98) u99 99),Z3185,Z3185⟩⟩,⟨⟨Z690,(R (R (R Z4192 u22 22) u84 84) u86 86),Z7215,Z690⟩,⟨Z1414,(R (R (R (R Z5202 u22 22) u84 84) u86 86) u107 107),Z1414,Z1414⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6707 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3572,(R Z6837 u68 68),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4732 u124 124),(R Z7459 u99 99),(R (R Z913 u84 84) u86 86)⟩,⟨(R u88 Z1647 88),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6226,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R Z6979 u116 116),(R u15 Z305 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4912 u76 76) u102 102),(R Z7703 u99 99),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2007 104),(R Z5747 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2997 106),Z6442,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z512,(R Z3984 u84 84),(R Z7108 u98 98),Z512⟩,⟨Z1335,(R (R Z5071 u84 84) u124 124),Z1335,Z1335⟩,⟨Z2352,(R Z5988 u68 68),Z2352,Z2352⟩,⟨Z3211,(R Z6563 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z714,(R (R Z4259 u22 22) u86 86),(R Z7239 u99 99),Z714⟩,⟨Z1478,(R Z5236 u84 84),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z6102,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R Z6728 u68 68) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z149,Z3614,(R (R Z6881 u68 68) u116 116),Z149⟩,⟨(R Z966 u84 84),Z4767,(R (R Z7588 u98 98) u99 99),(R Z966 u84 84)⟩,⟨Z1782,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1782,Z1782⟩,⟨(R u127 Z2847 127),(R Z6256 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z364,Z3799,(R Z7008 u99 99),Z364⟩,⟨Z1265,(R (R (R Z4938 u22 22) u76 76) u86 86),(R (R Z7733 u98 98) u99 99),Z1265⟩,⟨(R u106 Z2116 106),(R (R Z5824 u107 107) u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z6479,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4076 u76 76),(R Z7131 u98 98),(R Z587 u44 44)⟩,⟨Z1371,(R Z5106 u102 102),Z1371,Z1371⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6019 u68 68) u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3227,(R Z6598 u99 99),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4294 u22 22) u86 86),Z7288,(R u15 Z735 15)⟩,⟨Z1501,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1501,Z1501⟩,⟨(R u113 Z2633 113),(R Z6132 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,(R Z6752 u68 68),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R Z6785 u68 68),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4364 u124 124),Z7351,(R u15 Z761 15)⟩,⟨Z1538,(R (R (R Z5336 u22 22) u86 86) u112 112),Z1538,Z1538⟩,⟨(R u113 Z2727 113),Z6168,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,Z6911,(R u65 Z225 65)⟩,⟨Z1064,Z4812,Z7632,Z1064⟩,⟨Z1897,Z5531,Z1897,Z1897⟩,⟨(R u49 Z2917 49),(R Z6316 u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,Z7051,(R u1 Z426 1)⟩,⟨Z1301,(R Z4979 u76 76),(R Z7815 u116 116),Z1301⟩,⟨Z2295,Z5906,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6519,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4153 u102 102),Z7175,Z669⟩,⟨Z1402,(R Z5185 u124 124),Z1402,Z1402⟩,⟨(R u49 Z2517 49),Z6055,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R Z6821 u68 68),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4600 u102 102) u107 107),(R Z7431 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5355 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2775 u22 22),(R Z6200 u99 99),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3719,Z6960,(R Z270 u22 22)⟩,⟨(R u88 Z1159 88),(R Z4875 u102 102),Z7683,(R u88 Z1159 88)⟩,⟨(R Z1945 u40 40),Z5607,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6411 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3883,Z7080,(R Z482 u42 42)⟩,⟨Z1323,(R Z5035 u76 76),Z1323,Z1323⟩,⟨Z2338,(R Z5963 u68 68),Z2338,Z2338⟩,⟨Z3190,(R Z6539 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z694,(R Z4208 u84 84),Z7223,Z694⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2536 113),Z6086,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z6712,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R (R Z6842 u68 68) u98 98),(R u1 Z91 1)⟩,⟨Z922,(R Z4738 u76 76),Z7567,Z922⟩,⟨Z1659,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1659,Z1659⟩,⟨(R u63 Z2814 63),Z6231,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,Z6984,(R u15 Z315 15)⟩,⟨Z1236,(R Z4920 u76 76),Z7710,Z1236⟩,⟨(R u104 Z2066 104),(R (R Z5792 u102 102) u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z3010 106),Z6447,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3996,(R Z7115 u116 116),(R u15 Z519 15)⟩,⟨Z1339,(R (R Z5076 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2362,(R (R Z5994 u68 68) u99 99),Z2362,Z2362⟩,⟨Z3215,(R Z6568 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z718,(R (R Z4266 u22 22) u86 86),Z7246,Z718⟩,⟨Z1482,(R (R Z5264 u84 84) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2574 113),Z6112,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3351,(R Z6732 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3618,Z6885,Z162⟩,⟨Z973,(R (R Z4780 u84 84) u112 112),(R (R Z7594 u98 98) u116 116),Z973⟩,⟨(R Z1788 u36 36),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,Z6272,Z2855,Z2855⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3816,Z7015,(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R (R Z7739 u98 98) u99 99),Z1285⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5853 u107 107) u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3082,Z6486,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4088 u76 76) u102 102),(R Z7136 u98 98),(R u15 Z620 15)⟩,⟨Z1381,Z5115,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6024 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4301 u22 22) u86 86),Z7292,(R u79 Z742 79)⟩,⟨Z1507,(R (R Z5314 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2654,Z6140,Z2654,Z2654⟩,⟨Z3412,(R Z6760 u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z6806 u68 68),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4408 u112 112),(R Z7360 u98 98),(R u15 Z765 15)⟩,⟨(R Z1547 u86 86),(R (R Z5340 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2738 113),Z6176,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z6916,(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z4837,(R Z7640 u116 116),(R Z1074 u86 86)⟩,⟨(R Z1922 u102 102),(R Z5540 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2927 49),Z6336,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,Z7057,(R u65 Z441 65)⟩,⟨Z1305,(R (R Z4989 u76 76) u124 124),(R Z7849 u116 116),Z1305⟩,⟨Z2304,(R Z5918 u99 99),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6524 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z678,Z4172,Z7180,Z678⟩,⟨Z1406,(R Z5192 u124 124),Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z6061 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z6692 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R Z6827 u68 68),(R u1 Z41 1)⟩,⟨Z864,(R Z4617 u102 102),(R Z7441 u116 116),Z864⟩,⟨(R Z1627 u24 24),(R (R Z5362 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2779 u22 22),Z6210,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3733,(R Z6968 u116 116),(R Z294 u86 86)⟩,⟨Z1181,(R Z4894 u112 112),(R (R Z7688 u98 98) u99 99),Z1181⟩,⟨Z1977,(R Z5717 u102 102),Z1977,Z1977⟩,⟨Z2976,Z6419,Z2976,Z2976⟩⟩,⟨⟨Z491,Z3902,(R Z7097 u98 98),Z491⟩,⟨Z1327,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1327,Z1327⟩,⟨Z2342,(R Z5972 u68 68),Z2342,Z2342⟩,⟨Z3196,(R Z6548 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z702,(R Z4244 u84 84),Z7227,Z702⟩,⟨Z1447,(R Z5223 u84 84),Z1447,Z1447⟩,⟨Z2541,(R Z6091 u116 116),Z2541,Z2541⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6716 u68 68),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R (R Z6847 u68 68) u98 98),(R u1 Z102 1)⟩,⟨Z935,(R (R Z4747 u76 76) u112 112),(R Z7578 u98 98),Z935⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5392 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2824 63),Z6242,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3765,(R Z6993 u98 98),(R u79 Z334 79)⟩,⟨Z1248,(R (R Z4925 u76 76) u84 84),Z7721,Z1248⟩,⟨Z2095,(R (R Z5806 u102 102) u107 107),Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R Z6454 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4052 u76 76),(R Z7119 u99 99),(R u79 Z555 79)⟩,⟨Z1355,(R (R (R Z5082 u22 22) u86 86) u107 107),Z1355,Z1355⟩,⟨(R Z2369 u42 42),(R Z6000 u68 68),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3219,(R Z6580 u99 99),Z3219,Z3219⟩⟩,⟨⟨Z722,(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z7254 u98 98) u116 116),Z722⟩,⟨Z1492,(R (R (R Z5279 u84 84) u102 102) u107 107),Z1492,Z1492⟩,⟨(R u49 Z2595 49),Z6122,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R (R Z6738 u68 68) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3633,Z6890,(R Z167 u36 36)⟩,⟨Z980,(R (R Z4785 u22 22) u86 86),(R Z7604 u99 99),Z980⟩,⟨Z1874,(R (R Z5416 u22 22) u86 86),Z1874,Z1874⟩,⟨(R Z2880 u40 40),(R Z6283 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3826,Z7033,(R u88 Z393 88)⟩,⟨Z1289,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R Z7746 u98 98),Z1289⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5864 u112 112) u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3095 u44 44),Z6490,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4112 u76 76),Z7148,(R u15 Z632 15)⟩,⟨Z1389,(R Z5139 u102 102),Z1389,Z1389⟩,⟨Z2470,Z6030,Z2470,Z2470⟩,⟨(R u63 Z3238 63),Z6623,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4305 u22 22) u86 86) u124 124),Z7299,(R u79 Z746 79)⟩,⟨Z1516,(R (R Z5319 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2669,Z6153,Z2669,Z2669⟩,⟨Z3432,(R Z6764 u68 68),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R (R Z6776 u68 68) u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R (R Z4311 u22 22) u86 86),Z7331,(R u79 Z751 79)⟩,⟨(R Z1526 u22 22),(R (R Z5327 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2705 49),(R Z6160 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z6900,(R u1 Z201 1)⟩,⟨Z1023,(R (R Z4791 u22 22) u86 86),(R Z7620 u116 116),Z1023⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨(R u88 Z2889 88),Z6292,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3832,Z7040,(R u1 Z411 1)⟩,⟨Z1294,(R Z4968 u76 76),(R (R Z7766 u98 98) u116 116),Z1294⟩,⟨Z2203,(R (R Z5871 u112 112) u124 124),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z6500 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4124 u84 84),Z7161,(R u79 Z647 79)⟩,⟨Z1395,(R (R Z5161 u102 102) u112 112),Z1395,Z1395⟩,⟨(R (R Z2479 u40 40) u44 44),Z6038,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),Z6658,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z6814 u68 68),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4484,(R Z7396 u116 116),(R u79 Z787 79)⟩,⟨(R Z1552 u86 86),(R (R Z5347 u22 22) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2753,Z6190,Z2753,Z2753⟩⟩,⟨⟨Z249,Z3697,(R Z6929 u116 116),Z249⟩,⟨Z1145,(R Z4850 u102 102),(R Z7648 u98 98),Z1145⟩,⟨Z1932,(R Z5558 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z7069,(R u65 Z452 65)⟩,⟨Z1316,(R (R Z5008 u76 76) u112 112),Z1316,Z1316⟩,⟨Z2317,Z5951,Z2317,Z2317⟩,⟨Z3182,Z6530,Z3182,Z3182⟩⟩,⟨⟨Z686,(R (R (R Z4189 u22 22) u84 84) u86 86),Z7191,Z686⟩,⟨Z1411,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R Z6068 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z6703 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R Z6833 u68 68),(R u65 Z66 65)⟩,⟨(R Z889 u22 22),(R Z4704 u124 124),(R Z7451 u98 98),(R Z889 u22 22)⟩,⟨(R u88 Z1643 88),(R (R Z5370 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6220,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3742,Z6974,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7695 u98 98),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2001 u40 40),(R Z5724 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),Z6436,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z3954,Z7105,(R u106 Z504 106)⟩,⟨Z1332,(R (R Z5064 u84 84) u102 102),Z1332,Z1332⟩,⟨Z2348,(R Z5984 u68 68),Z2348,Z2348⟩,⟨Z3203,(R (R Z6559 u98 98) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z711,(R (R Z4256 u22 22) u86 86),Z7236,Z711⟩,⟨Z1465,(R Z5230 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3322,(R Z6723 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3603,(R (R Z6878 u68 68) u116 116),(R (R Z139 u68 68) u99 99)⟩,⟨Z961,Z4757,(R Z7585 u116 116),Z961⟩,⟨(R Z1735 u36 36),(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2840 127),Z6252,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3774,(R Z7000 u98 98),Z349⟩,⟨Z1260,(R (R Z4934 u76 76) u84 84),(R Z7730 u116 116),Z1260⟩,⟨(R Z2107 u42 42),(R (R (R Z5812 u102 102) u112 112) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3035 63),Z6470,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z577,(R Z4064 u76 76),Z7126,Z577⟩,⟨Z1366,(R (R Z5087 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u106 Z2381 106),(R Z6015 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3224,(R Z6594 u99 99),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4284 u22 22) u86 86),(R Z7269 u116 116),(R u15 Z731 15)⟩,⟨Z1497,(R (R Z5284 u84 84) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2608 49),Z6128,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,(R Z6748 u68 68),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R Z6781 u68 68),(R u1 Z12 1)⟩,⟨Z758,Z4324,Z7342,Z758⟩,⟨Z1532,(R (R Z5332 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2713 49),Z6165,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3649,Z6906,(R u1 Z212 1)⟩,⟨(R Z1048 u22 22),(R (R Z4798 u22 22) u86 86),Z7629,(R Z1048 u22 22)⟩,⟨Z1893,Z5520,Z1893,Z1893⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6311 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z421 1),Z3847,(R Z7044 u99 99),(R u1 Z421 1)⟩,⟨Z1298,(R (R Z4975 u76 76) u112 112),(R Z7805 u116 116),Z1298⟩,⟨(R Z2211 u44 44),Z5886,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),Z6511,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4136,(R Z7171 u116 116),(R u79 Z658 79)⟩,⟨Z1399,(R (R Z5179 u107 107) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2514 49),Z6050,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z6664 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z6818 u68 68),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4548 u124 124),(R Z7420 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5351 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2765,(R Z6196 u98 98),Z2765,Z2765⟩⟩,⟨⟨Z265,Z3704,(R Z6943 u116 116),Z265⟩,⟨(R Z1154 u24 24),(R (R Z4870 u102 102) u107 107),Z7663,(R Z1154 u24 24)⟩,⟨Z1942,(R Z5589 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2953 113),Z6408,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z3880,Z7074,Z471⟩,⟨Z1320,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1320,Z1320⟩,⟨Z2329,(R Z5959 u68 68),Z2329,Z2329⟩,⟨Z3186,(R (R Z6536 u98 98) u99 99),Z3186,Z3186⟩⟩,⟨⟨Z691,(R Z4196 u84 84),Z7216,Z691⟩,⟨Z1421,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1421,Z1421⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6708 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z6838 u68 68),Z88⟩,⟨(R Z914 u84 84),(R Z4733 u76 76),(R Z7465 u116 116),(R Z914 u84 84)⟩,⟨(R u88 Z1649 88),(R (R (R (R Z5384 u22 22) u86 86) u102 102) u107 107),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2806,Z6227,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3758,Z6980,(R u15 Z308 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4916 u76 76),(R Z7704 u99 99),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2029 u99 99),(R Z5749 u112 112),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2998,Z6444,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z3986 u22 22) u86 86),(R Z7109 u99 99),(R u15 Z513 15)⟩,⟨Z1336,(R Z5072 u84 84),Z1336,Z1336⟩,⟨Z2356,(R (R Z5990 u68 68) u98 98),Z2356,Z2356⟩,⟨Z3212,(R Z6564 u98 98),Z3212,Z3212⟩⟩,⟨⟨Z715,(R (R Z4260 u22 22) u86 86),Z7240,Z715⟩,⟨Z1479,(R (R Z5245 u84 84) u124 124),Z1479,Z1479⟩,⟨(R u49 Z2550 49),Z6104,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z6729 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z152,Z3615,(R (R Z6882 u68 68) u116 116),Z152⟩,⟨(R Z967 u84 84),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7589 u98 98),(R Z967 u84 84)⟩,⟨Z1783,(R (R Z5409 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u127 Z2849 127),(R Z6260 u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3810,Z7012,(R Z375 u40 40)⟩,⟨Z1268,(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z7735 u98 98) u99 99),Z1268⟩,⟨(R Z2135 u107 107),(R Z5828 u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3062 127),Z6480,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4080 u76 76),(R Z7133 u98 98),(R Z588 u44 44)⟩,⟨Z1375,Z5110,Z1375,Z1375⟩,⟨Z2401,(R (R Z6020 u68 68) u116 116),Z2401,Z2401⟩,⟨Z3228,(R Z6599 u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4296 u22 22) u86 86),Z7289,(R u15 Z736 15)⟩,⟨Z1503,(R (R Z5309 u84 84) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2635 113),(R Z6136 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z6753 u68 68),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z6790 u68 68) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4380,Z7352,(R u15 Z762 15)⟩,⟨Z1539,(R (R Z5337 u22 22) u86 86),Z1539,Z1539⟩,⟨(R u113 Z2731 113),Z6170,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,Z6913,(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R Z4817 u102 102),(R Z7633 u98 98),(R Z1070 u86 86)⟩,⟨(R Z1918 u102 102),(R Z5533 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6319,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,Z7052,(R u65 Z434 65)⟩,⟨Z1302,(R Z4980 u76 76),(R Z7816 u116 116),Z1302⟩,⟨Z2300,Z5910,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6520,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R Z4156 u102 102),Z7176,Z671⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨(R u49 Z2518 49),Z6056,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z6670,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R Z6823 u68 68),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4604 u102 102),Z7433,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u22 22),Z6202,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3721,(R Z6961 u98 98),(R Z272 u22 22)⟩,⟨(R u88 Z1161 88),(R Z4879 u112 112),Z7684,(R u88 Z1161 88)⟩,⟨(R Z1946 u40 40),(R Z5661 u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2961,(R Z6412 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R Z483 u42 42),Z3884,Z7081,(R Z483 u42 42)⟩,⟨Z1324,(R (R Z5047 u76 76) u112 112),Z1324,Z1324⟩,⟨Z2339,(R Z5964 u68 68),Z2339,Z2339⟩,⟨Z3191,(R Z6540 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z695,(R (R Z4220 u84 84) u102 102),(R Z7224 u116 116),Z695⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5207 u22 22) u84 84) u86 86),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2537 113),Z6087,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z6713 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R Z6844 u68 68) u98 98),(R u1 Z92 1)⟩,⟨Z923,(R Z4740 u76 76),(R Z7568 u98 98),Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),Z6232,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R Z6989 u116 116),(R u15 Z318 15)⟩,⟨Z1239,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z7711,Z1239⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5802 u102 102) u107 107),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u106 Z3011 106),Z6448,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4020,Z7116,(R u15 Z525 15)⟩,⟨Z1340,(R (R Z5077 u22 22) u86 86),Z1340,Z1340⟩,⟨Z2363,(R (R Z5995 u68 68) u99 99),Z2363,Z2363⟩,⟨Z3216,(R Z6571 u99 99),Z3216,Z3216⟩⟩,⟨⟨Z719,(R (R Z4268 u22 22) u86 86),Z7247,Z719⟩,⟨Z1483,(R Z5265 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2576 113),Z6118,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,(R Z6735 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3619,Z6886,(R Z163 u36 36)⟩,⟨Z974,(R (R Z4782 u84 84) u124 124),(R Z7595 u98 98),Z974⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2859,Z6278,Z2859,Z2859⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3817,Z7026,(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z7740 u98 98) u99 99),Z1286⟩,⟨(R u106 Z2168 106),(R (R Z5857 u107 107) u112 112),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3086,Z6487,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),(R Z4092 u76 76),(R Z7141 u99 99),(R u15 Z621 15)⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4302 u22 22) u86 86),Z7295,(R u79 Z743 79)⟩,⟨Z1510,(R (R Z5315 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2656,Z6146,Z2656,Z2656⟩,⟨Z3417,(R (R Z6761 u68 68) u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z6807 u68 68),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4424,(R Z7361 u98 98),(R u15 Z766 15)⟩,⟨(R Z1548 u86 86),(R (R Z5341 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2739 113),Z6182,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,Z6919,(R u65 Z237 65)⟩,⟨Z1075,Z4838,Z7641,Z1075⟩,⟨Z1923,Z5541,Z1923,Z1923⟩,⟨(R u49 Z2929 49),(R Z6338 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R Z7058 u98 98),(R u65 Z446 65)⟩,⟨Z1306,(R Z4990 u76 76),(R Z7852 u116 116),Z1306⟩,⟨Z2312,Z5922,Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z6525,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z680,(R Z4176 u112 112),Z7184,Z680⟩,⟨Z1407,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R Z6062 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6695,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R Z6828 u68 68),(R u1 Z42 1)⟩,⟨(R Z885 u22 22),(R Z4620 u102 102),Z7442,(R Z885 u22 22)⟩,⟨(R Z1628 u24 24),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2781,Z6211,Z2781,Z2781⟩⟩,⟨⟨(R Z295 u102 102),Z3735,Z6969,(R Z295 u102 102)⟩,⟨(R u88 Z1216 88),(R (R Z4899 u112 112) u124 124),(R Z7689 u98 98),(R u88 Z1216 88)⟩,⟨Z1989,(R Z5720 u102 102),Z1989,Z1989⟩,⟨Z2978,Z6420,Z2978,Z2978⟩⟩,⟨⟨(R u106 Z492 106),Z3918,(R Z7098 u99 99),(R u106 Z492 106)⟩,⟨Z1328,(R (R Z5053 u76 76) u112 112),Z1328,Z1328⟩,⟨Z2343,(R Z5978 u68 68),Z2343,Z2343⟩,⟨Z3197,(R Z6554 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z705,(R (R Z4248 u84 84) u124 124),(R Z7228 u98 98),Z705⟩,⟨Z1452,(R Z5224 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6092 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z6718 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R (R Z6860 u68 68) u116 116),(R u1 Z103 1)⟩,⟨Z937,(R (R Z4752 u22 22) u86 86),(R Z7579 u99 99),Z937⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),Z6244,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R Z6995 u98 98),(R u79 Z335 79)⟩,⟨Z1251,(R (R Z4926 u76 76) u84 84),Z7722,Z1251⟩,⟨Z2096,(R (R Z5807 u102 102) u112 112),Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R Z6455 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z4057 u22 22) u76 76) u86 86),Z7120,(R (R Z562 u76 76) u107 107)⟩,⟨Z1356,(R (R Z5083 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2370 u42 42),(R Z6006 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3220,(R Z6587 u99 99),Z3220,Z3220⟩⟩,⟨⟨Z723,(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7255 u98 98),Z723⟩,⟨Z1493,(R (R Z5280 u84 84) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2596 49),Z6124,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z6744 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z194,Z3635,(R Z6891 u98 98),Z194⟩,⟨Z984,(R (R Z4786 u22 22) u86 86),Z7606,Z984⟩,⟨Z1875,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1875,Z1875⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6284 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3828,(R Z7034 u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1290,(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7747 u98 98),Z1290⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5865 u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3096 u44 44),Z6492,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4114 u76 76) u124 124),(R Z7149 u116 116),(R u15 Z633 15)⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u44 44),Z6031,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),Z6624,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z7304 u116 116),(R u79 Z747 79)⟩,⟨Z1519,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1519,Z1519⟩,⟨(R Z2670 u36 36),Z6154,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3434,(R Z6767 u68 68),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37081 ok37081)
