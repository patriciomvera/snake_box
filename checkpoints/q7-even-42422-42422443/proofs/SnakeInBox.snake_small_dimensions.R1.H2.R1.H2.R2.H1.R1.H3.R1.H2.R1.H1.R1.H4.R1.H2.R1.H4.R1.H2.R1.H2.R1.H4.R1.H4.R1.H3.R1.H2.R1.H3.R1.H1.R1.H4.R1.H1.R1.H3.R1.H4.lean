import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39262 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 115454627168292) (lf 90117)) (node (lf 8486322024707295297670) (lf 1080976071694614604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 9298059833138968330294) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722662989) (lf 990866690986508296) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885787659) (lf 3539297) (lf 12348489770) (lf 2885787659)) (node (lf 29140480991253) (lf 7527136352371890192400) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852466245) (lf 9298276011418640646208) (lf 7852466245) (lf 7852466245)) (node (lf 139104933028021) (lf 1044909887589253128) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925139) (lf 783715955829489692) (lf 12348751928) (lf 12147925139)) (node (lf 1116998273120780468) (lf 8043681221830785957916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605901) (lf 9298276037806919712880) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 120953527566348) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832378013) (lf 963877534855512118) (lf 990902975944425546) (lf 14832378013)) (node (lf 918844288368394372) (lf 8264961099116549947444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1597603) (lf 1044940129259290680) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 8560235087493820203028) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1044926379994726438) (lf 1335435)) (node (lf 32438747488267) (lf 1117010366271782998) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249124504285601153036) (lf 8265006138411358617658) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 1044909887320309768) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3482023) (lf 1098999263142838314) (lf 1140973575)) (node (lf 16443154611) (lf 8043699229632225706000) (lf 16443154611) (lf 16443154611)) (node (lf 103366625961301253300994070) (lf 9150548940839411433544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 7248052236) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 9003056044246666379320) (lf 14429642887)) (node (lf 1532085) (lf 8265123215508996046876) (lf 1532085) (lf 1532085)) (node (lf 123709890977949) (lf 1004400583371014164) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599029) (lf 747678904822841364) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564833) (lf 900825489529700416) (lf 16375513196) (lf 1564833)) (node (lf 127008023109831) (lf 7527172400960118521908) (lf 127008023109831) (lf 127008023109831)) (node (lf 134155989721284) (lf 14966997074) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293453) (lf 945847186716147748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 9002839861568947552294) (lf 10000343173)) (node (lf 1433745) (lf 1135043456478969976) (lf 1433745) (lf 1433745)) (node (lf 1071978770998050958) (lf 8043681241621995257920) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 9002839845076273135624) (lf 17248952553) (lf 17248952553))) (node (node (lf 18143082815497) (lf 3416479) (lf 8560181060790966075442) (lf 18143082815497)) (node (lf 101717107957927) (lf 6862972507520915324956) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8265105227498765598796) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445950943320) (lf 12348489740) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1946378259) (lf 1135002774548742190) (lf 134153572876356) (lf 1946378259)) (node (lf 532543) (lf 9150404811357684154414) (lf 532543) (lf 532543)) (node (lf 778327) (lf 1564708) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 97866467393556) (lf 2105595) (lf 2105595))) (node (node (lf 4362346513) (lf 1008911876090232867) (lf 1098999263142969436) (lf 4362346513)) (node (lf 48933166948361) (lf 8855364995867386429492) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161893) (lf 127556167467096) (lf 7584161893) (lf 7584161893)) (node (lf 3522847) (lf 1044932977064558628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 8117513239619590307878) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 9297942718657935556624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 9150512907644345892928) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 115457848393736) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 810727102260609040) (lf 7453367412465659838520) (lf 14161191059)) (node (lf 4362543159) (lf 7527091322972686172188) (lf 4362543159) (lf 4362543159)) (node (lf 121510733373595) (lf 9150666037728258162766) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 945866977925742604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 1080962874132160564) (lf 115462009143366) (lf 8043618171440365453450)) (node (lf 2105537) (lf 9150503890549486485550) (lf 2105537) (lf 2105537)) (node (lf 140752589668512) (lf 778282) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067569) (lf 8560172037099036901396) (lf 8658067569) (lf 8658067569))) (node (node (lf 1466531) (lf 1008916278633300040) (lf 1466531) (lf 1466531)) (node (lf 127556839309448) (lf 9298239976024551850036) (lf 127556839309448) (lf 127556839309448)) (node (lf 1117020816129425608) (lf 6567707497755597504520) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309867) (lf 1044942872669356068) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 127550328864804) (lf 548875)) (node (lf 3825524745) (lf 1135019267223158860) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478159274122) (lf 9150512902146787754038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 747672307753074696) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624369291) (lf 3342691) (lf 1098979471933243434) (lf 13624369291)) (node (lf 64325255864357) (lf 8265006115321614434320) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241689621) (lf 8265060189303468556360) (lf 6241689621) (lf 6241689621)) (node (lf 1135043461982863540) (lf 801722100888010764) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 810733704834072708) (lf 864776894657355804) (lf 134152767569976) (lf 810733704834072708)) (node (lf 11584834533905444192282) (lf 9298059818845317169180) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389402717) (lf 1004410478170505224) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 747678904554389524) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 1080963977066709046) (lf 127557442535506) (lf 270359)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 13153894463) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1044916484390453268) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 97867675353126) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1008926176385433690) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758972100) (lf 7527172404258653405242) (lf 13758972100) (lf 13758972100)) (node (lf 16040943791) (lf 97865662087176) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3252619) (lf 8117396152626348228658) (lf 5301985295)) (node (lf 134702591025301) (lf 9298086833846011674640) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 9150566955237920948296) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 11140382732) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416376969) (lf 819750800632234030) (lf 891820485607211076) (lf 12416376969)) (node (lf 16980074653) (lf 9298167905236374257692) (lf 16980074653) (lf 16980074653)) (node (lf 139103322218701) (lf 12819005460) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050845) (lf 747678907909849108) (lf 17249050845) (lf 17249050845))) (node (node (lf 1564827) (lf 918839888039215168) (lf 1098993765584666706) (lf 1564827)) (node (lf 7896134315035445444742) (lf 9150485879449511854132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040927463) (lf 14764728412) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 1098969576328445988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8560172046994641551398) (lf 1105927)) (node (lf 1581201) (lf 7084252365015470014480) (lf 1581201) (lf 1581201)) (node (lf 6107619411) (lf 9298059838636526469184) (lf 6107619411) (lf 6107619411)) (node (lf 7852679219) (lf 882780299661443080) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 11946098738) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 8855220867485170778140) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498056) (lf 8265123241897275113548) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955258445145505848) (lf 1098979471933243404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959644179) (lf 900818892459933748) (lf 9002956971651933814852) (lf 3959644179)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 14965997604) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 801722104780570644) (lf 2105535) (lf 2105535))) (node (node (lf 15100813469) (lf 1080969471201902627) (lf 15100813469) (lf 15100813469)) (node (lf 12101532526851584983048) (lf 8265105214304626065460) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161865) (lf 1099005865245966440) (lf 7584161865) (lf 7584161865)) (node (lf 3260709) (lf 945857082320945188) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924423) (lf 3391835) (lf 91266713583654) (lf 1140924423)) (node (lf 102816619585683) (lf 7527082309176361648144) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973368901) (lf 8855401031261475225664) (lf 5973368901) (lf 5973368901)) (node (lf 68727329415221) (lf 9127690248) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161240211) (lf 864780748316999696) (lf 8117450199120411656248) (lf 14161240211)) (node (lf 66524816023605) (lf 7379562406379015110684) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191345281055680184474) (lf 9298140915524447191126) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 14093533196) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 1116999922052169780) (lf 134153707094086) (lf 51129237020685)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 11946156082) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8560181044298291658772) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368103) (lf 1117002671837872200) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 7527136373262611120182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255283307) (lf 7748299118475156291592) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 108857557303332) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1098999263142838308) (lf 1204357)) (node (lf 7046897701) (lf 1008919579315667022) (lf 7046897701) (lf 7046897701)) (node (lf 42336231399437) (lf 9298167919530025418806) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 747672310840082440) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143965709) (lf 3244397) (lf 14093533226) (lf 42333143965709)) (node (lf 11363716797751741530148) (lf 7527172381168909221904) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12544308438262711205908) (lf 7896134315027861192776) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023543) (lf 91262015537164) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 918820090991108124) (lf 9002956965054864048184) (lf 5838921751)) (node (lf 16845856947) (lf 8265060165114212745244) (lf 16845856947) (lf 16845856947)) (node (lf 68725987057693) (lf 1004418174752014344) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 891794094777729044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 900827140340645946) (lf 15570108504) (lf 221207)) (node (lf 98531217785703672605851654) (lf 7527136372163099492404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 1044916484659019796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 801732000385220646) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 1080987066810892384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 9298059835337991585850) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 9002812823478508863496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3449251) (lf 107764085456946) (lf 11745222795)) (node (lf 31339772796967) (lf 9150566924451595370512) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 9298167929425630068808) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 127550328487948) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458889) (lf 918841538044854318) (lf 8117477227315245695044) (lf 12416458889)) (node (lf 1581213) (lf 7379508373079091216430) (lf 1581213) (lf 1581213)) (node (lf 1135030266232520908) (lf 122605479329812) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056887) (lf 9002758786880050085908) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 927847087293972544) (lf 1098993765584830546) (lf 1826967)) (node (lf 1646665) (lf 8043699249423435006004) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 15571083368) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 127550328487972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 111061815083046) (lf 4765048839)) (node (lf 131954281660560) (lf 8264843985735028801552) (lf 131954281660560) (lf 131954281660560)) (node (lf 6107586579) (lf 8265060184905422045248) (lf 6107586579) (lf 6107586579)) (node (lf 16443662547) (lf 9002893888271801679880) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3506559) (lf 134152364916786) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 9150593979034708475980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 945863679390810124) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 927840490224205876) (lf 1098986069003272260) (lf 10537361547)) (node (lf 1581121) (lf 9150449847353957941294) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 134155384815652) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 828743701202665492) (lf 2056383) (lf 2056383))) (node (node (lf 15100813457) (lf 1116998268757737507) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 8265123228703135580212) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 828737101985054728) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375401) (lf 101162317971492) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9731907719) (lf 3277149) (lf 1044926380263669798) (lf 9731907719)) (node (lf 8929061901273753084066) (lf 9150395787665754980368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7852499027) (lf 8855419045659984740416) (lf 7852499027) (lf 7852499027)) (node (lf 8121131109) (lf 8560235080896750436360) (lf 8121131109) (lf 8121131109))) (node (node (lf 29139004465171) (lf 918823943845543952) (lf 108863999754296) (lf 29139004465171)) (node (lf 12416639157) (lf 8043645193033766928412) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 884748) (lf 8255332443) (lf 8255332443))) (node (node (lf 10478164982626875817996) (lf 1135014320561684532) (lf 1098987168514900038) (lf 10478164982626875817996)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1099000916571226162) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 115458653700116) (lf 8657838145) (lf 8657838145))) (node (node (lf 6912663591) (lf 927853684363739212) (lf 6912663591) (lf 6912663591)) (node (lf 120410416455883) (lf 8855301946572114755638) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266859) (lf 747672307484622856) (lf 8255266859) (lf 8255266859)) (node (lf 3375413) (lf 111056580591652) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 801731996492840998) (lf 1204359)) (node (lf 1333122668064718884) (lf 981902379597906006) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 59929625468997) (lf 7527136375461634375738) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960495) (lf 828737101985300488) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 16375513130) (lf 9887797112474035109892)) (node (lf 12416622771) (lf 8855337954478412857360) (lf 12416622771) (lf 12416622771)) (node (lf 48934106587207) (lf 9298086864632337252424) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 111055640756236) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 927831143905607708) (lf 8560280143281303289912) (lf 1761431)) (node (lf 12953542837) (lf 8043708243428550230044) (lf 12953542837) (lf 12953542837)) (node (lf 68725718491165) (lf 1564684) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025499227553884) (lf 990873288056274964) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 86441664369572614215221262) (lf 1008908582051905594) (lf 14764834908) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 8265006135112823734324) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 13288333382) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 801731996492808228) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 7748461264554416341030) (lf 4630618117)) (node (lf 16040452239) (lf 1135030262339436640) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717255) (lf 9298167921729048674362) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 828737104132898824) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892968591) (lf 3187075) (lf 882803390747803698) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 9150666003643397701648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901719) (lf 7896134317226884448332) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 990889780730806284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101165137297544) (lf 1008901984982138926) (lf 13154058308) (lf 101165137297544)) (node (lf 2072757) (lf 8264952088618760306734) (lf 2072757) (lf 2072757)) (node (lf 1135028616763637916) (lf 105015708942372) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007727) (lf 1098959680723828756) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 963877535526600768) (lf 1099005860212703320) (lf 1318945)) (node (lf 57730333745223) (lf 9298077846437966217268) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 16375513183) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 891810587452260388) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 127554489745446) (lf 13355786375)) (node (lf 63225610018867) (lf 7084333429808762830864) (lf 63225610018867) (lf 63225610018867)) (node (lf 120410953375891) (lf 7896134310629814681664) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 111059801817096) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 112161125400643) (lf 1044932977333436466) (lf 5570453523)) (node (lf 1515577) (lf 9150395794262824747036) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 9298276018015710412876) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 1098986069003108364) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 1008905283517022260) (lf 1044942872938086468) (lf 14698111123)) (node (lf 1441222253865320480) (lf 8265042160611307880494) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 140752589668572) (lf 122606687289382) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958079) (lf 107762072190996) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 110514207752328) (lf 8855446060660679245876) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899593) (lf 990866690986311688) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522857) (lf 13153894436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13490069641) (lf 3440993) (lf 11945787434) (lf 13490069641)) (node (lf 1482805) (lf 9150404794865009737744) (lf 1482805) (lf 1482805)) (node (lf 7852417045) (lf 9150593972437638709312) (lf 7852417045) (lf 7852417045)) (node (lf 112434676557187077582389300) (lf 74774039166984) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3557007381) (lf 1008895936393117712) (lf 8560199078488010473528) (lf 3557007381)) (node (lf 16711622839) (lf 9298023790048298139676) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 9298276025712291807322) (lf 53332555816989) (lf 53332555816989)) (node (lf 114248065300118170422165562) (lf 1098993765584617484) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 121506572230805) (lf 900827140072210486) (lf 134153975529546) (lf 121506572230805)) (node (lf 125907840344261) (lf 7379517383576880857140) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 945860937456959544) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 9932996628) (lf 17249050817) (lf 17249050817))) (node (node (lf 819750800901554310) (lf 981896879892283468) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221707) (lf 7896107283534492270646) (lf 120410282221707) (lf 120410282221707)) (node (lf 137454927306954) (lf 882780298319003656) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408183) (lf 14764703780) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 990907372917112868) (lf 286725)) (node (lf 3825524773) (lf 1080976073842098252) (lf 3825524773) (lf 3825524773)) (node (lf 8043708269824413548682) (lf 7896125297933001785398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 1044909887320260616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033271307) (lf 3162467) (lf 101160975794218) (lf 5033271307)) (node (lf 64324987412517) (lf 7600923328666862616592) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973254165) (lf 7600977402648716738632) (lf 5973254165) (lf 5973254165)) (node (lf 136905641205941) (lf 9003056017858387312648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312389) (lf 810737553593761820) (lf 120958627840056) (lf 10537312389)) (node (lf 1531963) (lf 8265042150715703230492) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 105012487553032) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 1098999263142838284) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345237) (lf 981884785264377910) (lf 1098989367538319434) (lf 14832345237)) (node (lf 8412634141899923931268) (lf 9150404814656219037748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1098983324787834936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 945837292856688660) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1098969576328478758) (lf 1597579)) (node (lf 10994520702000933650442) (lf 1117010368419266646) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 8855301948771138011194) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 6789203534629336137736) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3506545) (lf 7231952437086679138354) (lf 3154255887)) (node (lf 134702322573461) (lf 8265060158517142978576) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 9298122893429356281928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 134148203511820) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 1116982328255512604) (lf 1098979471933669432) (lf 14429905047)) (node (lf 16980074677) (lf 9150566931048665137180) (lf 16980074677) (lf 16980074677)) (node (lf 139103053766861) (lf 860288693830090772) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599005) (lf 6567788569145960087572) (lf 16980599005) (lf 16980599005))) (node (node (lf 1826977) (lf 900825483422752832) (lf 990907372917162066) (lf 1826977)) (node (lf 118211393151111) (lf 7896107282434980642868) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 1564760) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 91265370996772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 107763280150566) (lf 13221568645)) (node (lf 1974447) (lf 1135043458626453624) (lf 1974447) (lf 1974447)) (node (lf 1071978770998018190) (lf 8265042170506912530496) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 7305793433487435923464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035172900632860393480) (lf 3441021) (lf 9002902918560800620594) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 7379481341585722294300) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 8855401037858544992332) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943288) (lf 990893079265738764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378251) (lf 819754099167117364) (lf 945863679793578052) (lf 1946378251)) (node (lf 516155) (lf 7379535394676855488558) (lf 516155) (lf 516155)) (node (lf 778319) (lf 778276) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 7748434233061047418900) (lf 2105591) (lf 2105591))) (node (node (lf 6509830161) (lf 1008911880586788928) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 9150512901047276126260) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032805) (lf 134153237332056) (lf 8121032805) (lf 8121032805)) (node (lf 3178789) (lf 97863783039012) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 945847188461338662) (lf 13356032135)) (node (lf 102816619602099) (lf 6715425569931664982032) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970752647314) (lf 9298086860234290741312) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131123) (lf 9127526408) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013723795) (lf 819744752043212816) (lf 107764488110136) (lf 12013723795)) (node (lf 66524816023607) (lf 9150404801462079504412) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 9298239990318203011150) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186360) (lf 990902974870536204) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 1116991671687872547) (lf 13288276038) (lf 1286173)) (node (lf 565315) (lf 8265069182209072152622) (lf 565315) (lf 565315)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 882786898073387028) (lf 8658067553) (lf 8658067553))) (node (node (lf 3557072901) (lf 1008916280780783688) (lf 3557072901) (lf 3557072901)) (node (lf 1663051) (lf 9298276004821570879540) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 7231790284410349322248) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326251) (lf 107759387836452) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7248478244) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 1135019269370642508) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 9150548930943806783542) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 6789149491433807593480) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 111061010333835) (lf 3211625) (lf 13153894442) (lf 111061010333835)) (node (lf 64325255864341) (lf 8855301925681393827856) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852498965) (lf 8855355999663247949896) (lf 7852498965) (lf 7852498965)) (node (lf 1117027414004498612) (lf 882786895388639244) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 864780749122306076) (lf 945857082723811384) (lf 1237015)) (node (lf 11585104751532957909018) (lf 7600977378459460927516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 12818907144) (lf 6510321693) (lf 6510321693)) (node (lf 16846119099) (lf 81366679322644) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 1116992774085738550) (lf 14093746258) (lf 270351)) (node (lf 47834058006599) (lf 8855274923874838855732) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 13154902084) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 81371108933652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3211591) (lf 801731999043043366) (lf 1089541)) (node (lf 1433647) (lf 1117012565295038554) (lf 1433647) (lf 1433647)) (node (lf 14765629642) (lf 8265042167208377647162) (lf 14765629642) (lf 14765629642)) (node (lf 16040911055) (lf 801715506368626696) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3375481) (lf 8560118010396182773810) (lf 9731956875)) (node (lf 16443154581) (lf 8265105194513416765456) (lf 16443154581) (lf 16443154581)) (node (lf 1108007568553951430) (lf 9298140907827865796680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1044926379994693644) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747849) (lf 837765199141748782) (lf 9002902928456405270596) (lf 10805747849)) (node (lf 1581237) (lf 9150666010240467468316) (lf 1581237) (lf 1581237)) (node (lf 123709890863261) (lf 9932890132) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980549853) (lf 8117315071340380995604) (lf 16980549853) (lf 16980549853))) (node (node (lf 1826971) (lf 918839882200670272) (lf 8560280157574954451026) (lf 1826971)) (node (lf 8486430125394151096454) (lf 9298059832039456702516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 14967079004) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 97859890659364) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 1974465) (lf 7379400270195359711248) (lf 1974465) (lf 1974465)) (node (lf 7718232147) (lf 7600977398250670227520) (lf 7718232147) (lf 7718232147)) (node (lf 7718199347) (lf 8117450172732132589576) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 120958225186866) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 9150368772665060474908) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9150566957436944203852) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 891820483057057804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107127827) (lf 900827139937992756) (lf 990899676335767620) (lf 6107127827)) (node (lf 1564859) (lf 8043645202929371578414) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 120959097602084) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 7231952420594004721684) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 1080969474624847936) (lf 1319057) (lf 1319057)) (node (lf 12101532535098123534344) (lf 8855401024664405458996) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121032777) (lf 666607512983797768) (lf 8121032777) (lf 8121032777)) (node (lf 3309861) (lf 101160975794212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1140924421) (lf 3440987) (lf 1098969576328855590) (lf 1140924421)) (node (lf 133603213631667) (lf 7896017190651223769104) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852466259) (lf 9150548936441364922432) (lf 7852466259) (lf 7852466259)) (node (lf 68727597867109) (lf 134149546344456) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 864770297789153296) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 8120639541) (lf 7527136358968959959068) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 8855446079352376918102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 720908) (lf 8389615723) (lf 8389615723))) (node (node (lf 10477894764999764770828) (lf 1135006070465789987) (lf 945864779305205830) (lf 10477894764999764770828)) (node (lf 1614019) (lf 9150593962542034059310) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 14966734898) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753))) (node (node (lf 3691372583) (lf 1135017065582231587) (lf 3691372583) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 7600923349557583544374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 666607517547266056) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 1044943972181000228) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 127550597431332) (lf 1335429)) (node (lf 7046733833) (lf 1080977171206242382) (lf 7046733833) (lf 7046733833)) (node (lf 59929625469003) (lf 9150666024534118629430) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 8560036922513145774088) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 720938) (lf 9887580933094851559428)) (node (lf 11363716797751741530132) (lf 7896107262643771342864) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308438262308438036) (lf 8043708267617806041160) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8121147507) (lf 97859890610188) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237139) (lf 918823944650850332) (lf 990893079266000952) (lf 1237139)) (node (lf 16845856923) (lf 8855355975473992138780) (lf 16845856923) (lf 16845856923)) (node (lf 8389369933) (lf 122604674023432) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366109) (lf 9932406804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 918836589504331834) (lf 884824) (lf 221199)) (node (lf 98531217821732469624815622) (lf 7600923348458071916596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 122608700555332) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 9002812839971183280166) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 1080987068958376032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339946054) (lf 8265123232001670463546) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1974385) (lf 7231952413996934955016) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3473785) (lf 7748515314347014651954) (lf 13892706443)) (node (lf 31339772698647) (lf 8855446040869469945872) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 828760191729549324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828750302433935496) (lf 963865988708352046) (lf 909834884116725828) (lf 828750302433935496)) (node (lf 2072769) (lf 7527082325669036064814) (lf 2072769) (lf 2072769)) (node (lf 1008927827197264028) (lf 1099000914557960212) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056879) (lf 801722100888190996) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 927847081589628992) (lf 1044956066809086040) (lf 1564815)) (node (lf 48933166964805) (lf 8265060178308352278580) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1564780) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 134148203560996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 115459861659686) (lf 9597689991)) (node (lf 1466419) (lf 8855139796094808195088) (lf 1466419) (lf 1466419)) (node (lf 7718199315) (lf 8855355995265201438784) (lf 7718199315) (lf 7718199315)) (node (lf 16443662515) (lf 108860778528776) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 3539327) (lf 9002956961756329164850) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7527082315773431414812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 9298167931624653324364) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283625) (lf 990899676335603724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 963869287243235380) (lf 8560280149878373056580) (lf 12550643867)) (node (lf 1441187619047669792) (lf 9298023799943902789678) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 106390194929471084095537184) (lf 1004410480183771174) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 8560117993903508357140) (lf 2023663) (lf 2023663))) (node (node (lf 15101075617) (lf 1116998271643877440) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147913) (lf 8855419039062914973748) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 882780298318807048) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424553) (lf 1098979471933243428) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13490004103) (lf 3318163) (lf 9003056034351061729318) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 9297969740255699828752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241804309) (lf 9150566950839874437184) (lf 6241804309) (lf 6241804309)) (node (lf 66528306044981) (lf 9002956938666584981512) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1946329107) (lf 918841536031588368) (lf 8560181064089500958776) (lf 1946329107)) (node (lf 136901614297269) (lf 8265006121918684200988) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321755) (lf 9150593986731289870426) (lf 6510321755) (lf 6510321755)) (node (lf 8255332411) (lf 16375513100) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478164980977407000588) (lf 837769597188259894) (lf 13556711498) (lf 10478164980977407000588)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 891817741928415288) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9932832788) (lf 17249050873) (lf 17249050873))) (node (node (lf 88859811120685952352403462) (lf 927853686511222860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 9150449851752004452406) (lf 129206509478091) (lf 129206509478091)) (node (lf 7181262891) (lf 74769609555976) (lf 7181262891) (lf 7181262891)) (node (lf 3391797) (lf 111057922768932) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 828753594659717158) (lf 1335431)) (node (lf 1333122666856742920) (lf 1008923975214694486) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 51132458639373) (lf 7600923351756606799930) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 882780298319052808) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461060) (lf 3408241) (lf 1044950569250865194) (lf 9887797112474236461060)) (node (lf 101716973740181) (lf 9150485859658302554128) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 8043744296414825070664) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 294924) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 963877533110681628) (lf 990893080339775544) (lf 12282159251)) (node (lf 1581243) (lf 8265069172313467502620) (lf 1581243) (lf 1581243)) (node (lf 105181121531399715726917660) (lf 778252) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 14020088513050675347548) (lf 1044916484390027284) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 134155183489116) (lf 1319067)) (node (lf 113812943986823) (lf 8855301945472603127860) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443580645) (lf 1099000917913403462) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 828753594659684388) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 828753596807315494) (lf 2483200005)) (node (lf 131403384938639) (lf 1135030264486920288) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 7527172407557188288576) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 8117396129536604045320) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7600842263877932630150) (lf 3309947) (lf 9002893911361545863218) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 9298239956233342550032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 8265069198701746569292) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077753) (lf 1044932977064558604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165808402568) (lf 1008913530592428078) (lf 120959433146436) (lf 101165808402568)) (node (lf 16980025501) (lf 9150395804158429397038) (lf 16980025501) (lf 16980025501)) (node (lf 1135030266232406172) (lf 122607894986788) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 974959) (lf 6789203541226405904404) (lf 974959) (lf 974959))) (node (node (lf 2214830097) (lf 981890277923356707) (lf 134148204101720) (lf 2214830097)) (node (lf 48933166964745) (lf 7896134304032744914996) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 16376389748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 11945787428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11140956198) (lf 11208351879)) (node (lf 63225878454323) (lf 8264925050528321617936) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605092909203) (lf 8043708263219759530048) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 909801897425715208) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 9003056040948131495986) (lf 10134659219)) (node (lf 35737953558581) (lf 9297969746852769595420) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 8043744299713359953998) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 909835981346619404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627467) (lf 1008905279020490804) (lf 9003056050843736145988) (lf 12550627467)) (node (lf 1581241) (lf 9150485876150976970798) (lf 1581241) (lf 1581241)) (node (lf 123709958095008) (lf 1098969576328912934) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445859000902036996286) (lf 7748515297854340235284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 918844286085726280) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 9150593965840568942644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803273) (lf 1044909887320064008) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162411) (lf 945863679390810148) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900799099506311300) (lf 3473761) (lf 1044932977064558634) (lf 900799099506311300)) (node (lf 31339638579237) (lf 7084387473004291375120) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853509) (lf 9298167925027583557696) (lf 6241853509) (lf 6241853509)) (node (lf 139104933028083) (lf 1098953083654438920) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3556941829) (lf 1080953530431176720) (lf 909828287046959160) (lf 3556941829)) (node (lf 12953526453) (lf 7527172387765978988572) (lf 12953526453) (lf 12953526453)) (node (lf 6241869901) (lf 9150666047623862812768) (lf 6241869901) (lf 6241869901)) (node (lf 16980599027) (lf 127550328864780) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832345243) (lf 918834390481076278) (lf 8117513259410799607882) (lf 14832345243)) (node (lf 112713432342661) (lf 7527091336166825705524) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1004418177973239864) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 134150351650836) (lf 17249018097) (lf 17249018097))) (node (node (lf 1035927981531652258) (lf 981896882039767116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206375243915) (lf 8265042165009354391606) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930667) (lf 891787497707962376) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 15570108452) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1098993765584617508) (lf 90119)) (node (lf 2617548809) (lf 1117004868713644108) (lf 2617548809) (lf 2617548809)) (node (lf 8634004080183119200394) (lf 9150503894947532996662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 74774038741000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033517067) (lf 3228003) (lf 990893079265738794) (lf 5033517067)) (node (lf 64324987412501) (lf 7896071233846752313360) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852466197) (lf 7896125307828606435400) (lf 7852466197) (lf 7852466197)) (node (lf 1135043461982863588) (lf 81366276538380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12147990677) (lf 819744752848519196) (lf 127555697705016) (lf 12147990677)) (node (lf 32439015923739) (lf 8855337961075482624028) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 1004393985495842824) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 127550597431308) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084564) (lf 1008906383028650038) (lf 14093582418) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 7084387492795500675124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1099000916973879352) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 9002956945263654748180) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3293509) (lf 6789203551122010554406) (lf 1335443)) (node (lf 10994736881380318601250) (lf 1135024764781297750) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120960038027460) (lf 9150449853951027707962) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 7231925392399170682888) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3539313) (lf 101167015591986) (lf 5301739535)) (node (lf 12416622741) (lf 8855355968876922372112) (lf 12416622741) (lf 12416622741)) (node (lf 103367511432038939215052822) (lf 8265123239698251857992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 801731996492808204) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 1134996726765027356) (lf 7453376426261984362564) (lf 10134659209)) (node (lf 1532061) (lf 9298140883638609985564) (lf 1532061) (lf 1532061)) (node (lf 121510733389981) (lf 1004403881905946644) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719069) (lf 7231871355800711905300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 900827140743299136) (lf 1044950569250914386) (lf 1269911)) (node (lf 127007486173319) (lf 8265042163909842763828) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 778328) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 990883183660941348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 7748515307749944885286) (lf 13221666949)) (node (lf 12953444497) (lf 6420169578360718196752) (lf 12953444497) (lf 12953444497)) (node (lf 8781650092016033906830) (lf 8855337980866691924032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 107761266884616) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 111062620389426) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 7527055294175667142684) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 9150548943038434689100) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 1044936275599491084) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 837768497676632116) (lf 8117513256112264724548) (lf 3959660571)) (node (lf 516151) (lf 7379562416274619760686) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 1826852) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 801722103438393364) (lf 2105583) (lf 2105583))) (node (node (lf 6510092321) (lf 1008911876090257472) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745161) (lf 9298086853637220974644) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 134155384815704) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 882806686598234148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 9002956955159259398182) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 6862999522521609830416) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929206034056095482002) (lf 8043744292016778559552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 120955406614536) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 7748515317645549535288) (lf 14161207443)) (node (lf 8120639543) (lf 7084387479601361141788) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 111057922768908) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15944730714125) (lf 1116991674574110772) (lf 120959567364166) (lf 15944730714125)) (node (lf 581699) (lf 9150512897748741242926) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1004403883919212594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 9002893894868871446548) (lf 8658067521) (lf 8658067521))) (node (node (lf 6778429477) (lf 1080973874818842696) (lf 6778429477) (lf 6778429477)) (node (lf 50033081294923) (lf 7379535399074901999670) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 7305577260705321746440) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359023) (lf 1098986069003108388) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 134148203937828) (lf 1106053)) (node (lf 7046750217) (lf 963883583041880142) (lf 7046750217) (lf 7046750217)) (node (lf 51132458688581) (lf 8265123229802647207990) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314358860) (lf 7231871349203642138632) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 15944059559947) (lf 3178861) (lf 107758045659178) (lf 15944059559947)) (node (lf 64324987297813) (lf 9150449830861283524624) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852302357) (lf 9150503904843137646664) (lf 7852302357) (lf 7852302357)) (node (lf 1135041812513980596) (lf 9932275724) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3691175955) (lf 864776894858919964) (lf 8117513249515194957880) (lf 3691175955)) (node (lf 11585104751532957843482) (lf 7896125283639350624284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725987057741) (lf 9127583752) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 828743699055018004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516129) (lf 1135007172595253302) (lf 134154512400466) (lf 516129)) (node (lf 98531217821735768226848834) (lf 9150422829054728552500) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 13154115652) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 1098959680724205588) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8117369124431514189862) (lf 872488965)) (node (lf 25841409253391) (lf 1117012562409111619) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960038027460) (lf 8855337977568157040698) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911023) (lf 8117369107938839773192) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3408249) (lf 828760195219259442) (lf 9731956871)) (node (lf 1098979476296319124) (lf 9150548910053085855760) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999917328870719638) (lf 8855446071655795523656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1098969576328445964) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458901) (lf 864786796906020910) (lf 111063828348996) (lf 12416458901)) (node (lf 12953493661) (lf 9298275991627431346204) (lf 12953493661) (lf 12953493661)) (node (lf 139103322218653) (lf 14966489108) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 8560036929110215540756) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 918841539252813888) (lf 9003002015344788996178) (lf 1237135)) (node (lf 8486466154191170060422) (lf 7600977391653600460852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 15570821224) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 101158828195876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 108862791794726) (lf 4764803079)) (node (lf 1974417) (lf 7526974222785304559632) (lf 1974417) (lf 1974417)) (node (lf 5839151123) (lf 7896125303430559924288) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 3408255) (lf 127555295051826) (lf 9731956873)) (node (lf 135801968418983) (lf 9297942725255005323292) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 9298140910026889052236) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 909834881834975244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 918833290969448500) (lf 1044942872669519940) (lf 6107389979)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 122610311200804) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 101165002326036) (lf 2056431) (lf 2056431))) (node (node (lf 1581217) (lf 1080969471201927232) (lf 1581217) (lf 1581217)) (node (lf 12101532535098123517960) (lf 9150548929844295155764) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751488355205487820872) (lf 74769206706184) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 990893079265738788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899086345) (lf 3490139) (lf 8560280133385698639910) (lf 4899086345)) (node (lf 133603213598867) (lf 8264952072126085890064) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973368853) (lf 9298122889031309770816) (lf 5973368853) (lf 5973368853)) (node (lf 8389599349) (lf 945830694444744712) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 882806689282687032) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 7600923335263932383260) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029609626) (lf 9150593984532266614870) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 14764703756) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 1135006073083625524) (lf 8117513257211776352326) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1004418177570586674) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 111060607123476) (lf 8657969249) (lf 8657969249))) (node (node (lf 3154436103) (lf 1135017068199903304) (lf 3154436103) (lf 3154436103)) (node (lf 99740291233316286277107722) (lf 8043645207327418089526) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 8559955857719852957704) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 1098987168514752548) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1099005860212703268) (lf 1597573)) (node (lf 7046897673) (lf 1117005968225271886) (lf 7046897673) (lf 7046897673)) (node (lf 51132458688525) (lf 9298276005921082507318) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 747672312182259720) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 3342701) (lf 14764703786) (lf 9887797105876965343236)) (node (lf 11363716796102272647188) (lf 8043681215233716191248) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308438262711091220) (lf 8855365006862502707272) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121147495) (lf 101158828146700) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237127) (lf 918820090991370268) (lf 1044936275599753272) (lf 1237127)) (node (lf 138001260109979) (lf 9150503880653881835548) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241755165) (lf 105013292728332) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 945837291111481364) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 918841538850160698) (lf 16375513176) (lf 188431)) (node (lf 98531217821735768159698950) (lf 7896071253637961613364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1044942878508122180) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1098959680724369428) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 7231952430489609371686) (lf 1409392645)) (node (lf 11745419407) (lf 1117015863829921888) (lf 11745419407) (lf 11745419407)) (node (lf 12322920488879339945998) (lf 9150566947541339553850) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 7305739390291907379208) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3506553) (lf 882803389405626418) (lf 11745222791)) (node (lf 65424767508519) (lf 9150593946049359642640) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 9298239987019668127816) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 882803388063301644) (lf 2039929) (lf 2039929))) (node (node (lf 87970997764232) (lf 963877534318641198) (lf 9002920942854914785348) (lf 87970997764232)) (node (lf 16980123805) (lf 7600869301964008489006) (lf 16980123805) (lf 16980123805)) (node (lf 1135030266232520860) (lf 122607492284452) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 9932455956) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 927848738507571264) (lf 1098999263142838360) (lf 1826959)) (node (lf 57729259987013) (lf 8855355988668131672116) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 884831) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 828760191729549348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 11140792358) (lf 10134560903)) (node (lf 32439284441139) (lf 9150287701274697891856) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222074355730) (lf 9150503900445091135552) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 7748524298456525225992) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 100066497421366) (lf 1044932977064869938) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 8264952078723155656732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 9150666036628746534988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 1044942872669356044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 963877534721294388) (lf 990899677409542212) (lf 14698127515)) (node (lf 1441222253865320504) (lf 7527172397661583638574) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12987084341976450695200) (lf 12819152934) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 9002839851673342902292) (lf 2023647) (lf 2023647))) (node (node (lf 1335331) (lf 1116998268757762112) (lf 1335331) (lf 1335331)) (node (lf 128106595131529) (lf 9150566944242804670516) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 9126903816) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457321) (lf 891820483057057828) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9731907717) (lf 3375457) (lf 1098969576329019430) (lf 9731907717)) (node (lf 8929061900174174208146) (lf 7084369458605781860368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852417093) (lf 9298140903429819285568) (lf 7852417093) (lf 7852417093)) (node (lf 8121131061) (lf 990866690986934280) (lf 8121131061) (lf 8121131061))) (node (node (lf 3556941843) (lf 963859940119330832) (lf 111063023042616) (lf 3556941843)) (node (lf 12953526455) (lf 8855301932278463594524) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817037) (lf 9298167939321234718810) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255266907) (lf 115454627168268) (lf 8255266907) (lf 8255266907))) (node (node (lf 10478164982626875768844) (lf 864791194952532022) (lf 127556905664586) (lf 10478164982626875768844)) (node (lf 5167980613) (lf 6863008549512073887796) (lf 5167980613) (lf 5167980613)) (node (lf 1892547) (lf 12819300408) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 120956211920916) (lf 17249050865) (lf 17249050865))) (node (node (lf 100617059360903) (lf 963882481382768716) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 9298023804341949300790) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 801715503818375176) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 14093533220) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 909818389160345638) (lf 1597575)) (node (lf 1333122668064718856) (lf 1008923977362178134) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59928551661581) (lf 7896071256936496496698) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 9127149576) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3441009) (lf 127550328864810) (lf 1171471)) (node (lf 134702591025331) (lf 9298059812248247402512) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 8265105225299742343240) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 120952453365772) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 12953542813) (lf 9150512887853136592924) (lf 12953542813) (lf 12953542813)) (node (lf 123709890977997) (lf 12818513932) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025498824900700) (lf 81371108507668) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1319063) (lf 1116994973108994106) (lf 15570141288) (lf 1319063)) (node (lf 127008023060679) (lf 9150449850652492824628) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 13556768842) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 882796790993436708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3539273) (lf 8117396146029278461990) (lf 4630683653)) (node (lf 1071961176664227982) (lf 1117024659922944112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770998051014) (lf 7600959383852160712768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200706664) (lf 8560117987306438590472) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187857) (lf 3375485) (lf 108863597101106) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 9298275985030361579536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 9150512914241415659596) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 882806686598234124) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101165808386184) (lf 1080959579020197934) (lf 127556503011396) (lf 101165808386184)) (node (lf 2072733) (lf 9297969756748374245422) (lf 2072733) (lf 2072733)) (node (lf 794719) (lf 107764957872164) (lf 794719) (lf 794719)) (node (lf 909407) (lf 7231925398996240449556) (lf 909407) (lf 909407))) (node (node (lf 4362346525) (lf 981890277923381312) (lf 1044956067077619804) (lf 4362346525)) (node (lf 57729259986953) (lf 8043708256622689763380) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 122609640079442) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 97862440861732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 134151559610406) (lf 13355835527)) (node (lf 63225878470707) (lf 8855220860888101011472) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 8265069192104676802624) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 8560199052099731406856) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 783715955024183312) (lf 1098976173398786098) (lf 10403094675)) (node (lf 3825655861) (lf 7084369465202851627036) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 8855446074954330406990) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 108858899480588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1008913530995081268) (lf 1098986069003436100) (lf 14698111115)) (node (lf 17248559289) (lf 9298059828740921819182) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564941984) (lf 1099000915765919782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 882786896731209748) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 9298167918430513791028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465828) (lf 74774038544392) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 107758045659172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3490145) (lf 1098976173398310954) (lf 1138699)) (node (lf 31339638579221) (lf 7527109330774125920272) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852499033) (lf 9150666030031676768320) (lf 7852499033) (lf 7852499033)) (node (lf 136905641320629) (lf 990866692060708872) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931262867980292) (lf 1116982327450206224) (lf 9002920936257845018680) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 7600959364060951412764) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 9298240000213807661152) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 134148203937804) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813397) (lf 918841538581725238) (lf 945866979670638666) (lf 10805813397)) (node (lf 125907571875973) (lf 7896026217641687826484) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 105015709204536) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 945837291514511380) (lf 17249018081) (lf 17249018081))) (node (node (lf 1035923583015338118) (lf 1008918477656555596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 8855337975369133785142) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712141) (lf 9127100424) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473719) (lf 884772) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 120952453791780) (lf 155659)) (node (lf 7046750245) (lf 1117004870861127756) (lf 7046750245) (lf 7046750245)) (node (lf 8634058123378647646346) (lf 9298077847537477845046) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 1098953083654012936) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624270987) (lf 3309923) (lf 1044936275599491114) (lf 13624270987)) (node (lf 31339638464533) (lf 8043645186436697161744) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852499013) (lf 8043699260418551283784) (lf 7852499013) (lf 7852499013)) (node (lf 9298276040563618513076) (lf 747678904554258444) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 837759151358033948) (lf 12348915768) (lf 12147925125)) (node (lf 67623924949035) (lf 9150485866255372320796) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321741) (lf 860288693024784392) (lf 6510321741) (lf 6510321741)) (node (lf 16846250203) (lf 134148204101644) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 1008913531129298998) (lf 120960372670546) (lf 270363)) (node (lf 1026932878448541828) (lf 7527109350565335220276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1004411581708681284) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 990873288056700948) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597587) (lf 3342661) (lf 7231925408891845099558) (lf 1597587)) (node (lf 10994736874783047434250) (lf 1135024766928781398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960038027460) (lf 9298023806540972556346) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943823) (lf 7305712368694143107080) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3277173) (lf 828760193877082162) (lf 5301723147)) (node (lf 16443187381) (lf 9150512881256066826256) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038389123694614) (lf 8855419050058031251528) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 828753594659684364) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 810743601377476654) (lf 108864805060676) (lf 12416376981)) (node (lf 2072763) (lf 9150593952646429409308) (lf 2072763) (lf 2072763)) (node (lf 139103053766813) (lf 1004410478975811604) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 91269397528596) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269903) (lf 918839882200645667) (lf 115455969394770) (lf 1269903)) (node (lf 8486466157489772093634) (lf 8855337974269622157364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 1826904) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 91266713174052) (lf 3440913) (lf 3440913)))) (node (node (node (lf 107762072748165) (lf 3391821) (lf 882796792335859750) (lf 107762072748165)) (node (lf 16174817455) (lf 6641530507245635469328) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 7748515291257270468616) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 115460666966066) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 9298122895628379537484) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643491687329514818043960) (lf 101162317971468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107144219) (lf 864790095440904244) (lf 945863681135755332) (lf 6107144219)) (node (lf 516143) (lf 7527136368864564609070) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 122609640030244) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567))) (node (node (lf 1319069) (lf 1008913531800387648) (lf 1319069) (lf 1319069)) (node (lf 12101460469257547055112) (lf 8043744285419708792884) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8121098345) (lf 1044956072647655516) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 12348489764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1044926379995103270) (lf 1122313)) (node (lf 133602945179827) (lf 7084360451406527102992) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241853523) (lf 8265105220901695832128) (lf 6241853523) (lf 6241853523)) (node (lf 8389566579) (lf 127552476479496) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013756563) (lf 864770297587589136) (lf 882806687940509752) (lf 12013756563)) (node (lf 4362543157) (lf 7379535384781250838556) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675210) (lf 9150566962934502342742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1098989367538040844) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 1116991671687995444) (lf 127556637229126) (lf 18143888187405)) (node (lf 614467) (lf 9150566940944269787182) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1004411580500721714) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 108861583835156) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348927598900822020) (lf 1117002669690388552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 7379562420672666271798) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 13288128548) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1044956066809085988) (lf 1138821)) (node (lf 3825508361) (lf 1008919577168183374) (lf 3825508361) (lf 3825508361)) (node (lf 59928551710789) (lf 9150593966940080570422) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 91268592222216) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559941) (lf 3195245) (lf 1044942872669356074) (lf 15944059559941)) (node (lf 11363446580124630417428) (lf 9298023783451228373008) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12544308438262711205956) (lf 9298077857433082495048) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1135043461982748852) (lf 1044916484389896204) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838659603) (lf 878307490923020316) (lf 8560235107285029503032) (lf 5838659603)) (node (lf 12550824091) (lf 8043699236229295472668) (lf 12550824091) (lf 12550824091)) (node (lf 53332555702301) (lf 14966390792) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 882786895388770324) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 864793393975787578) (lf 14764703832) (lf 778273)) (node (lf 98530627489893313900199942) (lf 7379562419573154644020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 14966882372) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 9003001981259928535060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 8560090982201348735014) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 1117012567442522202) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14765629636) (lf 9150485882748046737466) (lf 14765629636) (lf 14765629636)) (node (lf 16040714415) (lf 8560090965708674318344) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3424633) (lf 7305793456577180106802) (lf 13892722831)) (node (lf 1499191) (lf 9298122862643030704144) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 9150593976835685220424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 344076) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 918829992434565166) (lf 7748542345840383574084) (lf 12416360585)) (node (lf 16980123829) (lf 7084360467899201519662) (lf 16980123829) (lf 16980123829)) (node (lf 139103053652125) (lf 1004418175557320724) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 747678909252026388) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 927847081589604387) (lf 9003056058540317540434) (lf 1564823)) (node (lf 8486466157489704943750) (lf 7896125296833490157620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 15570108511) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 344100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 8560181054193896308774) (lf 4764852231)) (node (lf 16174817425) (lf 7600761199080276983824) (lf 16174817425) (lf 16174817425)) (node (lf 7718264915) (lf 8043699256020504772672) (lf 7718264915) (lf 7718264915)) (node (lf 16846332147) (lf 882780301003620360) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 3441023) (lf 11946262578) (lf 87970662170760)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 8855446073854818779212) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 13153894412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 918841538447507508) (lf 107759388000324) (lf 10537361555)) (node (lf 1564847) (lf 8855301942174068244526) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695256) (lf 127556167467044) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 7748461254658811691028) (lf 2056415) (lf 2056415))) (node (node (lf 1843361) (lf 1080971125838446656) (lf 1843361) (lf 1843361)) (node (lf 128106595147973) (lf 9298122882434240004148) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 747672307484426248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 1044936275599491108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 9003001991155533185062) (lf 9740205138888510980100)) (node (lf 6863008549520194945170) (lf 8855247882485865283600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241804357) (lf 8265123235300205346880) (lf 6241804357) (lf 6241804357)) (node (lf 68727597867061) (lf 8117513223126915891208) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 900827137522073616) (lf 9002893914660080746552) (lf 1220629)) (node (lf 11511308769138242404404) (lf 7896071240443822080028) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956382669815962) (lf 9298167937122211463254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 15570108428) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164982626875818004) (lf 1135006070465912884) (lf 8560235114981610897478) (lf 10478164982626875818004)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 122607492595762) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 909808494495481876) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691307015) (lf 1135017065582231619) (lf 3691307015) (lf 3691307015)) (node (lf 99740291233317385788735498) (lf 8265006136212335362102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 9002677715489687502856) (lf 8255266891) (lf 8255266891)) (node (lf 3277107) (lf 13556596772) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 134148204101668) (lf 1138823)) (node (lf 1333096278577676296) (lf 1135020366734786638) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 59928551710733) (lf 7379562422871689527354) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 9002758780282980319240) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461066) (lf 3285391) (lf 15570108458) (lf 9887797112474236461066)) (node (lf 11363716797751741415444) (lf 8265042144118633463824) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1761367) (lf 9150512912042392404040) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 107756703219724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 918841536836894748) (lf 1098979471933505592) (lf 1499287)) (node (lf 1126004372998078618) (lf 9298077833243826683932) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369885) (lf 107764957872140) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227619420) (lf 81369766330388) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 778255) (lf 981886984287633466) (lf 127558113624156) (lf 778255)) (node (lf 118211393167559) (lf 8043645206227906461748) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 91262283989028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 101166210285606) (lf 2483134469)) (node (lf 16040452263) (lf 1117015865977405536) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879339913230) (lf 9150593969139103825978) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 101164197019656) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706439) (lf 3539321) (lf 8560172053591711318066) (lf 13892706439)) (node (lf 65424767508503) (lf 9298167898639304491024) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 9298276015816687157320) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393817) (lf 11945787404) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 101165808402580) (lf 981880387217866798) (lf 115461874925636) (lf 101165808402580)) (node (lf 1482909) (lf 7896017207143898185774) (lf 1482909) (lf 1482909)) (node (lf 9298167940976811278492) (lf 101159298072612) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007735) (lf 1044916484390076436) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 963875884313002048) (lf 127550597431384) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 9150503893848021368884) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 16376127604) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 882803388063301668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 120957419880486) (lf 11208302727)) (node (lf 30240126951443) (lf 6641611572038928285712) (lf 30240126951443) (lf 30240126951443)) (node (lf 133605361377491) (lf 9298077853035035983936) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 105564055560256) (lf 1098976173398622258) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 8855247889082935050268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 9298239989218691383372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 107759387836428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 1008905279020367907) (lf 9003002007648207601732) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 7896107279136445759534) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450662432) (lf 14966636582) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 7305793440084505690132) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 127556839325892) (lf 9298140896832749518900) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789388489) (lf 74772696367112) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506473) (lf 909834881834975268) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13490004101) (lf 3408225) (lf 828760191729549354) (lf 13490004101)) (node (lf 8929061901273685835922) (lf 7379517363785671557136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5570600981) (lf 8855446067257749012544) (lf 5570600981) (lf 5570600981)) (node (lf 8389566517) (lf 1044909887320686600) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946329093) (lf 963877532305375248) (lf 909828285704781880) (lf 1946329093)) (node (lf 136902151184567) (lf 9150449837458353291292) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 9150666044325327929434) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 115455969345548) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361557) (lf 900819991971561526) (lf 13556875338) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 7084369478396991160372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 14966784056) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 127553281785876) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005875364007) (lf 963882483530252364) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 7527172402059630149686) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 828737101985251336) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 720932) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 11140415526) (lf 1204363)) (node (lf 1333122668064702472) (lf 1080981571400237142) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59929625468941) (lf 8043645209526441345082) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 74772696612872) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3457393) (lf 134148203937834) (lf 1140973579)) (node (lf 12148170901) (lf 7600977371862391160848) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151174) (lf 8855401035659521736776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 127550328438796) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 1044936275868319800) (lf 12282159239)) (node (lf 16980123835) (lf 8265105201110486532124) (lf 16980123835) (lf 16980123835)) (node (lf 139103322218715) (lf 122605478903828) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 1098959680723779604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 900825483422728227) (lf 134155988795496) (lf 1319055)) (node (lf 118210990497927) (lf 9298023803242437673012) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 14093639762) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 11140382756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 828753598149492774) (lf 4630814725)) (node (lf 1581231) (lf 1135039058432458864) (lf 1581231) (lf 1581231)) (node (lf 999912930287337614) (lf 7896107289032050409536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 828737105475076104) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 3391869) (lf 891810588660383794) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 6641611578635998052380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882121) (lf 9298086866831360507980) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 909828284765110284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 13154222148) (lf 1269787)) (node (lf 1135012671697354908) (lf 7379517380278345973806) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 778331) (lf 516132) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 7305712375291212873748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830173) (lf 981891934036115520) (lf 9003056064037875679324) (lf 6509830173)) (node (lf 57730333745221) (lf 8265069185507607035956) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 1099000918718709842) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 990889780730806308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 945847187119161382) (lf 11208417415)) (node (lf 63225878437907) (lf 9150368766067990708240) (lf 63225878437907) (lf 63225878437907)) (node (lf 981902380672499858) (lf 8855365002464456196160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 909801898767892488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 810737552788455440) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 66524279136309) (lf 7379517370382741323804) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139083) (lf 9150593980134220103758) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284664) (lf 13556596748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 1080962874132037667) (lf 909835983628353606) (lf 14698373275)) (node (lf 1581217) (lf 8265060175009817395246) (lf 1581217) (lf 1581217)) (node (lf 1153045214564941984) (lf 1564714) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 8117450179329202356244) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368227) (lf 981894683016511560) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 9150666023434607001652) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080992019110461640) (lf 666607514057605128) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260715) (lf 990899676335603748) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 882806686598234154) (lf 1812045835)) (node (lf 64325255864371) (lf 7379562399781945344016) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241853461) (lf 9298239982621621616704) (lf 6241853461) (lf 6241853461)) (node (lf 139104933028069) (lf 9003001974662858768392) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 1134996725959720976) (lf 115461069619256) (lf 10537312403)) (node (lf 16711688377) (lf 7896107269240841109532) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 9298276029010826690656) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 1044956066809085964) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 927841589735833654) (lf 1098989367538155594) (lf 121506840682645)) (node (lf 1026932878649893058) (lf 8043600170231632674868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 122607895248952) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 8117513229723985657876) (lf 17249018049) (lf 17249018049))) (node (node (lf 1035927981061849222) (lf 1008918479804039244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 9150485880549023481910) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 74772696563720) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 16375513124) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p39262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c11d81b6a63f018c2dc83aea63b02d40588028a63715d400e9258a6330d34353811705a54c5e29e87710aa54c5697e8642a6274c4c235848509023d6a989d31308f211d47ae53139efa12348a1446186e21182823d313208e12347945313890a120479253118a164b92987c11925d94c360de930b828a05ba984c15d015606da983c1bf260b22040b787b9903a1ee2972c1c525c94c0e0a686f708921352980c4c30972319a2abc53d0aad0e160218384a5ff16bc2f052fd8c42187c2c152fb869a045c16752f990f222be45888aea5ef14f40df850b0aa54bd6634844918e14bce2d785dc9dcf103c20e8ee6a5e33d948a8846d22914bbe3a1874b0e59118632e8460a5db1524356839d09614bae2a491d325aa1ab425852e9839e04da230c0eb08c14b9e27f850b19e54b9629e87710aa6492c1ac44d3828e112426952e38aea00740ff455d8a8a073c3bb855ca5c3066c0d28132a5bf073c2ae52dd8bda02042b2822711121f8e40787e2870f108c1c352db81c2118a96cd2d125a94b5e96b846f08ce3f7296bd00108f63f6a96ac05703fd4b4e2a3854908b94b462db85b30eb509860ee8260a59f11b423b8e48a59b0dc40708460a47b1dd491e52cb86e21182964c1cb02754b1e08b82d4a58b077c2d781faa587028c1a286170eda495431d91fda3fa1f92960c0a304654afe3af866f0e2d4a8e95f8ed69dcb076c04082229dc718b431485829daf076c04082288ac31e042b04ecd97be2f549518be2881b3b342068ed3081e3c02206cecd1dc6103476b4ee388263b367728ee308323b3295fd1f70f394af63a587410dc54aee3b08716a57304642575155882a10448aa52b78336069409a52b583b60214114482590e62092959c19b034a04ea3d7c8730f5d4ac6320863f0eb54abe0f0811501c607fc2b98272a55b1cac3444ddd8832106c6ee52ab8ae215cc38651d38b72474a954c0f902dd4a9e2618552a54b1e142af52a38ec21bb430185010e3218e445f88c111354a863b28356a53f14f43b68554a53b164c2f681db0102079c11391f70f854a6e37d87730eb54a563c29294a5331b4436c875aa52f021411347ed91721fb294ac54503a61582949c1cb252302bc067528fa51e083c1048f9ca51f40d41028fc4a51b3e8c1048fcaa5174a2c89f859523414a2e2c78591228104e609c819d02794a260758464857b0d1415e51c38682470a943c03306ed4a161b6805d01720eba0fec1df00c608dc0fe52838582474a940d139083a3baa93fc15502a2100a93ec81124f7232c3f25279834249de0d980cea4eb14f42aa816d24e721dc938c8c10f6549be0e6926d823204ea923c699248d49ae3b6853d0c2a10dc934c63b24cf47f442446fb8dfa1bec2c152658bea18c292cc1df03f9474e0ef91d2a25b3bc489f925922593bc69328411081e3bc2932d177083a3b7a920c5f7080a100401087030b05414693092652482103c82882051fdd499682d9263840a3ff2930ce451cd2103c72c525f8b361b5c2ee525d8326031a92dc14709ad496620b840f1d9d495e30b863aa4ab185c0f582328883152c05c8440a4a73914734841d1ba94946928913f08363bc2928c419083e3b3a927ceed2332107489d524d8a7a07148e185552497206443ec87f10f949261a282e12385491e1a281eb0c2e08cc0ca82bea48b045c0e682f50275490e37b814d0615490682182051fb148fe1a58709247b187c3ad523b8a8e0d2c385875aa47301141c152378cba03ac139522f8aca48bc30543938b4e01441c946e58e021d6a370c6e50e861b8291ac8910f8d48ce389841f0c1548c62b2922f911a22e444141e783ae00dc0f3522d8bd6181a915c5ed0c0d48a60e38136a44f0ddc30592219042224645488908fb748843ed52258d62048c169522383ae079a41fc83f244322e440f521f82d2026290ec017001e01ea90dc12b024a06da90cc65b0e1609d290bc597051a079a90ac6b1024612ba909c83f11721e72908c6cd0da61d6a907c6c90fee232c455520d8dfe13aa905c5450ac118362d782c700be07fa304c60d0ac61822904c12d240f049c0db520581ba036c0db44418c5e1102901c54b0c5e11121c0c36b0701472e0f082a3239548062a58440906321cc41851e7a3ce1f6a8ffc73f0c7623248fec8cb113147ee45c883e90530dac1c3478b8f1620a28fccfff23c70dac8f151f791721f6a8fac279021147ce00f8108a3df17b48f74857823206da3c9c79310ad222e2d283908f1f1e3c44547ef8f261fba415c78f105547c61b58384a3df223430551ed8f2e1f828f5c60b23d320fc8f3c8b9111947963b0863aa3c7167c1c3484381be04223cbc79710851f3e45c87ce8fbb22a43ee51e181c204228efc0cb23bb21ec3d4c8a10f51476e08e81210051046e08f811b0051476608a81130051475e37f815509d5475605180c8a3a7018c0ff51d18a8e0fc4220435986820d62347c29b01be09ca344c68f0ad61a228e7c2e705d60b745f951cda39a119c23d90e4a39b439c237910aa397037c3298272a393071c08b813aa1f705440aa8406a1c3472487d841d21c1472620b841121d9471e02d805f036d339e67384c309723392673ccf3096a339a8e2c46908f63dfa6e5d1c51b9600b40188e849b9747146ef80371b9547160178035007637328e1c1c506ad) (ReplayFast.packedGroup 6 0x2592957d20b17b54a9e05280c8827b0b6409e52a58ec614442a952a1913e18e294bc80d11014a1e075865d04e949d600680190211496e38b858f0e3108ee1a7823aa4a3076c96e522786c6489a6a6c1df1a99493e0ef932ca49b0d34963524983be4b62923c1bf24e949061729246a47b077c992523383be4baa90bd31325e1134e29f84d2a3ab1da495351558b1e48ca469c34124992346928924e919f151c98448cd8a7e4c0a465c41722a91bf637e923c870f0dbc1c348c9868e4b02460c545254922fe08b92ae91730d0495048b186c64a1a454c5f3252d228629f925a91170d94445487f8076485a439c771249121b61b7924084630d1c118422583b60892114c1db0451089e0ed822687df0d9c1f7481d838247522aac53d0aa90e361b2838c857f0d1415f41f383b207ca119c347046508be1a3822e87d70d9c1f542bb868a0aea15cc3450571088e0ed822286af0d041ab435586820d521a9c34106a50dde1b18376871f0d941c7439186ca0e421cac365072911561b4845489af14fc26b44358a8610d2268c53f09a11eee40e87ba9037207440d480d903a2032400c81d10011fae40e87ea8fb320743ec47ad903a1eb20ccc87f03311ede43f87b690a321fc428483b90fe21b23d5c87f0f55203e43f883a8017203c00547cd901e1f323d1c80f0f451e6e407879a8f2b21cc3ca47a190e61e8244fc8a1113d213e450884e9073228441c47e791421f9a3eac8a10fa9216e458885a8feb22c43fa48619162218241bc8b1106d229e46088be90d32304434485991822162423c8c1108d201e46088068fe723043f94885919622123ccc8cb0f31219e465886690bb232c42e484991962122402c8cb10091fde46587f6912f225c4534871912e21c2432c89710c9200e44b8802908322a4420479f91521e7a441c8b911051e2645c878890ab22e442a473f91a61cfa45dc8cd0e7d2226468873e910f233c39f488591921cfa37cc8bb0df1159644285649107220c2b247c1911215923dfc8870ac906663df81988f7b1ef40cc47bb8f8206623ccc7bb0331002e3cc800a8f2b1e5400547918f22002a3c6c78d00151e263c4800a8f6706fc29e855510ee23043d9814502de22fc377871710ea232c402828506154c7e2178406a6330114414430986860c22185c34306150c361a1830c89ab14fc26a449f8a82127a251c5410945129e2a084a68943150425044a58a821292219c543086510de2a1843687d30d9c1f443ed86ce0fb22a9c53d0aa5153e29e854e8aa314f42a851c58906471298bc54726414b8e0e29316870b0dac1c2520d8a8e48322b0c5450ac14b560ef92d4a573152495c52db86e24b6a941c5b925054b7e0e1929ea3871dc48e152b58be64ad293fc36f24fd4a2632e9288a5a7164c0f3521983c24862921c34324850e4e1b28392a4730dac91c51d78a4e475a11ec34f047911162a5844487070dac1c144e78a8e139a1bfc36b06fd10261b7840888070dbc201440186de1002347c1e10d1d10fe2a5843e887b152c21e44438a96110a168c34d05a10b561a682d485af0d3416b445d86e2117218bc34b062d07fe0ef81fe83f7077c0fd420183be0802137c1e104dd09ce0f0827288cb0dc4232445f86e2117a0fcc1df03f10eb61b683ac8967152425944b18a9212c2257c549095d0b3e1a682ce85a70d34169427783c209da138c1e104e109d60f08274875f0db41d743ab86da0eaa1d3c36d074d0ea61b683a8880b0dbc202440786de101a231c37108c512ae2a484aa895b152425644ef8a8e13ba275c54709d513a62a384e889db151c27650fb86de43ea2adc5450ab515662a285588abf15142af523786da4c7a912c2f9263148561b892d28b0316049714d378a9248524b4c1e1246d1f961a692248c1b077c30647d3808a478a0fec59b0d0d04f60fe81cd25be34dc3f2813d00ce085c3ea88a10ffa04dc085811702321f4c5c147e59a7634dc5f180ef06360cc4124823f04962e3456c8a7116762f7c0a281bb0c2e4b043f288cb0f6205bc2788968a5bf0d6c0fe4fa18a122f6a6a6d1d303fe16bc1ee4969a5be4ca24b2c5050a222f545ed854725bd1f4e5e6869f057d07f65f18b9d0eca0d041aa881511621f4c10b806703fa3f2c09c8fd10d1225947e9804509023f124b2cbe30d123f4c389846b1f9a4cdc7e441fd973a2f8c3b2834106aa205445887d3042e019c180811703fa04d40e381cf15b22f6c288924c83fb2ea45ce8be30eca0d041aa881511621f4c10c85bd042e019c0fe8fa31f4e1a244b28fa9008a12047ce496597c61a247d4871308d63e9499b8fa083fb03bc1808be3173a1d941a08355103221fc3db82c912ca011408183dd15b20cfc2dc81fd037a145c91d816f028e2f524b2c301058204b45f18b9d0eca0d041aa881910fe1edc1a68be30d122594806900b0e26401c0c1932a92cb1a245f1896909e2145c23e8ad91aa205dc07f896492d30d34995818302ee03fc6a68965822e0d344b4896525be06dc5ed9325096a4c3c5e6532b81de2e7456c833f021206f40b780dd028e4cac18b53378306478299ad06b0906412a999c59b0bba4cc62b98686a65f22c43e9532d82324bac09a486390fe218a3fdc8b10ff54cae3858bd4a65314445ed5327825e0f82992c05b263a4962991c1cf02754c860ae920c8477)) (q (ReplayFast.packedGroup 6 0x1a7430d8884a6c7045c169535d8c2a4d8a5f1c35926d6031a136c70502ae09b418b4bdf848a4d3431c4bdb90ce1ec25cec7190f731ee446340db97c60cf406d4ad9829a1bdc18640db97be2f6c56c850b17be2f6c56c81bf2606036c5ce533d82e24cf40634be397be2f6c5f180db26b94e460a684d6a71f03fc014538d833e06b409a538b8b5e4e2602b9258a70f1edc3ff5385a656155206dc24b01b5497692e8170a70716bc92c53818f7220f29bdc76506b12f7e06d818d8f02259206dcbdf031a036c9bd833d0f0d4dfe0aa84eca6f706345ed8bdf15b22e747d0c1bf26fd3b3630a843497bf0d8406d477980da03220c6c18d179a1de25eac5b907592f362958bc38392156a5dbc1a7019d1de65ef80db0f0a2e743bb8be3031a2b640de82451032204c41d87b7114e1de45d4c1cf0ab52e0e0a3850514e31bb426b477989e214745ea81470dda13540b784792575063606d8bb7031a2f6c53887791f412cee1098e6894e30d843c3418d976e036c3ae8bdf0eee1e145f18b9d0c06063453881c106b2204c40b88a7113e18e439c85130e3106365ef80db0eba1d145db87770f0a06345ce8be30c062cec5d485c90c6e229440d835505b20b845c181171786144c8cc4bc38392060c09b4b3b8392156c5ef8be30c0614847668615178602bc900844307c60e5c5e684f10a422f5437684490e32134441d88c4831b2e745f1860315b21464122881326f6205a06dc0db067a2b6459d8b9d037a06345ed937f8a164c0a9bec0a50c2a0324109863aa6e70fc4276529380f24a4a0c6c0db031a4dc62948558a6d3164c96992350c152cee19980da866b06fc9b440db831a2f8c06d833517b62cec9aecb9d251b07142849302971b0fd40454b3b8662036a31ec3f108810cd60e4852b0abd036e06d8bdf17c61d8456c896517b614440df8555260621d443d8b9d24f6227c124823f14e22cec30b9257040e232218ec7530961063606d818d17520c7431e8ad9066a2e749b8936f17b518f65ef8ba90b920ccc5ce81bd0ede091440c8811102e1eac402889f0c6e495c31d8b3b0e720c9c5c68145061a4a74120935d14e118de31e87330c6d0c765ef818d175217245db8be30ec2180c31e88a31136229443e88a710364dcc56c928d17b614342aa8719038a1bbc5ce831d17194a365db818d17522f7c2e48be30c061d8431e889b114e229440d937315b207243b08325171a1bbc9468718a6e72f7c5f186030ec2146438c86ef171a091418d8b9c848b06f49bc418d976e2f7c4b28bdb031a2f8c1228ad9066a3e865ce81c526e509160df850f1f4106363b686030a1a4df42aa92df031606340df81c514e22b645ce8079063a49145c68b830dde1c6445e927b24aa091459d537d90ee21ec9bdc8a7113e4dda9bcc76f06b14dde38c87390c714dd6064936b8f56206206dc0db067a4daa9b9c50726054dc60e2877106b2206443e84c10aad4dbe2969308a6d72b644b28bdb0a164daa9b6c77106b14dae56c896517b606fc06d8fa1a6063e829b4d2df26cf49cc0b853038ee24c0a9b2c139022e0c029b1c0a508694d8644f863aa6bf05c49398554871718541c58436a6bb01b4065534d903622927d0c3331739036e5f180db269a3e829acd34f0aad4d3606d84f1269a4c260e4855e81b74d349ac80db173a2f8c3b28325171a4d749848bdaa6bb2f8c3778765038e4d7c538806d03820d6440c88130f5620ec453871926ba157a9afc24d04822f7c59d855f0c2e14842958ecd176d4d76290852b17aa2edc0a684d7082e032a9add2c700f54d66198934d97c62b6428b8ad917c64d345ce8765037a0d6440c887d0aaa25945ed5357828e1bb49aac44909a94d4e30a863aa6a315549a7c87d11454d365f18ad901b6092453881bb00da08fc1258b3b17be028c3b085c924ae4d2e4b380c8a69321243d253478b92495a9a2c61d04654d0e2d792d48fb31f64452534181924cfe4b3863aa67b1ea43da533b863609d299cc6ed09a94cde45388baa65b06b409d532b8e324ca64538876a64b4b7c990d1dd019125960e7920a81b72f8c06d8b9d12ca071c9058bdb0a122f8c3b29309838a4c0a982c1c9241525965f180db173a1d9456c81bd12ca073c5ed851126070d64978c81910fa1552975c8250f7d4b763f187c092cb2f8c56c89650eca06f41ac881910fa482c2aa8bdaa5b310bc21483f10a69036e19880daa58f014c02a81b6a51b13c42af413d8f2a1efa06dc13d039a2f8c5d48ad912ca482c5ed8763037e036c29e807914e24a3407781370216045c08c8b83179a0d1434f92c6a3bf477c96f52c7863608fc1258b8d16762f7c0a286ef0146185c960c19911114a360df831b04962e345ef8145260a4b7a06dcba9039a482c5ed8139248a49bc09d8bcd01b6045408480451a9a12d49468dfea55f031c31c89678f5a22920f6c623088504f61ad8b9d05b22f8c180813d03da071c9058bdb0a121d9446941ed973a0b645f1876515b20cfc4b281ed0262234c95749638c46190a0f6cbe315b225940de82d90eca0d5440988a7102249ec40c87b703da073c4698bda84630e5c25841ed86062b6408b834d12ce258c09a80ef02de064c09f81470282050c5ea85470e1606dc18b82c501be48ec084860f047200ac59d81ed04621e443ee82290dd617b438c496589e2) (q (ReplayFast.packedGroup 6 0x167ca84847908da4652a87c083082e0252a84d5091ef5543629881550a75542e298853b02aa13baa84c46b1ee5541e1418f4087d7020c2f583eaaa0b16941de804d0721540e16081fe87d7105c1f55501858209caa7fc119095953f61d994fb883a0ddaa2ac6b128a953e61d383af00b20f82a7bc0830bd6105c8f583eaa9eb00dc0188dd2a9e71944a78c4d925b5345e2cc803f2445345668a8d169a3b09843f687c29a2b347468a54ef854e1a220f8c1d903de07c409e4d1d89063472a76c1bd27d153ae20785eb0c1553a606a80fca9cf1f2c3d780fca9cb206c45b54e38ed61b1445b881b06ad53863b58356a9bf15a42bc8684a9bb502445454db8ae615ac2f054d986960d34329829d04e1535e2528389088553561a5834d053e50c2a69c24d0bbd4abe30192aea9a30d3c1a48250a2ab17b48aa5235a46a181aa5dc08307d535566aa94bb291a1d643a4834f069249e43218250a99f1f843d0949aa99b194496554cb90621efa6cac7db06ed34f66ca858d0b1634f26cacd950b32353aa64c0d90f11531e26c845ca98b00e41bb940b2935530e138826f0ae6006410054c182120cf434654bf81020252a5ec5ed110552eea5c8d549b9300444144dc38f2a1f2a6e0d4bb1b92370c35d8dc09b931afc35e8dc8a97735f46c086b91b0552e61a6834f258952de9bd94b5a7ce05baa59c59d26310e362d2838ca96301641d64085810a17cc1f654af81060262a56c365009a1e52a55c6510d0952a62ce837ea94f03ac32e8276a94b0f54a51c043070552864488604a93f525c04a47e789b214e23dec7e70f7952763298270a937020404c54998bda3b5aa4bc79f0f8d52562cf8384a92716b41d6549187aa16741c2548f8ca24b6aa46c34d069e522e02b81f8a9130d0c377888497c707045f1517b88b612ca4dcc371135a26d44dc89bf08920f9427d917aa79b196c9e642bb8d32095416f82ba8e331bbc38c54879e9a44241468fc6a90b02440dd8170a907073c08c855f0e8612c2a40c697097e1b02a3fc1d10ac1507e2de941f07b94f3e05493cea8fb046409a547b83260322a3cc087085150de0e180a5286e155a1edc5bd07b551de0af870b09d550ae3b1942aa8eb1df436f5473815602b401453098efa4c22a38c151029e51be03a807100514fce3bb93f2a8db4dac1ab546b828a51a6377830a9183074c46054678d5e0b5aa32c76309ee1552a31c1d1241551863b8945ca8bf070c9f2545d8386155aa2dc69f02220afa404c7fb1011516628c8b9ca6cf4d9c2a954578b8e4d4aa2ac1230965460634b86c4a26310344659131083a4602a29c0e901ca06daa28c5c90795513e286850f09ea2c92a26d363022e0a7c09b544b8dda13f495d54498696054c0db54258c5e02e42214b8d81662e329e1c1112849201e186880710254db60e2936ca7231bdc9c853a98a464ea29dcc14709fe4aa2950c5190c061d840df93b925424e122f2c1bb0ec202449e145e38bc6159c2f254478ec2070c28493d4a4bb06ec3d587b724b9510e0489442a88b06ec3b6850b27a9510e0dd93b928834774063543f82221a7c0cc87ff057950e6a1c815904dd50e64b4943904e150f60df93b8a8771bb438c521984ea486432e84eaa873196c27553298a124ca2a1bc435109f213c43d5435859e1aac13a543384aa490aa18c0df04dd50be09184b0a6534aec99492dea85b0464258542b8aa650a6994871690030af4400873ea70b1d8c9c2542786e20dbc27454258d3e0af2a0dc3f12835508e088869f258150860ac81b6a83f019c064541da6920322a0dc7410e8a13b40d39200a8331bbc3768c34a82f1ee40b854158f6e202a5cec1450dde2e740b852a190f61ce495047b38a221ecaa09c1190461504612982d2a81f051c26a540d834e13b29e4c437086a16949e483ec82930524185540b8f46209aa04c7950fc105060788140a76307249d8540780824b1c0145405a652154aa01c04307014dce37f9372893720ec0a386ed0332126c26a5401873610fa9f8c7711cca4fc446953ff822e04da9fec77712c94fee2b485790d154fe64308878a7ef399c6fe82071c1d4fd62cd868aa7e714a42af53f1841e3fe29f7c86910ed4fb60e4852b27614fae3b693d4a7d30d640b893e78f6e20629b8c77726e14f9605280c6a787180c9e1536f8eee4dba9f1c14f02a200a29f0c65125994f7e434884aa7bb17240369340a7b70e2421b53d98c164f5e3d18894a7ab4ed496f53d38d521d6a9e8c3e5279f187421a53cd8cae1d6a9e5c81910fa155a9e4c7970f7d4f1e01c8098a78b1e243e19222a787028c30b92aea78305140b853bf83761a749dc53bd8146031a9ddc75304794ee628893b78ec615529dac87b113e1ea443a927b0146185c92b88c9041a03229d9c1450dde0c329d8c7810abd215e2a48856a75f1d941ac8719275b229c40953ab907221ea9c7c103271d4ea637f815526e54e9e0e29302a6b34d6431c53a58eda4cac96f53a387c610d25efc76f17bd4e860c98be2a73f1f34413539da3ba155a9cdd27b0f494e6608d82d48f371e6c44a5397837a144498153958e1613ba0a0c14102dd4e4e34f811109491a763778145068614443b181bf0a7a21d443b880524e2229c186830b02de05c438c871724b602042f6864901aa0244303888d23ee1fb4441822704c2) (ReplayFast.packedGroup 6 0x1a2a363c6cb0e621b1ab1bc2a7255958d623c9188a5e307143b8850d25e20b9c45c562b8ec658aab19c6ef2c6319b438b56298cde1da4b14562f837e2922b16c52309d958ae286854eac53153cb13c87910ee22bc45386c52c4b1cdc95f5623a59613bab10ccb70cea2eaab0fccd90cea2ee2b0ed19122720ed48b1561b8dda051c3dcc7170f7205bab0cc67701b55016a028718ac2f144c33b871cac2b441487883b521c5584e2e583ccac23149c9bf5529aa520262b01d6030d89583e3b48556ac1b007c00c80baac13048c16b53078222128a86dd3070aa93cfe86d8f3f2c124052aefcf6b1ffe3c4c1428fba82eb05d4aef560b84ee0ab2b04c285051a3f02b03c7630a12154ab02c4ed09ce05649655603914e22b2b00c76d0aad57fe3b6854e9e7f436c78d4f119e7e3c42afec3c3077a3f52afdcdfd1fb20f0c7fd4ec7872e18c275fd0e11d8e3af42078ebe9b8703546e14e5d9d02397420b8ddaabf3057c0ab8462abef048c16a55f5a3ee56d2af9c4c50cda1b2aaf8c8af0d855286a5087c681874774061520fa41e516aaebcf2305063cc28dbc0e72bad38c60de88b89bdf46dc77d841d22993786434881282eb37846f782811c6105ce0b9818702e91ece3b187b2abdf5784031862f2b3557b61728bf0abd7017c0ff4fed85fe178a7dcc2851e153c467f68f11050a3ee27f9d28705ad3a867f18ea108223fcaaf4c0550965026e3b4809aabcf148c39655e59fee3f641e08dfcabc7057c18b55e180c64962163c05f058d577e6f08e06abbb0d5ca7286c8abb72e6caa38bd8abb31a648ea55d7861e09d2aeac75f0cde1b12ae9c253052157467ff827f1f75573e1428f98858f0b1c0ff55cd87663f9aae4d5c92b9a37e41d98dfaab9b0eec1e08fd4ab9704a42585547838a551aae4cdff1fba0edc7f453aba756155a017c02f1bf120e641c88b2ab8f071404d55c581be09caaa3c7712796470a04dc4c72a8e155a04bc09b0002025aae1c3d300b2546aae0d2f90aad56feaa586c89faf22bc44e4e999d323f5c20b8e969d3310742078e98a3073f6420e8e9a9e0f45748c184111e0d56f602c83aaab770354ab85595829e03b2a1fc541287d55ee2fa931ea44f164491351db8d52476a93ec1c124f953f6279957aa91b00e4a7e51d58ebe4752a26c2f128994926a469248ab275654ac955878386561a372c34b0dc954ce2849532a9d71644a7553d181524f429dec1c127794c0e0e19302a6af13fc9ab44d389fe134a92ac34724a956de2cc95b6a9eb00fca7a517b8d5245ea9bdc1bd26f54dce2919372ab73073c93648a983b622a28ebc54723ad56de01f8376aabb162caae55b5810217b411355b389b2101a8edc57f0afa476c014839f096156c69028108ab5f0fd4059843eab5b01042cf83d123e150be358942eab5716a42d5875aab53194c14e868aa94b1674a5251d589864752ad3c699057956962aa884f086d568e0aa84eaab4301841d4559f834a06740c2559d8bea1022acdc5b10755566602e81b6a4fb0d4c93e88c89c87390cacc9595077a44f2accd5931c89390eacc95931c855666aca9126aa0f38746ea8e69253a37f27b5cf6b21870a0414690d09ed7541c7bd4f3f9e7e0a0c1408f6a9e7f3cfc14690c2a1b7566486d828d1e8d566614182811f25565e8958283215d56561e183b722cd564e73383b51ca536066aa820704063602ac8d3cd04e9563e2a580af036d55ce25e9572ab1b2dac0518ab4ab17095414955898c4e160aa0dc51d07e2506c2af819b033e13b43a69200ab0f028ca2092de91a71dc44695585814a185421b55838112138420355818ee61b6a467c1cb119e51bca10c547284155fe30a952caafb0bf409b4d9188da12142418d911b2d55ee25a88cd27de1542abcc1bf02dd55de0e1946482e306fc0b85575837a4f02ab9c769230137262b58dc8aae31924130556f851a0a1469a5565aade5594696556f81de343a6d0d2151b4155b614e8272aad70bd409b4d91a42a3642ab4c35b0601559e15781feaa270064a8955659b4e12142368da1242a36eaab1c2c1060155860d181b10269539ea739222a3bf070c8ef54bd83b6161ca5e4d0f9a8a343c6964db1904e1e8ca5f4d0f9b62084c1088d0f025e35daaafc35b04a155761e188b0aa77058ca9d555b830615142a3953caab307143b8835724964b8aa05d40b06ed555ea918da0aaab02940e1939da73a0322aa9d5231b21554606f827483cf16340f3554f8f1e1732aa6c65301be0a8c13a554b915e221aaa4c79110820faaaa3d2f90d9155162b98272aa870c0c19f5541830614caa9fc65304e954f63958534aa771c3c29a55398e661552a9bc1bf2a6b54ac2aa55338a92151c2798ce88c8f035c323813caa631dbc30a81c12a5f4d841ab552d8eda4b7ca95d34f0c7554a63cf8790aa4f1dbc1aa5361a6c2205aa92d3ad0e2d548e2a485472a4148563289214aa43038422f528986e24a229f4c05907514e8628c809103761d849d093e897ab018c5ea51d58a7a142433691d525f21b12a8fc77b0dc51b963ba86e4976f066c5db4df58b5e540a6f0cde105060a146ef4de19bc20a346fa551d86065262a8dc5ad0755544602180452a22379aa8cc77b0db6545e3a98642aa2311e4a8855158dfe139aa89c57303fd21fe0eb887eaa23010c7355509808a)))) (q (q (ReplayFast.packedGroup 6 0x13cc57857578b9218dabaad74d193a4402ba9cfd70d815d4687183bf220952362c8948cae0b1664b82569d8ed25a72b47c7672d1d58463be946284cf1aac13355f78dfe5842af4c6b12bed57862dc95e0a2f704748bd449b8a7e126aa60c2ab298126e61b789b899430164af44c9d993a32bc25a8ca0ae9f3014ba78c54980b0b841768c04ae9f0b945f456e1adc25802ba6d74d05ca0bb45f355ef8b6657ba81dd1151f96081c81d574d97fe0b84623574b8b8e172c6568ca709f22c12ba4d7490422082c7d15749a012080c83357478b62160aba2d105206e081c7e35743a20e3b0420e90e2ae831da42a94db19b620ddab9fd05904063feab9ec20b04223e92b9dd041040e3f4a81ed03d2232081c7e649e793ce32762618c9cae7313740b05737843a4cbc40a5735840e3bbab99d731224e0ee489e559b80b2566ab98c3b3077e459ab97ceeb22e6104489c572d9fee41541039190a5cf4b9c593572b872e50ba7c2d2172626120c2348f84ae5311f423d9140ae4f015cb805725811213940b056fbae4a5bec78f572588ea123478a57239e1e3c941038f60ae4300f401f8f1283e701440f9571f9fb25c768218207227946fe8df9011040e41bab8dc1d125215c56b8a971985c20bb460752dd8b6607ea2f9c5f325ba22a29a8c76d26a218e271fce3f1fa25c647024e3f9c7e5c641018e149c7f38fc102903eae33083c1048fa6ae2f39dc70882071bfd498e20e92269c3f4a7470f5069a0b6498c734500b9cf241a4102900a9e973d2c8389013040a3a027a5cf4b1c0a081c70a4f4b84263d2ab89d71326f15c5663c82e517dd5c4e9a696d4ae2311b423f91ac9eff121423e846b1efd5c3e74f82051d555c36107820520815c2e1048fa8ae13373c1038ddaae0f3a7c1068e90a73f400c78c847920213d3e23490049e973e9c10690129c273d2c7aa84751e9d382e68b939f2b6d37c6b778e0b1c0637c41058df69c17382c10882031c25382e7058e3cae0b16442c59012ae0716342c9859922b15c062d99258adff16cc11b92589c17081c70556fdadfa123423b9110adfb43bc23c90e4adf711dc8024e099c42081c70456f99fb63c3c23c8fe485530aa409a4c9d89723272b7bce391f96081481d56f585da30eab79ce6304263fdaa9ac76d2a695bc67318ff7040a4152b76ce0f2dd95bbeb77821504124162b77d105041a40da707d6ef1c1e37f2b77c209041e3e7ab76d0371f8e081471b56eba20a40dc1068e36a7ef5b949fb4e0f8406383ab74c5cb0b923352b73d6e7041a084c7cb56e79f62081481056e5adca08341098f9eadcb3fec1029058a37710e493251b1a3b204ea739c469090239ca8aed1b1229e45742359146a36346ec2348481236146ee8dd8475234d5a9e32e96a6adc700ec6f153d98bda02049ec809480970134025904cadc31db4a9553618ede4d8412256df828a53b2b6ed45308bd5b6eb0085c52a555b662e2863aadaf1dbc1ab56d58ede18e2affd5ff269f4d3c31b53598eda4d62925c1c50ee2155c925936cada712d42618a20ada31a0436e56cfa69a4de2b66c19d035a033ab65c697093d5b261b6836b07b95b1e1b6836b07b15b1637681470a0a1352b61c56b04e94a5ea1e929727655b060e7874524153b1e2d88ec6ad7f06ec2789654a82b490ca0a93b8ad7b19dca1555738ed212f4ae09572ad7703e414b55a7834a06b404591d8a6bf569c0c8830aa267070c9af51318cda130c284942a919712f4aee440d881a44c4465841f083644ca9afc0910a1e4d7ab5cd28728a95ade3018718a5db4bb42c1569d8ed65a72b5ad4e523015ace88286b922115ac688091950d764642b57c6ed183d5ab627b8af0ad5707142ab56a9914e1c52061c0c30aa91b1e457866f0d8d5a9e0758462ad4b5724144914122d20edc735560b8642582ab51c7632b49598633a9660ad43070c04d55c78ed6571a8b8c3b722e15a7e2f69226ad3b1d7c63d569b84d20cfaa02c51128095a6688f8ec5083a43aa9d5d3ab07955a5e27c8c4ead2b16c41d74fc38c064e1278ecf1d050a3f0ab49c65304e55a46057843ead1f1da43b58c76ad1b13e46394f4985063d22aeec76b2bb95a2e3018c54a2c7398c89c83b722c55a26731913907864642b43c5b1074d5a167b68f79081e3d62b41caf909f231d2b40c2e917fd59de3b5876f196559d6b3a84b92ced4f9e28c8505199105ae0de966327ce05aab3fc5f5080959f6073830f04dd59ee12a93c2ab9756f4ae55679a69e57fab3bc4b7188d59d663584c5187d59ce2859558ace315fc231566f84aa0c22b36c28121b159ae2de86c8acd353e41eb566783d6516a9e8d3d110a220622d4c5a90bbd599600d83aaacc706f41ab426785e2099ab30c8af0d8d597e0de88b929ca3e0ab2ec5730af218c2b2dc19d095d5966a448810823f0b4c168811f24b11ee628b87b8acaf567421456278ebe06fcb135655828a4aa2b29c1df03c20b42b13c5110cde589c2a95651a9121bbcb27c8bd0e2d59362a093570dda22ee43488baac9716a42ee564990321edc98655898c5656227c1c75f0cda1b127b1cf8308d23d8ab23d42d2b7a56e2b22c5350859590e1b8836d095559060f083710cba160ab1fc37308514b2608b82f92591099e1339362ac7b0a147de563b8dee053426a56399fd60edc7f046cb8ca2) (q (ReplayFast.packedGroup 6 0x4fbc26b4807848a0514403587d8e6e0c2ac3dc3f72c095ade3b096b6b0f3159c2b9868ca69f4d3c96f587785da470ac3ac1eb0146185c464939b019161ce17b98718d4e1b8ac37c6172a571db4a9597b4adfb136c22e4e13adfa384ab38d6711de5587eb0c961eb0db26b44d48028b0d7171c10e586986d644b2130c0d904c159c68a0841d2341590e89e841d233949fe3a9972705a943eec2681c924161d0c03a90fb0e92151408c9643095e12c402c927f01d259c49f15867ac7242ec1408f64b0cb10747fe50fb80f243ea77cc46909023be2a4bc0372446525c0495863a816025ac30d19322e6105c775585f8ae215a42ee58138aea15b42ee57a38aee15bc2ee527f819a06da87dc1c924161d245e1852b309a5d7c9b7854521f649fcc09836f019a5e8cb6e94031f0949fea01912d30bd43ee5e1852b0392482c3a4874528fe6134baf936f0a8a500c06685e321f6604cb6e927eb0270cdc344527fa4fe4654b749812a4ff46e48a68475234943ee0669403225a49fc2b8840121f6110cac78bd530c149fea01912d019a0904a589389302249fc0db986182525d24ba1585fb0be321425c8c8cb0bf12dc2628cc4b0bb34dc8e9585ba85e5784af4585985d219bc14958578d4e0b4a8d3c59d0b5a0f3c2f0514f86960d3414d826e9f170104ad8817924353d8e7b18f8b229e11dc8d34f639ec6120c2369146b09f17b430553d7a7ae526aaeac1db01021e229afc5490a960f3cc2747f185be095434c86ef0ebe19bc9af87f1115622f4ac595d508fe1c5a9afc7f7100a4d7aa15c511037e50aac2ac4fd1199503e27f940e97b713fc9dc8bdb1199217e434885eb0a70d3c316875ab0a30aac1538136a6cf06fc9b3584f8b5a0e9ac25d8390b3e156c2ac819b0efa52acc25584d8a422f0ac1cc7773071612e27587410ab105660ae8158b0930bf43465847823261160e38134b0870554c20c1c70309505ea0b8716b07f1c5c9d694e0b07b1d0c95c583b887a606c90058398a3e1562c1bc829225960d6463881b06b160ce2d694b084631a94118580987ae60241ef58318b36190ac17d4e50d8560b6446922ab05715bc2bf8684b053167c1bf58278b361a12c12c65125715eee3a287432f75608e17f8250b0431d1421e415982b200a2c0fc2fd027160763bd875b2f161c1ac0dc1a7087613bac0cc4ad095606b43a98442acb75d7c352965aaf4b5e942c15817873218ac22158158c465d9c3ad433b867614ca259c43d087e1d4c0d684b2a81b10f421f874d28194e560af9394b02732343368c8e8e0f1c0c3838582b02302bc221580f808a47c2c06c5ab0d52160ac05c4d92b6615e422e5809808620a241fc03907d220fc1bb58078eee518ac02c183053e0422c01c77b0c8560063bd97ff8d4a1b6abfec04307a25dc2aa7c6b92a9d0fa62a1853f07d10e362a1854107190fa604183e8aff7038401452ed86d60de497657f98f0215621c7c04d071d5fde325845484c3192c13057f589ba118c22f97f38d5250b2bf8c5eb07d95fbe30a850b2a6d5fb635a866d0d1246e29fcd60127f2129230ec0a90c3917ce0ed85f2afd719ec33f9588afd30d34353875aafcf1dbcbcc57e580c65f9abefc5d50b9e160a8e3d1c7040158e6bef828d05063cf275cce9d05063ae2afed7e52bfa58e2bf3c5b907555f967018df9076a37eabf1cf3f07723c42bf0c6ad09615f7e78782851f6d5f760848134afb715c42b485e0afb34f341385621ac325882bebce2b1c4e0ecc71257d5ac32290c33a8970ac3319b4b0c57d38cb219543ad57d18d521d6c32c84b29e33121c2468f18af9f16bc0ff541584aa5052be6c64f0c9a1d6abe5c2a70dae4ab2b5ac1c10ed65ad41ab54298bb6190a3bcc1c10ef14d163b185090cee1bbca14854e9aff02a49a24d7d9afe35f40db57c9a4e2204c1a957c78d461a842c157c587125092be1c6150c7151b60e0946ca217442c88b847521cd5f060e080a50ede18549a057bf85fa178abdec2f924995eee1cb8231035a110abdcc5db2a3d5edea87921307d551b6a3680c884af095c15e57b38ba65ecabdac76d28b95ece2ec86faaf631dcc39657af872e5092bd6c5c70ece028c92b91fd24a95eae3b3945d10f221ec457889f0d825ea639d863a9f733a141428e929f573ee47d557a78b264f62bd2c021080d5e8e90d94710af643eabd0c67b2b015e7e853911705063f2abcec6a509615e6e3be8558af33185c05193dcaf2f16748f857958cea19b45d557938b6a1d6abc8d2b7030945c68a891711cf55e3e3be855e82a3040c07f834f263a06dc0a8938eaf1b077c11e578b8026006c03d5789a33a4a7484b53bba7760b5abc3cf8d235211dc8a8578580ba0ea2bc1c617279d5d8e0e08358adb3185c11991fd279f1d9cb6c461d8c3a4f3cbb18232af0313f422491ac8267045c099577f8ca21172bbec61711095dee2e286c8accb15dcb32577980f6014c02c8442aeef3f5c31d577580da29cabb9c3a7075a0174900577180b201eabb7c04507015db62fb8400aed71d343a08642aed317442eb86faadb71d9cb6d4ff3824650bc69b95e11fe54f2e3b581c52386131c9e557678baa173c37d5765822e0b5abb1c8510fd15d860e7975f8efa482abaec5ad07a6177aa9bc76d2a6d10d60c98434ae8f0db4ba3575b8eda1d8c63f57598a16) (ReplayFast.packedGroup 6 0xdbc1b885631fe24004477897904e63ef412a89df099a401cc618991804e0054c5b48efad8e158c4a588ef05ce49144d648ef86e2400423a8fcb06e240044a5835b135a11dc14b87f530d22054477936d2a4e278ca3f89e48ac75b1c72d894b1322604c864827b0506084c1028f6f06d64454833835b263626b477d8def213a08ac2b1986986da0dc4a2a89dd05f25ad44f45813ad8e396c4c88213041e08147b791150582419a7b7c56d0aea177c2f0824326365ef24c8c57d004e09cc864857d004e09cc4bc894b0ada0dbc1b8828104aa277c4c88f171ede3df426698131f0d26464bc894b04aa277c1418027002a0dbc1b8899122fe46a426698b7236926464bc894b04aa0ca64c8857d004e15b400a868d0652042272dd6c7129615f4013856d06de0dc47368e5b1bfe61a44bc82731c560a0c12a8e7b13be1334c098e74b0d337fcb63894b0afa009c2b6801530d238ac14182811cf653046f55869ad8e0db41b8945513ba39b42be802704ea0c0c22489deb0271cac34657878c2e18544f9c93131f627cab87c5910c0e488445857078e961d0436f56db822e0be4991569186d60dc498997869f1b3e3423b91a8aaef0db41b79690aa2b070c0635441838651042aa53f383864d424d6c36b06de10a472f89ac8047090401153df8a3e271a9acc36b06de10a29a0c767014a18542e393409f7f0b240ff49df86de0dc44c8939513bd3ae6b8382132e1d397e1b79868804708fc01149d9a0223efc13f8fcc939f3ae478149c786de0dc4a8a49bf8c2a4d6234ed43d0f661a724dcc5170a12247a4dacecd27be2282011c243004526961b5836f0849243e07c86770f7123b629098f4889b131cb6d410f821e113425143db86da0dc4a7f4023b1f626d44e7861511da02941b5836d27e6008c4ec8761137255dc4e389bf121e03249ee87ab134a228c1ed863a921f06ec5e6890e937f273c4ec876106d60dbc4d686031c9e397cbe1841111461eac06249b9a7e626e44764023a7e6273c4768023137e63fc4dcc06d2d8e2692011d3f3139e23b4c7d89b506d60db4011806d134a4ff44e383dd0b7a13ccabf40238996273cc7d89b5014a0db4c8089c700463b3442987ad019206ec487852d179a520c4dc4023804e0074011801507ca61b4294836b06e23914730846f1cc94fce4e788ed31f626d4052801d002a019c03d981313b263fc4df9901138e4dbc0e793f3121e26b40dd83e501924d247665901b1fe26fc0e180c90f5221ec27992deb1ff0dbc1b895f70dfe243c27384f10a46147c4d689c731fb02448ef5813939e63f41b5836d30260f5ac7ed8fb31fa26d2c7dc62f31f563f603395772ec2271aabbc0a5038603243d4887b25be55dca1e84f1137e63d448758fb86da0dbc05c8444b1f30dac1b891a3229611d48da58f786e2130426284b7146e629c50e58f582aa509a901c0b9240563cea9f928701ce4832b27c6ed26ae1d7c33688672c9d63c62ed9800b1df0be49ff58ed8c064d42750c1c728913a6674c8ea0b1d7145c58858e9a7663082abec1192af9639ec5392872449138e3ad84e3219520e641c83cab1cb1a0c37058e385aa63862da86b12961637e90d8184b1bb0bd4af458db82b6022ac6cc76d0b8a131c9d558d7a27246542468f72b1ab06fc27c90dab1a7131c2e593aaa70b14440df9384b0cf16d435294b0ac7358e4c334f458ca21a3278bcf8d1e2e0a0c7a2540f8dee503ac68c7730dc5633e26c8534b0bb1104c2e58cdac12632e0758d36b1934a1c0ad921ab18f148c90658c58efa4c12c61cfdd200211dc78b58c1823a6292c5fc65108c562f604385f8ae071d4c3a286e29fc75c0cb828fe30b0e3f82c5dc67b0cfe160ac39c77f30e562e60e38151026d43961a780b1011206da7b2d0e508d643ba77ccf6508fa3d7a77acef91dea11d477e58b783060422c5ac5b50d4a0ebac59cf61090a456ac58c083012962be2618c50b15b0db41ce811d095e116c2c15173a2e6104477545638072020404a879d0f4647dc41382270ac60ddac55d2870fc962a63119694aa130e04a84837eb14f0464c52c6a5095d4fbe0a393ee8717029425d838b109e5ed2c51c1bf09f21552c50c5af31392dde1728b76b02b1dccc0a5451ac0221e441b9450ac1f070cb07589f97aa5092c4ec1172bd558263589608b0cf619c7f2589b89b25a9aa67d4cf29316266384831690130954a19880927856176c2e9236a18b107486290b0b12b17dc26f8406b1271754be350cbafa6118a863c4df2ed94316205841f082e624c8658f41218a4c643e9856b21a2432423594f1218d624e20b841f08166254008801f105215a4c4958978b3e1a32c4ad0c9312a105c20f846d218e432cc4790c4b12b102c20b841f0af215ac414800f3127432423690cb218a56cc86358918ca2623e26c8462af7b1a9cbde588d89721b22c45c50b11a54dae9b580c4aef71a5c25f977ab11319bc38e56b9ad721f929f7c1bf09f24a7c9f784d4b10f15a42bc868cb10b02f412858838e1e0cfac40c57908c54e8e40c88510c2a02949d1842aa7a715249e957fba79a09da957c761255d5ea611a925883170c3c13b40cb80825fea062c0c50316032a42cc767102a205c457889f2f521b220d0c1a1035e04d2335c66b0bfe1c5224ac553092a216443b541d814a5074ac2587f8aaa))) (q (ReplayFast.packedGroup 6 0x15f62518191267115763b4854e89cf19b48cd449d9e0e3b9c89a84171db110d6194885f30a90f6e34b88bb11990dc677a8ece865311249834015802a0ca21b7c5cb05ca5a821b6cf0b1e660a0c79c436b83864c82127d52526f5009e428883b07ca10d45384023828a03bc0b7401dad5221da00ac3db049e23dcbcd857d003a005451d89b9004628cc476836f0ec2066c1b694271451008e2be824f11ee5e6c2ae84b70b02278a00ac57d049e23dcbcd801d123e1574013836b002a0dc44e38a29089213fc8a280230902042434091ac86df093c47b979b0afa23b400e8027002a0dbc1b889b90ec2008c08482fd06da28a4a1384e7034a6144b83436d8afa093c47b979b122e007448f855d06da0dc4224964d093a45b247bc24f175215f4498855c8afb12d42ae456d85ba599a2aec01d1236093c2be856d06de0dc42ae8a1d1182073c2af89ad2f1e1d743a08777037a288c2738a270d0a286428b866d2e22586a2aec01d1236093c013836b002a0dc42858023021215748a28481055646b22aec015003a009c48d850b00460424127836b08d211ac15591568047093c1b583710ae90076127836b06e263d42ae9309003a286450e84f3004615d68e28f5f08da4512011c55d049e4c2400e88f7143a63d450c84f300462604082895505ba15d409796c68aeb093c1b58371221a11a48744023838e5ef4c77931b020a008c4aa82e711a50076127930931ea24ec082824f06d60dc425a8a2912ba112400e82f92f7a4c6c01182e7239a443200ec24f003a15d41b8898703fe0b744ca910d2006418409782051cdd26561b5837108f64b5c8e69045025e0814723493b849e4c24c7a836b06e212d48e28a2908923d6c23f91448abb24ec4ca855c934b1854b89455d896a093c2be856d06d60dc425c8f85146e15743424995896a093cc7a857d0ada0dc4082868b097228dc517855d14865f54bc0493b849e15f42b6836b06e224ec50e855d179a06345138685210526462338f5a92fb3d9424084692221253e0d281369277130c51148f7b1ee27722b0c5c723fd093e12788f70ac124d63b2946c926312e451b491786820d1c011893a91e71dbc31d48ed8c2a185c50898fb127515869ac8561049e12d44ff4561849e4d6447b893127fa093c4f49359031a23dc5058d9504a624d44798a032f0e1d8447689fb0dda150427884b90a7215844a7922512fa1a7c99b92ba91db26442a0836f06e24e544768995122e0d0c0a286ef097206ec5039225284625f24c8c0a5014627ca47bc36b06da0dc44c888f7134a105c4fb8ed093230db41b8899120ce104477b84991db927a612784b709725d844f449f789323b2a4d2c36b06da0dbc1b88f7c91ef107420788f693230dac1b68371228e1264894493186820d1c011893091ef0db41b783711db6126477045619cbe281a127c3db049d14ae3a1920a849f093c50e88f7123607242b0936f144e14ac4fb836b06e2287c3018f6322ba04144d248f7849e287447b89dd098a5d8451148f786da0dbc0c68a1f126a23dc9ac89f713222834c108964932306ec0488615014a4abc0638a270f4a4f7c4248a1907ca3b3249ac36b06da3dba127cd9504a613c426184c1144627749128981213a246c0df909f004626b449a957700f2093c50696c9143e16f4bf74935926a13c447b90a705fe04e41958990a14f028c03380c90f4a1ea40f5927b10f654e4119509f85c2234a84ec56d0afa0dac1b881831f0a1cac19b868ca107287c4fb860322b916061b5836d0b01253e1b58371262619dc082894ea0cf0db41b7837122fa12648af4ff1893244aa7dec14731a93df6897849922493d0ea5a976289370d0424d8f429edf01e41ec4f4390324dea79ec6a70dbd3bee0de814702dd396e37687650e2d36562be856d06e2365423484831cb61cac34682ab05423d0a72dcd95090211a4013836b002a0dc47c2980521a53656013836b002a0dc46ca8f85300a0dac1b890b308d642ea6cac57d0ada0dac1b8872b0d1a0aac1508f3d08da42ca4f2c1ab0eb525c635382d0899b47dcc164329899a0dac1b6961d099a0ec4194801d0ada15d400a897088ab150429f845493bf002c42283ee92e3534c03d44cd899a0dac1b7972e899b3fdc4ef897113ca133448b894f0afa009c2b6836b002a0dc4084868d01f21cac7c38f5d08de3df24f2c4cd004e00540849690899b253c194833d099a26962be856d0d1925c67fb89df134a0cf42be856d0d1a2f344f2897112ba5a44284899131f1279619484cd899a04bcb4849a593be15f4013856d002a04244d2868d2d2126964ef8015004e04244d2872b2d2113362be802706d60dbc4f2828904f6435c8bf915104ea56dc181881f099a427a4f2c57d004e0dac1b78d1721ce09d4adb8303103e47dc4f24d17a14e0a0c88b49e5a1ee4ad484149df93be09e41b78ff71a2e1f2c41291732b6d277e1b591388b03176c1eb45638bd6103c303432986d60db48b18328899b47dc95a43298652158c2c08e6312f215b4b6385750bc2398c17e84cc92f3252c83382052011252e109820d1f45158e2b18e6291df3654ada456386520bc4266d101041e3fda194d6c706d613347248fdd06520dac1098f6f22990ca61b5894b0afa009c4bc8273216a0a0c140825522a20ca47ae44cdad8e252c2be802706d6) (q (ReplayFast.packedGroup 6 0x72447881e103be25ec21a823d034e157c9b7930911821d743a08a09140a26a418b869903820b8c1ab96591325133611f89a8886b1d142ac424f8d3e10d20e8c51d0ab105ae521892d03a224040de816b12820c9c19c892b124e397c1a988190f6e093c48d8938849f05ac4a0824f26e224ba184c6ef028a1d940de937b2dbe4ebc4088813100a229c184830c82d7074438785f1064224ac3778901028a290c496876502d6093c0de863326f6206440888130f6e2014453830d0a2e55d49d78309a4b61334ada424f82d609341278a43125a074448088dd01220c244a087650be20c84b6f892a8be325044808a4312650c26521892d03a224040de8327067224ac49395751cbe5f22127c1d10a2a24020e8c16b049e24e40e884f12761093e0e8833d0a1225020e8c325125605ac19e83371282249c0e8824d11b907463778a43125a1d940e08d951026229c33b871682d705ac480833d049d05ae1278339124e03e4521892d124e06f449e876f1cbe0d5c40b889f1022201440c87b7102a1fd4127832712560514387930d03a205ac185828f05260c2437387390be2165c04088b9044e24e48fb850f111a613cb6a41d1948624b449381bd127a1dbc72f835710321edc9868255125207840ef84f1049e074408b92ef05ad22e6521892d124e06f449e876f1cbe0d5c40c87b7261a13c412781d10eee1cb2127ca431282093c48088b91267249c499893713720cfa499ca43125a06f46ca8813114e206441d87b7102a1fec72f81df028e14143768e35257e05bc26a893f050a111cbde98a712524f0c4994e6f8a0a3bea45cc941148624b41278901037a39bc45c8815115e074449e876f064224ac76582f105fa24a449f85c70d323b4633686c29d97290c49681bd117220643db81e1055a03bc28b930c9cdf093c480894103a2078416c82ad064224ac0a280ef148624b40de8517296d093e1278e5f066e249a72fca43125a077c17482db127e5ef4494424f849e204c453893d12820cdc4938a43125a0c94495876f1cbe24bc30196169cbf249c5e689390cee1bbc28492ba849f290c4969527127907460e88e3d049e0cdc480424f83a225043308a43125a093c49b88c71c69093e521892d127a07444a086610ede26e449586ef0a2e093a463c8c710364dea71ec57f0ade1a3271ac5051cb53656521892d03c2077c45c82d905b64bec49441d1948624b449e81d1067a24040de832706721cac393892b124e157c49c824510321edc48d4c398a1e4e9a0e8c1d11272290c49681c71202142c98181cb11b9074652181d104a1290e521831b12560ccc12583310492250449e890111ba30463778761028a06ec48742bdb0fa0af2521c32b124d277616e89dc9373057c4dc4a3b8ade15fcc24982a946f18a411e471d8ed651b238dc71d0e5e1c6a519c0152ece4ac2476c8ed28c128be317967e945318544c04a27802a1dec2ed9314944732c458185051949287e5ea98e1249927fe312927e935b1d4c3a286da8b771a8c2dd49a1a626485c7c28f8c932b005417e82ff132a26842b9857f0a9606cc3bd86232f9a5f4c9e686a10cbe15ac37d80b701664e3c3828a1909e21b9cc5387072ec20be416c80af013a14c44d686430846176caef8a1f262627fa50fc8d3171e1304c6b4a19833e069c0c249a193d228644d04a1d808601ea4ffc9ff0682280c67a8c3917ba2adc608814d03820954a1f8cee94071d94a92835493ff319c5cc8bef1842202463749a1aec2188c3bd82ff05fa190c00a8623015e02dc0d9854b0da24a642ed85cf0baa0eb421e85f72f4a5f7c37f981d00260e0c4d089eda2c6278650189ff0766394a4d0c94913c2276c4d092f113d9286600a89e9132a188c3bd80af035a067c32185db0b9e17544d683f32fbe004cbc5813523e2060c21749e9aec2188c3bd82ff05fa02bc05b80b3036606b40cf854b0d4a629c118979d0eb60e2421d89e9002615bcbc5947d25b647c426d86ff0d1a600421285bd002615bc8f8912d004a004cc3689fd11e2276c3b881c5141b130403693aa93d300540d6979d0742629c3bd854b0366188c352875b0462265405780b70166067c321938f0baa51f438397790022118a4cac6230ef606cc2a589e90d4a629cbe98995141a00942314a118ee251b2506c0150ef6152c0d986230eb60bfc17e8643140e605419f4a0b8a22234a503c0150e0a1c24bef49e9802a188c3bd82fd015e06cc0d6819f0a9627a432186d10bb6281cc0a49e98c461dec321801513d2188c17f82fd015e06cc0d6819f0a964a642ed85cf135a0fcc19f87052fbe281e00980252f165f72501ce4513ff0eec1e0912693f700cc91349f788fa11ec233914893e713fc28b850b19e927a64ca8623016e02cc0d9854b13d24a642ed85cf075a10f42fb840693d3188cc0149e385fe0cfa4eec7fb2cf5271e0df81bd03762a224dcc1e10e160c5a4d6c6230ef602dc21e942907592656311877b0366152c4ca92990c85030e0df850f0122030a4cac2ff05fa1bfc385833e930f00540d680b3016e04ec065813693031dbca97495d83fe4fda24ec677093925561de90de927738d41da8e3c92630edc1e190f286531a7c194491f8a525e6a48dc50b2ca9245e3b996d091ef20749cd88c891db477440e48bb8d4e0b5242fc67505d25ad22c0c20b20b9) (ReplayFast.packedGroup 6 0x15bc2bd85770026238c12881c106a6206440987b70f56229c4728325067a25cc4c6898312f64bc44c2979b0a4238f441497a50939260e377876527da261448fc6770a121c5a472c97511c607044a1890511ca25ec9dc8983137225cc19f891b123e2612472c02101224ef20b5c02103d623ec4a1816b11c6239417389750662092c18d8333120a26244b98c11131926c60a286ef121d239647d802103d605ac4a181df11ca5bbc49a802103d624144a180250026042407c8f53040e3c3249ac02111c6028c198833d12ea24d44c648e591ca0634010822b252a0942472c5bd004207ac4c289b112ea0cc4125831b0666241447287b3131926c601081eb130a238c05189b11f8d05ae01081eb11f6250c1268249131225d430b876f05ce0d5440b889f02d624626f9d6e71c1237ca76dc20b1f613a7601c8e9c9a9f35546a7820b1a713b662ed86a52a3d3b2e80d8207210d3ae675382071d8927960d489e4940306fc5004eb583820d5a48dc1bf123523ce30b88f286df1a641b74e5f8ece5dea41fc411107d095e0e097e6821b043412b4779814a1de26cac7712d552f7e32c96fc8317039c0c54a438dfe58b251fc6a12f41284e3b8975a941f037c8a74a09802a08ac010931c940b06fc86d4a018ec650124fec5052c3527e63af95f293eb06f49dc49f1a03e081470e49db8bb64fd24d8c205142126a61ba90b9218a3ad24cdc0af24012396010899911ca266c9618972934b0cbc128499791f625d24c9c22b3109253648585111385231e4c6894d118e24124a6c90512e638d44dc8982927f09342b78577127d2506493898c927f58442ee493d831a28fa49cc039293524de1f1920092675d2481d492f84123e8a494c5c70c75249e17888fb83c2077c97d48f182325e72452c5090a16275c19e890a882b1db430a933f28bd05ae2de863a804305ac121802088273aa4b9a8e9a86831deca1441c98986581a010c1c902d610d41a088f10042283c518892911f208fc4e181c1125e269448e8603067a28e2010c2410af610d40108405086a08fc45288fb1426272c05293a70ee22f8c209841522ed22963b6892711d2229430189d7067a0c9c485898f125b051489948a583be3ff482d82031149249e0ef93a726da205c44f84131ffa416c10386368827104c20f8ede91e30d040e4816b086a077c4fe89f1140218543b6824111e2070c11f89a92ec6206440b87ab113e4a9c9be892d0c75246648c81df2e8a24860ef973e9233077c2de9745041608447cf48ff814a51b21a0c16b047e0d0246dcfbb1f8e09f47894341839223fc1a08a3113963e84490434191fe24a40e4834111f223a47d088da868324a447f81c902d610d40ef83411362242c4e18615138e142c96f953710f616f43d48926868323fc0b584350ede5d8c4998919068213c49d14933839205ac21a892f1f42283a497c76f2ec6205c44f88190f5607040ef8615254e4df49b0892d841a3e7a452c1c3040a081c31b88a3114a1eac40d92a7238626c247fc16b086a15fc2b780210af60cf419b88ff081210ac27881830d1a078449693a72bbe251a496c1c903c2577c4ac48ff92520cdc19e81c902d610d4292892d11fe270c50788f90ede4e8cbb148ff8ade15fc346893311fe275c4978a16926714249d389470cee466a497d3a326d924b60e48a3113964a3451f4929848205aa46ed03f223e081c7e84889a69a549a1a0c1c9274e24720e4c16b04820722184c1c12dad07260e48bcd03c225943a081df02d61d1411e81a7062e22243be87850eee1d741218435305623741848919124224944858907124624142a186150682171c494430982d6090c21a81bb061228fc50b89d7148224ae30a890185da171c4c043098aee15bc0b581c90486177421a8517061224044d889d312ea263c2a186150b8e0d14494c6990dde47fa480c5170376077c122881910261eac4538901142a249eb7292a69203077cb19866d237e396c28e899691bb23ec47488db11fe23f447282450a2e4eb4b19430982d60724121840b1396248451f83091335133628e8408839305ac26681c891b33ae4b848dcc91733a9c74a82051ba122260f081df0e861d1416b85f1835a08f2296c2d70601133621a857b004210142b78013306d07260b5824102d6072412184cd11e210d44f889db014a280430a936f141208fc3b089a903824f72266c8f1086a27c44ed80a5122606ec1218a010c2a08fc4d4876f27b90726478816b039213340c68a00899b05ac296876f099914b6489852d141205ac21a89f10c2a06ec05288d903c2077c11f83271352264c1228819102e5c4c9b087ab10a2227c2de85870b7e4a9c766937d2dce08342f983391f32096c4a6452d82d610d44f886150376029446c81e103be1d8411f89a917be4dec9b085ff1032205c2de85c70b7e1eac428889f140a4a9c766937d00ce5b9cb77820d0be65b6c17e8f9912f609644a641c991e210d42bf80250ade004c0e485210a5a27e4504882908c61bb40c68a010ec217c411f89a9038227c430a80a50a86006c0ef8577314e5ef44fa83af12f61a7c1a291ff11121eaca0f45f18a5a14842bf802508c6004c2b788293056060c4d041c983924ec45004435817218bcbc641c983c2077c0e48435022e4eea21ac1e103be06b416b87430ab107264f886150a86))))) (q (q (q (ReplayFast.packedGroup 6 0x28e4439c2550cee40ca2b6c16b114a060c0bb849d0af6049c0e3833d02c6355401081e103be21cc40a88110fea1fec93d856d1afe231c471835b004208ac2bf87132a66289450b81b711eb563c4f48250918f15ec24e82d902d6077c7d48ead2b16408c83781e3083e533a2bdc49d06b60b640b58025002615ec17c82fd12ea250c46388cb114a0424192833d030625cc4c6979b0dde19dc4c285091405231e2bd849d05fa0be44a1816b03be23d44638f0911f628ea463c57b093a1b5c17e82f9128605ac0f081df11f20a048178213118e23ee19e80f9120923e647a857b093a1b5c17c816b03be3cb410988c7067a1cac482979b1e56142c4c248c78af61274330835b05f225d417e82d902d600844c6876506aa204493d8d7f12fe231c49a824d252626242e48976918f25d419f8303118d23d62bf80250ade004ca6048e3a05a0a0c7d248cb83c2077c4658fa9050240ca465c1e103be0a34ae748a583c2077caeb8f088af7232c4c5802102d6127416c835b13a623a4408927b1afe28540ef81e12c12045c16b8743114a0934471857b2e3625ea452c927114a23f22bdd463252615ea474d52706a628f40e0824d11f9232e24e835b02d6077c465830104f20ce415282a7131a23d4474894d0cda3ea2465c8fb124e232a474c1e103be3a447528e8711d23ab247ac1e103be3e9c8188f2f20ea23a606a887f0c923472465c49d06b60084115825103be078408b82d70e861d4c32181df03c212741ad811705ae1a44010822b04a2582416c85bd031a229447488f511f2071446548a5893a0d6c010822b04a206340ef81e1022e0b5cb0482d913b61d4c3a18691136e22944e1491985023c8247dc1df03c2582412697a3022e0b5c3a193f711c70934bd181df00f2518c2bd972c893b12740b581df11c63e6c490891912820bb44cb832b11f6250a4a0c0db124e262a48cc49d02d6077c4718f9b12420bac47d898a91c705ac24e891911c62504490c2dd05ca0b8406d832b13a5246624e824d2f462462471c8fb093a05ac2bf81e10ade077c4c588e304960cac19989892f46250c34385c7205e0a0c175912091c70084471849d131605ac115857f03c215bc0ef897504a20bb40e083530ed64094753903f24fa20544a6873b0c1e22bc13c828320821b0c34385bd11ab1dd4321449d82d6008411581e10036077c00989711242260c46a849d041e084476e89cb1d4a373c71e8eaa9dbb008411581e10036077c00990311c2a41c471ec27b00f6250c2ed8e098656094246ac24912ea0b9c4a188d5066e2414bb0939713091276010822b1c1225d412882e71286235419b8321093938260ef81e102d63e642bf80250ade004c195894304fa09fc78494c11f51272e0b5857f03c200942b781df00262534144828704f640cca608f22929b164c01b894325a60ce419b832b06421f2c3e3898d120a25d44b987a111224dec40888052766253405e824d297e180c4c4494d804208ac4718251012218cc915492182d6077c4909036927f1e743d091f70f963822490c92105ba0b8471e8249128e0ce419b89d7123209244858021049a272c30b85bd127e2534a9b89c29c7b237c19588e8924305ac0ef8f9f017a260c0ef8e0f04223b740b5801b002601ec49081e103be0f541e9904320aa40a480f905b209a38f4a464edd82d6077c7544e3d903e209c8fb87cd1c13526412a92d2930705ac4a0c1df206d0bce8fe925682d705ac190802103d605ac17988d586722502179c2f302d600840f5824d066e1276319827903aa249c0c688d5120a25cc47193bf13090bce4c1816b004208ac195825105e60bf4bd1807909390bce010822b02d60cac1288337067207ac2b785771c12177449f82f3130a25d44c6939712093826010822b02d60cac128898303be01e46f84c118b8e4d824c1c16b004207ac4c1892712ee262419b832b0c2e1724482936112e9260e2b785771306127460885e085e707840ef82f312e130460b5898303be0bf4b7649838036004c126807a893b077c9fb416b804208ac0b5835b130612740c68250893b260c24e81df03c2045c16b89e78e86518a4c1c16b06b6260c4e189e7049a272c3b680210c2e077c0f0849d2c1226dc16c81172f7a0b5c4e98691097a171cbbb86c893cf05ac1ad89831386077c0f0849d2c1226dc16c80210456094447481172f7a0b5c34887430ea622964e984bd0ed2070c32185bd0d9222d443e88a52e81260e24e816b06b60b64010822b130609444ed88f926da1dc440a88af03be0784b0488f5022e5ef416b88fd0d221d0c3a984bd2cd6190a4edc35b004208ac12881df03c2582416c856f0aee07041a98815103222bc43e89e7022e5ef416b86910e861d2c3a986430bc25b4c4ed4a3181de04fc0b749db8b7a1dc42bf86c925c613c44ed872d0a122902510c6230681279e16c81c106a6205445781df03c2582450d81172f7a0b5c51a86910e861d4c3b586430b7a62324dcc2072339260e12681df03c21274b04816b05b25ef4bd1897b0af601e49fb457b8af6279a4bdd24b146228d4a9388e58b8e21622bdc57b098e12ec510457b946a12fc50d449d82d60d6c16c802103d625d424e824d1312549c40b889f0042006c2bb88f30b7a17244bb807912b9127600a816b06b600840f5897512860c0416c822b0afe) (q (ReplayFast.packedGroup 6 0x34be0d881a31ab1344e6898d2f1ae135f616c8d358362068c69a81369a3f35f46a8828b1a3d35f614382891a6535ee02081089ab30424020813a9a6b06acaad8daa85630ac4130454b8a92152c6884d2f851234d2689c27f04f63542688c5ad075d33be6778d13076e364a682c317067d33be1dd83b31a1133a62d785de99cf344c6828d1109320e4a619cd59040a344a606c5470a9234849448d811a5d1d3e11e8250836b5244ab241ab8356119c6d341ab9b421d1c3a784f10e5a06ac2a2854713e606d427984fd165106d62a3854513e62c942848b20835706ac19b81b4835713c40d181ab030906d619e952301de06d427e8ce90a8a3a9c5ee83311a1e30346bd8dbd0a92151467784b908fa33fc36b8dbe981b15141738c7a836b33a42788545034606ac2a38325066e0cc419e818517a231bc17385470a8a2f4467a86772a4603bc67381b508ce35ec6df86d71a1d06d60da81b1034606ac6be85470a8a2f4461982f92862303412a8d6e99cf15142a4854719ce1a246e24ce98a8e14242798ce912860cf41988c7499d315242a3833d19d13a9e2a285490a8e33bc2248cf48ac31a5c3b385609c7b5a5c5754e31989e13dc62b4ccd999a332427e8cd2999b14242798ccc961f373c58b84f7161d373e27c8511199936066df828d1a8d34866c08d331a3e0a0c6904d81aade35c41408d509ab7142c2798b0e944b28945ee4d5789864bda6a7c2f90d4e5ef437185af2712496409c91c924e9347633b85170e2d189e3a987450c56189c608c6830dbd29066c08d4e947b1a7c9834a3b9e3a0a347a446838d0619f424e4a39abc250ba51ac29904e525464a8811d095928ae4b49394944b2b542828bd0942f04fc3738316942b3a5476482831d6527a61468f3a93b71bfcaf349d78f3a526a4e9c6a50dbd272e3b6863a9387028c4a9496d8a0a25b24dbc33304a126760e78134933315b409a49978b361a324c7cba3096a2e924c6c52507f2109a4c5c0612b3126262ec85d309392616048925c9307143494f497f8e2a06124bdc921030909760c9819504b925de05b802892eb0bc49ff4973838644c24b6c147267237847184959828e06fcc3f495383864c924a8c4ab285e1aa4139494d833e014c9364391a9960e424a4c5d5140e1c1c0b0431386260cfa4a3c7610c0650ea4a2d6b92fca57a24a1c4b52495250628698ec927f4d2c9e7493d8b625e4a00ac015317124d600a98ba924b0054c4940cb802a032a383c0150e0d248e00a980c82b300540ac4921802a4f8a485c0152f65241e00a9766920b0054be34151802a0542481c015273123f600a97ea91f70054bb448f9802a5f7a47ac015236123a600a95a691c70054ac448cf802a233a46fc01528dd235e00a947091970054a3948a5802a4e3a398c0151dc51c5600a94068df7005491e4605802a4bf22c1c015253515ee00a86fa8237005408d456d802a4762014c0150051127600a8582857b1714a4040278a02009a15cd7bb12c9009e30a86030ec21bb401388c50e29097640a88110ff6201415e41d59f723a8a0b5c1df02d6127416c835b0af60abc0ea82a706021b3c36a8d5704ba28ec6aa80210afe0784012856f03be004c38783270e421caca60875b1e563cbc7848f231d0e3c84307841f0bda24fc01b9369297e095493e898e84bb0a9c12e82b914760c9c07c8944857328ec193833d120d09760ef8d570daa1b3c15382d91aaa00840f0825d057228ec387833d0e42240c3ad825501f6183c75290311f32431480c927d2f4d0ae6485833d147509761818d5502c60cfc390872b0eb65e6c307825d01f2251a12ec021037a0d4c93e8815103220443fd887d24f635fc119819505720afc12a873112b2237c4a892f7252613044a441d58af60abc24e835b05b205ac0f081df0ada0c0413c8339054a22947d490331d5a41d46ad90231e6200ec96980d50b2617b43e187cb0f8e47dc3d78891293203f412e830702d207544e98a031481075601081d50d32181446b89d711061d7c30d96508c0b00841a3876b06aa280c408977d0c092296465849d06b615ec157856d06020a94190833706720b640b5848508f2122c45286990cda24944eb9311037a577451c85c712792296010856f03be004c4e98a41124626744749559028a20644088a35107649ec99c8d7f1456229450a48cb893a0d6c2bd82af0ada0c04152833704f20b640b581df1e5e3c247438f210bda4b4c3e187c723ee2244a4c91551196274c491964911d1232e13c92d30f8e22442c78337067212741ad80210cda181449289d70c2e3042463c76b10e759241aa456d8af612741ad82d902d600842b781df002615b443980ef11960bf44a38903037a0d4c40a88110ff649eca2d8d7f12a62544352941323e2411c99a48a5a83620a482348738ada12741ad82d902d60bf4439802503be004c084894712063cbc7988f091d0e3c840de92d306a61f0c3e3881923ee22443db949922aa4c32439c025002609e408488a48adb15ec24e816b067a0cdc43988cb0ad921ce0e3835b05b23554010822b0afe00944a3896d0eca0d5440a88110ff649eca2d8d7f12a6254408c98a708c6055447a88568adb12742bd833d064a0d6c0b581e103be22940c1979b118e21cc2b68fa720620a0c83a487383c2077c4eb8873131d231e0f081df1332) (ReplayFast.packedGroup 6 0x49f68c98e69078244fa92ece3724930f0487152298e9648a291fc9050db548f628896aca45317e4898521b8e16578a90bc77f1b4d48560d183aea4231f945ea520f9ade4b2a904c3f52401481e6248b8f0cde311a902d8ab1a6d47f60d183aca3b33a9c0fc51c78e461bfcbb6840ca3631d2c18882d69b5736ac20651458e4645128d6d60508b93ed63a5831105a53c3602d81fe850b3f4c7da82851e1945fe3b98d648e37229c38d517d85e24d8a8bbcd3503fd45ce164875a92a325a44a8501189121234808516d8e0a1272356d3d30d5a1272061c1930185458e0c8855c9edf3cfcb1c83bf1e2f3c5c7b7963d20193f568b18fd507723f828b1c3bf07663faa4b9c1c312e61cdc8ea515f89fa31ba615cc2b17f632c43f88caea2bb13cc2848c7484db09b418b91578e1212728a7c34f127a4a128a3cd4525954516394875aa26b2cb42848b269ed31234245914a9ec3120c242847f22ad37966f28f611bda0edc7b44de5a26a0f0c1da8de4a26b378c1de8f56a2631abc355849ca25f1c843ad51298e0e43de0ac84eca1cf17dc3ad50e58ece1da465650df8d9e1b543ad4d93838e364a86dd0091fba0ed47f450d79b4203b2347cd490d1d0b7e5f382df188d3efe2db8fbea1a71d2c3a086dca197418478950bb838e215a85cc9050b0542ce0988129036d429e49081b6893f037c014419190f221d44308867093e128439b819109a93d162cf8f44a13b4a8ca5f50838ee641d62bd872ca0df18549b050678ada48a253bca7715360b8c53f44eb82b213aa830c28705163ffa823c27904e5411601b98b0a07f1d5c3a486de836306c406d503b8112021c6ac4f0b8d323c2a819cff7232a0a0c864502da97e57543ce50039a9209ca7dcd24d2f7a16ac2f049498032006c00b85cf12913ec631f85a89f5317dc2044fa58dae0a9cab44fa3ae6e0d5a7cdc70709d9281e1a58a070eb53e360418544836306c426384bf17913e2e0ac83f901153e1617f877f0dbd3df606681b69edf3c5c146828121ad3d967b2828704f63d027b2cf4d050242927afcff902d23a6a7adcf731fee0a048644f499d52080c7604f3b8a2213dc5804f3982b6055c0144f338dbe3cc635082729e5712ec5ca4f238112101a78ed7332c393c2e0f582e5241d353e1a68117036d18a617c86a70ee6634436f85d30bb224d42c186291a9d3c1e3b481c300da634a77bc101020e282277ad8112ef1147e3bb851f0abd0aa6154813a9dcf145c68f4ee385da57b2770c66d0a2e1c6a76ec1cf1d93046409b4ead941208f2158c27f05613a9e02f805b036d3a86075865d2a01371697d95e908c136fe14295ba83570d3c1a681ab1aa936f6377942a9b77029430a93dc9b57101420185f709d5369e35286e293171ac40918ff3319a00a4465815b036d068e0d1898a927b068c49e497f834625fa519c1a3146536860d197d89b37068c8724d97834663226c9c1a331bd138e0d184e29b23068c8654d8f83463a8200ac1a30029361e0d197fa9b0b068cc294d8183463e2a6bec1a32db935de0d197d09ae3068cac84151834605426b7c1a32fa535b60d197cc9ad7068c8e34d6783464d6a6b2c1a32fd135760d195b09ab3068c90d4d53834656aa6a8c1a325611b960d186e49a93068c9e64d47834651226a2c1a328a51c560d187149a77068c963423b834608ea37ec1a30df934d60d192d09a67068c9244d3183464a622c1c1a30b0534be0d192109a5b068c91f4d2783464822692c1a3240d34860d192048eb7068c3ad41b7834606da68fc75f2c61344e0a286ef282d27d60de97c913e9343e0e3959f026d342617684c32ab133be48286de99cf068c4c583aa961f513c5874c0d8efa5ffa0d1c1a31b4d1d1e1768c668347068c1b9874708d236822a4d49f03cd15169698037293d06d62b9856b0bbd06c65d284bd174506ae5fd81eb16b1068e6c781b503560b640d141ab9b4e35dc0d88c0d0356036c0d585450a9230ce26184b91791303615295608eab15ac2ee41b1aaca1b5c0d847479b221d1c6cb8d3308d2548c6df47479b22120423595531a4d06c66dd846b2aae55820d1c1b1034604ea2a5d38304864bca2a3c5730d1506ae0d58dab0362068c6928135030603bc6198d2104f2151c3a3875501be04240068c0d0902152c6cd4c0d9b0e152e2a58d0e8eab30cc6068ce68e8f06ac6d5818301de347c13c80450212037c6b3935f1a1d151e0d58dab0362068c6928135030630cc6068d1f04f21d1c2a380450212037c6b54747981a34846a8846b1a8d151e690838919de1d1c2a38ce68e8f1d1c2a285490eaa1b6c1ee8c9c99cf348468f8d7108d635b22a3c5470a8a06ac6d581b1034604d40c185330816344c13c80df021200346fa8d2119ce35742408d5299cf33bc67382051a11339eadb881f040a1e2c6734c339a4a344c68f8279035636ac6b78d491a5e34c40c180df021200346878df518653496689812f1a5a34846924d2f9a4237141468d489a4b36ec1468d449a4355942cd8d130dae347cad48d6a981b111c90a95231819344e6898d351b0a34ec1468d25035636ac13c8d1f1aca060c06f8d2e9a3f347c6908d13050234ea690cd1f2aca03bc12981ab1a4236aa68fcd1f1a593486be58d209a3f351414181ab1b56556c6dd4d139afa347c68980df035636ac16c82790306))) (q (ReplayFast.packedGroup 6 0xb0e161830f036d3f767f28fdd08d63f6ab64d2ab12795b1e1cc83f3093906060c0817b036d5ab60ac84ee84db055c13646db8eae1d2436d56abb0ba5782914c75324514cc62b393309ae7038c6b956a98eae1d2437150dba2420a0c8554fd59faa436ab50c77d30e15a5e35386da9f573eac7d94f119e223c5ab48cf531f9e0a048555681ab6615e4c4751cfad26194c073c0e701c6473c138567f81b6172c2e38ba6ac2f5ba4b0b566ba1ce101ab33d2a712ce5f0ab2ec76f11fd17d62fa85f71a62617ab2ccfd930ca3a6a49ac9350a695956b2e8d6ca1cf17d48735653b1021022436d67f10d959467d4959d1ac958ce89e963322e9593e9f494b10c56266a6c2cd85058e08eab26c72120214f366b291769317262c0f09608863b0c749e64f3b8ea61d1479d4e8b807e3a2ab24cea5218a40c2b1ec5cb0b9231f29d7c739275d58ce2088eee90db21b43ad5631a5962682357c6af271158b62b885690bbd45368a68f89091a46e2b15c50b0a122c22745c03700763a2a808c74b0e821b6a266c4cd085d1d562b9875488df11bc8d44f199df2382c78c90111e3d2cae2e485cb1655587689c8e0b1fed586e4718442ac2f32342e38c8aac0f2c4c2e38b14a3db41ec1408f36915322a48f68084a58f4e2c9634a078ef6281a314c34d0c51256627c895890bf12e442f491f8ec6247a4c3c19f130d57b620e95ec82a3071c0a855338e8654ca7b4c4851ed158162c9984e9b9f143c6e749478a02251a15ec76705794d4e3b79352aa5f196ca974cfd8ece33f2952c1bf254955b6329956c9aaf1da46ab55f987a660caaf9c4d9084615a4203801f0ad6118a69ac1e91a69277e1b389de9e8706ec7a1449b8a0a126aaf6c5ed2e1d515e3b39456abcf13fcb27466b8ece19aaaf1c75f311117ce1b385f2abbb03a4bfa53538b924d4a7f9c6b11fe5575e0e39790ab9f2d1c0f58be8a50331543368c56a297144c5944f8f8fca07dcb204f61a502464a7aec47b1f1d3be67ae8f611df13d768a5915109163d72266c4cd08513c967928281204d476e0b591daab9b0bc49264f8f89023e3aaddd8af18a9521e8659486ab63438c7a6848d22114e6e9cd84288317062c156535ba6b63fdaaa9c6532aa556ae62b851115d5569e169965302354bde97b81df059d4abe95785e0ab335664a6582eb18a95666a658b90ab2f1974afc9286ab231d7cc1f4903a59a13ba16fd65312050b6e16f82db2d01432688390e30832440a6b9c0e7036d30466c583b31ae524962e7877b124a304285ed0bd1fee09ec86450bda6b609ec85883b3217943c61d990f0ab1f040409b558b823250b43ab93cc95cf2b9c58355898ebe19bc36155778982130c62351db8c0a476a7c6c4171f194cae286932aaaeb2d140f58be695cf2b9c58487f115bd2ffe5ad81eb17fd55be34b988c962f141c58b55658a9a130464e4b178a12142c58b55618a1a143c57c532b8ec64cacb15401d8ec600742aa555b91e20464ae1813aaab31a94c6846ad8d5a1d6aaabc9071a61554e32880ec9e233c441d99638aa730ab41918276aa67077c3a591311a6554be1888270aa4b022420155239d4e4962a8bc5d70939534e18882991ae134b669688f8a99f35b49fa54cb85ce530617680daa96f0414c0f497992f25c5aa5ac76b06a9528608381010051262e1a6898aa93f3514231548d82ae237a683cd4f236e4bea681cd551a0e08241018d02a8ff224c41288b12b6e37da683cd551a0e081469c5473a51e38ca7e5d5e131c538e67e59115042638e22a4c0370a9151c6a5092229c23083c1018e10a8df51dc230921aa8c307a40fd8d359aaa34d2a29d3d31b15513e33f8604a89336dc2428d28a87f5824af09454a8771bb45015429927a47f2a13c77b0c7e1b445034a3994725822a11c3df00c204d281ad035041a38ca1cec39d073e44a2a0fc15909d1505e23089a0a80f5b3409a4f2382b23c8a71dce3b2232084c7e65279976e49e49489214a80b098c8be53ed9ab6332427f8b109ab7141c6ad53e38a0613e464453df9ada1a129cad39516a94ef664293bd19194f4e1df8daca79b35dcbf0849ca77f40d47e2820721d53e7610582111f3941ce10190729d733ae474a53bd897a32228e7c34b036d2dde8e78b769e771b6c15397029447288c79d850b16114ece3a487590c852c962798b2480c3018408c83aea7631d0ca8b53a38ace15cc342539b881213842175399881620a29cbc2ed192d4e560f58bf6a71f15b40148d21026d4d7e61d82e12f7a2fda9add5cd1fb14d66b7a8c8c9a930d3424e91311a92047a9a5cfff267f11ac7fa53379ffa3a6c20b8feea66b39a41078ffca5cb2e949728b8ea64b5f941d395a128cd4c86b0497e5285d4c7680482151bfd2dde06d82ed16ed4c6e6448c8f15f6144498acc89274e30ea865d0cb20c341841448f7aa61309fc1458f40a60f0f041dd9596a5fb3c5cb1c83c102e94bde89882d2a5e344c49b152e3835a067c09b52d7828a2812968c60d02694b1e0e68349248a4acc6b552b589521d6a8edc5f9093945ee1f985f88e13476cc56917a8e0b1c243828988a563354c92f52afa5fe519a951c7670d9133f63b4875f19f9455e18b870522ad3e3e7b08f8e9ad716bc6b5529b828e307a94cc7530e8a1b7a949d8cb0fc94a262d697e0a2db0d2c3ad8d2d22d9) (q (ReplayFast.packedGroup 6 0x450a237c9f708de45425ebc4f30a122f5a9a6d34d2dad6156c538d3706011ab608c84af0e861ab2c29c5c70c6d61262e39256a7db4fb427d8515164160fe8c3919b08ea44eac1bc15509d1457e8af8c7ab0672ca427e8b20b05b3f94728820520951ab63a587530d595c960e193b481d303a4b92582b812203129a6d34d0c6d609ebb08300a35f46bc7ec582580723a6a9e9cd8b27a6368a073c0e704e56086a12981da3a65cd28a1c471228560569a191d307ad604e6e682151d3d604655a8091164d39d673a8606b01b159c2b885732aa24bc26eecddd1c9e107c6e95805841e085480757ff974a492c5c744ef8e0e13babfdcc3b191a0ba45d05653aca65d3256fcadf05c62c1abfaca8f0a222922bf5cb1731d6334abf4ccd1097e3302bf3c6f712b157063b495c12fbf1da436057b3839e04cabc9c1a3036e339c0598028aca744c492648c795f6231c614485f98762a446468c8510be2e8298ed6212ce10b6e16d80db16f20b8c5c7525da3264da47fb495581be35c249dc5f1117524c64aa8931127548d673584751cc12dee5bd8b87175e2ec41278bb8a44317b484051c9830214ea885c77b02d6281c6b850eb8bda3522725c41d1c9538ce286801c92ab43ac4aa8e32a037021c2034e75a4420dda707c8ab0d8133ce2828cf2893700cc01f8df683db07b48e4931d239207b470782431cea092c80d81e91aaa4acc996910b093547260f68e3903da383c12195e12c2a39d4090901b03d23554959932d193a442e0e78d4f23b1401e8758e3304263f1273ac77b2e064af46b294609c23090caf04c0b85c20bb425b8c0a9c1f07b46f842099192082406441ed831a07b26bbc97d221535262c99235244534b66b7845c955735b4c1348fb91f62aac25c8ab49a073edc13f8fe4955b428c7e2828321dd0fee90d853683db0fec0f68e108e8f310c1768cae87f744040f6c1ed02720fec121824b0936173c6968e0e89375c64c2d8c9d2aca12dc3a343fb87f6173c12181391a5a5f7a1fdc13903da5cfc0f6824324ba327409096ec83db175c09c81ed2632406a0f6c24b0bb607b480381390486406c0228e75049a05ac320863f0bae04e4681979320360f3c1fd932d0846092c2ed81ed200e4acc2e882430202483c24d82ab1aed126e0b583391c1e353c6a481b907ee2ab43a384b9164e31e4ac68cf3093633fa707c1fb1c1d4326205961ca037090cbf3500782724724bd94e7596ee042408b801901be4e0c1674d779cea083c803900108e24032556cb25096a130c9d38c6a8e8f1d1c67648fb898612d455641ed8272176c2eb863f0c82090c31988fb03da4c641d883d92192578480d41ed91f61744121842f03da35dc00c93832dd935de09c804502124724bef43fb8232562ca7f8d7707ee4b6a0f6d32d0c8218fc2eb88fb2f2610bc1e781ed1a0604e40b5810107f618fc3208101241e0aac87f910908e2440a1fdd58b29fe0fdc1fd9652af27090c2eb88fb08565e4cbf348fb8272090c47d94b32fcd23ee47d824308465f9e1ec95e12dd923ee31f85d10bae1904121816b2fce35248e485f90ba2175c0b588fb0e0e14d2bf3c5d104865f7e0fd96ec986730cc06d4e759cda39d42388e7aafbb107c760547f8b2648aa9efc46921fd406e497947320361c3c23d848127be447280dce3f28e618242c8947e9c333eb480d82051c314f7e68193deafb30aac95657d5882e43d2ba3c1bb17b55cce69a9522863b0464356831d0ea66094ba350a5ae664292be9c0451ab95f4602288f4af9b5c0cc0157c9898e492abe3c119285e5f840ff57bba2ca12648c34d2d82d61dec91286a70dbe55343298d2caf6704145bb532d833e4cb2bd3c5ad23f95e96a658c4705d62e3ab8cd74d09821314b8c8c78af431f4c1f0578faf1e3742bc9d31902715e4621494f1085d38361018e0caf1f3b141098e94a29f48dc8a78a36af1b16b44f6578b888602dc9c156f7a1024a74760492f925e5bdabc3c59d25e55e0689882d4ae6b18bcbc04e399c724c7698e82112e693fa66ff83bd1fd15e0605c823caefb44c4168577b823e4b12bbbc22b25893d5624084831ea93d4e7a990eb091a4482bb6d5e107bd5da62cd85dcaecf50bcb8b575b887a110496e42779ae609daba0d5e107b15cfe0229796ae6f441471b82131f8d5cd61078e76ae6744241418fc69c233fdc1078e62925f3844497572fae1a3f4ab8dcea727055c5e8e995eb2f395c3e36986cd2e1d5c460bb8ea6895734dc8e984ab095a16dcaf5570f8b0635b44cb4121b0b607e4af081fb02425f82b84c5ad0bbd24be4978dfeadfb35cc13a51c597662ed44a98a68a0fb238c21e4fabadae0d5c76fd68f19f52c964f9850916493abe76f88a91d5d26466c58d15083a36ca1b6c36d1f560a04146907c8aeb47142ba847f13211c3636a8d6d0e195bee19f921b0a693d767ae8ef889bf10bc21484df1f515be662385c718895bd686682811ff55b26b6483acaddf31fc27b8c70add3312462184f7188146be1df8ffaa063081c7978281206126e64dc905a9f275becb7c4f819f0246bc2368f929f0311ac2428f80a0af465c82b82071ff15b9e0ac9524adcb61ac2e387d511664a8ab6fd05d040e467ab6ec57125aa28dab6dd141050642c2b6acff508ea3ffab69cf271eee081c78956d1b152190a386c70d21bd) (ReplayFast.packedGroup 6 0x565c51c569b8ae646dca335307ab924c1cb4d52f9a5f24a8ac8dcca90b8e329a2a4c5491f8d3fa613c833e8a8b441c76085451f8d3936108820f1c992d566468b552c2e30ec6458afb0c2e0bb47f4591998860b845fd591781065fc2c8acb2b160e171c58256a5ad4a4292c89c461055960162bb856f0bbd527e7a690e308ee43fa86ec1cb119e527a7cac1c529f928ee51d90dd202e0a047ca50f983be018c0144f8d8b3e603a71dd8051c753b167e78ec5223e3e3487c45478ace151ac88c50b140945ce11b9172a1cb5a348c84d0785ea4bec92686571a0d2e8e1db8f669663036cb3f8b7917462cc40d890e4ac9f5a24a4989eca1cb43947854f23a962593c2b885771e45641e7358dfd050638a2b4dd7d72b92412c6fd8283076645c288ac5e316ee44527b2c5e32cfe4412132c1e111960994b4d48db9eca236ac81c0cd1a9d573e5af93a71896573c30e8b4697cb2f945a18c2f248230b2b43d907195d41261019048aa4b1384a9253e383963bfc06751bda62a2bec9f18c8696bf2c446678c5132062d7a8a9c5ad24f13c1689693149dff05ac465441b97aa08f4b9a96868833106c76a8f0508323bfa20dd15322b2106c8de5153883e10748a9590f8dc204dc08c811716ee521c88a590da45245f2807d00f2079642e17f90112f620cfa713c58d0b12161c80b4dfb9c4e37ea86acb9b11a62f6272bcd310bc5389e71382831cad3cae8dc828321a92d8e7958b8e911322245b1590996722e645ec990315a95a36b4695472c796386a5a88598b8a21625b1c76f24ae4d4c5b156f9a33e462423c8f76ac7b58f4b7c568db20e5a34c7059078b96171c656551191a631227f4c1bd13010ee67f483c5077237ea6f6ce831bda0a347014e5587720f14a888e54ae9759fc8365635ac7a172c2e488d319f5022e211808aa91b5b4cb1a919ea0db46948dc84791f112c8eba58b22a01f403c101906ca22b59fc0d891149b8f056ca464d4b9aaa352c1038dc6b20b045c09a59038c2e4d82675c4bf0b8e5a3225fccad19d612fc67d568d8b9232ba8e3d68d15ed38f62a68e3d0a1e471ac36d86d15695d069c59740ad072a1c54484f7151d48f691e9682ad6b01dc01452099f2210747474951a85e2542892c46108dd41f61cb907c9c631bb46374cf59c62143467a50a38cda5ad2801d209200539fe1b1836522490fee1fd833e9c5b43bc14190a29c03380473f82831c5938ae73d8e2b050637fa061c0c3226564060398998b1ff0a9c36b9332ad6311a478a4cf59c6213d463a4b29ad622e62587ccf5161e2c445948501164163f65c888d3176563ee68883d8b1f3067c0d68ef7026d5cde1058ffaa9a75cdca698e67042237f2a69c215041e3fea8e3caf309ea2bc25ebcbd717ba13f45e84dcf8816471a67acdcf19e950063a094d284db009413653478eda4d1a05bc0b7280133f62a68cfcb0671df46d3449f83c2127a481c707120536ae2058daa8e1315ac38445618a82158299ec1bb26790e461b28390afdb1c3cbf64f8f9f1e57a2a69c74d29a52c965929832b00b601473248838c22184c44158f78d524b6ac7ac62f311363b485f4cf3b11215ac9664b2399e62c9c59684f7164563b61cd98aa99f337541098eee99e733cc28884f919f163ae7e38e0b21c548560d092149e9f12047a75215a56e0f74a3e9214b1c75a9c22e84632c1208d46a243158c5e02e418a46ab872e480a08fc5730d56047a0a8c15104a1638667d954718f95ace03b807300515ac60e18a668d7b5ac435e96b28d7f143cc7e46bd8d7a1afc8cf562f838658bac6fca0904a118d63b38634b1ab0bb41728a74a7cf045c9744d739ae609ba67ad3e719e9634e94292370479632e0d98759240163261cc862b0879330626184b9198162ee900843f0c560eb250ec057143962e60d38f23087d5d6e8e9975ab11b1104af0988cb16f238c900506ba0d600d401d8e9aa0d73c4c01b8e8ca0bf3ca4835847920bd468e7c391b508f2468ac44d52102aa6222c58d18f232a11c48c25131a2620c02a80d5010ae6540ac57c17d02ee34eac56c2c506221d6ac55c97708855b6eb6d8fd8a4130d2c137512b82b213ba85fc02912ee4822189c33f06960c4a1aec35d0f0d42d6beb90b5076e42fa1dac3b51c4d0c4e0db83130eb5412e72882831c490e4e89583932095248e491942c99eb334c2818cf4945728ac13852b58e724d42679ccf319fd44d689a850b0a2e33fa27dc4fb15f613fc64344fb89f614545804d6f9ade4ad2c54c19f2ebd377e019803d1bbd624e35c8678a9870b04a6153ed9ab64fb2ad5d5612b5544c68989064b11b10fc21e80b72e01622696695210ae63e6ab88c1e903f23554b889274b10b4ae43ab86ac9faf3f5c95158818ec25e62c3ec3c1077642bab44d68930fa0efc1e28e44b0fb44f41e08e66862b0c544f281b6b0e30e24ac2586d8a222af267eccfd0ec61db46804977816625dabb2c20520b94196bb2830099db131425b8cec95ff2c1c25c8afea01b05fc09a4e739ce611a42409064a003400423a900ca0cb41941029004b0d3132c454578daf1a177a0bfc17f02f206da7dbce25204e08147db52b5a5b6136c95a89f6b0bb3f6482182051c89616e1b18369226d450e8c79195090e44e218ac1b7062a5bf208dc11b05ad27de6b792cc88df60fc4fb846f090e)))) (q (q (ReplayFast.packedGroup 6 0x1b84340961100f201d403881cb026e55f40d2811323fa15dc9c790bf07fe1524587905687e709940d880cd1e3a03a4073824900f213ec0928d591f9605ac13283f301d201e403a8071039609349c788cf0112480419c96c10a6a109c2068b0f0ae913ee13280e900f2072c09b81a5023247f42b984fb06724e8a2bad74f2c2e446227dc1370226151a0d8c0e901ce099403a8071039606c427d86e10cfa05acc90938f228e0aac03c86e102d663941c286812c2201d40d88071039663bca45949f2e9215d42a4c5351f1614ea27dc26500ea01e407480e7049206c413c8071039602f427d9403070a5254205856b0ade4e3c03e801f0a8e04946ac88cf21ba04fc044842b09e20ce414f85350d5e518cba6875d0e86440476292b915fe59d42a494ec8a8f25d4b0544fb84ca01d403c80e901ce09240d88071039613ec0b5938f003e0aac09b897502325d34a66949e89f7099407480e70a8e049427d829f0d5f0b3c357936289f7039c132807100f203a42a38075049206c46ac812501de072cba6816b271e233c6e380891d7e10a461d8c8d09f6231a2a3c1cb026e0464a0b82ac8363072c0d68b55026d039e074826500f201d403881cb0362092407386e1292a3c7406698671aba634409b987902320eb2073c1b101d2099403c807500e2072c0668d5d026e04640738547292a0eb478e40e784ca03a40e580751aba04dc08b8b770232069403c8071049a039ca0183850ade643c4f2938e81cf093478e91fd0ae6039caef8f6483630924132807901d2262c3709495039601d40d88d5d026e045c8e792bd034a0c5c07481cb04ca01d46ae813702261b8403c816b00e24e3c08c94cd2c220cfc395842f11a24c5c8de498b849203a40e5826500ea06c46ae8071144605ac4c5938e9447072c09b811700f20b6c08c824d0d12473cc038b31193a5a447a880f93229262e03c81cb026e045c08c81a5049a262ca01990f13cb022c5d4498b85b6505c7a9967f2f3e3d54b1c41b1819a0992074c265025204bc16c8079049a03a41c285670ad615bc2cf82412712092451181b105fa033486e88cf0672262ca31874325725cb425b8f81098a1724678498b931613047c084c525ce58d24c5c53520da2c8c8d141b19446099403c80e9070a072c12082490ace4e242cf856f0ad604a409782d900e209340d8961105f23df40d38dc721ba039cc9095df075a5f8c278948d0b9243520d8c26500f203a403a83850396090412485672712167c2b7856b025204bc038824d0602262c4f281a71b8e4374b7e974b2bbe06c2511c26500f203a41c281cb048209242b393890b3e15bc2b58129025e0b641268a3f05fa0bc406681b721ba233c6e383391446518c5d4875d0e8613c495c8f192cea3e0457f83553236205440c88110ff61edc41d927b1df62f94236940e9e3341b47fb820720bd288e29a8a2323463dfc8df4a3f84ca072c03c80e9070a09242cf856f0ad604bc93c961105f23df40d38dc701ce6484c8584f1147e577c4c74a3f9e2e4b924f2d25d04c91ab629c8ba887e701e4ade85670d5903a613281290396279406681b71e3a09041f982f1291604bc03a807106420a9c19c85a10d5a05ac0ac8a3f28c61d1490080e9134128fe29a842f27da415a356c07927d256f4b3285710ae6437435649e587e60994097807500e23df40b581591b8e09e41538339134203a4214912d0a723c621f9c24903960904132812900f201d403883f31e3a0334af081b7147e0c04c338f0502d6371c19f87732c9a560447e89e49e0b01e49f495bd2cca15ccc904a3f93165a6c1d643f384ca04a4097807900ea01c493c96111efa069c0b58dc7067e1dcc51f90dd32423c14c5d8f23085e0fcc39585a1247d3c8e0d38f23317215a4b0d4f059e0a10bc39589a09e0b0564b7384fb1e093df613281cb02523df293cc2650482093403c82d9060249e4acb816b1b8e0cfcc038c9d21c949e6132830124bb072cc81509da19e0a0c8d04eff9dd640cc92e4265839609944f3d6cd027509960e5927904825b3409a8265301e159c5db952327ed06c683289e7036109960e596cd026a033c132810716ab040477f4265976e072c1208265259247649fb42658492072cb44824d2d9a04d4120927904ca5f6421788d116a9099612483010396033c0558bb7252205ac7f196cd026a090405e85a127b2102c217842909be5a54c2a989b1a0a0b04132802b2139626eb44824124f2072cc038729193a5ccc4bc5695b1365a529ecd689049a0904124927905b262d4c2a93d9300e5884b389617191a321425c91b8a7b35a2412693d8b16b16841248301176e49e4b44816b1fc6072cb668135048202f407093e300565a541609287064e5884b38909cad2b0c0451c92cd0ae615e4a919130a4f3072cb668135054a0f7c12095e12d9a072c06780ad25220f8409a80450156127ca338bb70492042418080e1316a615493c96950ace15ccc9190df2c9a1a32c91d0112b02341292fc13b05521b5c2a3925eb243046486e98a4b23f1b84c68868ca25f178c0da86cd0b361b4c4cb85a9225d620e15583390a7611babf1d4ff32165d2c61997e319395d2e78b974a9e9f3d3c7ee493d927a0eb2a33d60928ce0eba9eccc9d16aa5a346f7509d9be623647a585ed213a4f641819882b23b11ac72355979a6e) (q (ReplayFast.packedGroup 6 0x4e325b2c0ff2b292d7e16e8bee96ab1c941708b8116ea2df47ca8b7e8e4b2e645c28b29172e53f45ca471f8e4a1c7c3408d530bb91e2e3b586c2872b1e2c1ca4b318836480a591c59d19d12bfe2b8856927f641d2520cd2d21ad28fe0208136944740f4b9e900e93cf185430b8b6493cb4b2c237498b9316120cb58498b9fb611b4787493592d251dca1c48dfb0120dfa46bc14726a9233e360857d916a218c41d857c9197216418443e587ca4d72463c7610c065f0a3ecc7d904392226c7d83e08fe7137c21492650eb51e6e31384428db70b641018f49083a410a318c9350d9a1b4c87342298bda08a22bac03928164f1a2b7c3b3227515268e690e9221a11a488945479b4e0f4c47845458272073cbe845019a8a624227dc75b058a3682072d2cb259a039409b44e3853e210a25fcc9d098233b2213c011003201ea1c1c05301750d2e58481b115f50b5e16481fa82db06ec048816c84cb3a9c7df4241a4c2084c74c41cb8b923402057c045015d06c628c8501160106a691482d681d3116429c409b8e76026a057c59d070502b67bb919f051a3fea055c6991fad01e6352958080eb276c7d4872c805712a42da86550d65009612680250056355403a810501fe02ac0578079025e52546d18d8b1482166c06681b52eba265c478936f299a03a2055c02b06960d340128075020a50c41a4824d015e01e4097903f0bc62ddc6e08d631b06036c1418d3880eb00ac0d781cb026a01e46d18137069a0d240128163017a0cdc1808075292a1b5c68c8d8b1a7a00e44c8945330c501d601594491b4501c62438f74805700940568075049a06c4c0288d700e206a40558d590396215c19b802a815700940e581ad0156033e4528136815b093403a81b1300a072c05680ce8363072c03c80cf02d602b20d5c1771a4902b601280ab015a22949c640cd8eaa4fd2045d3a7172101d6057802500ea05dc0668d5880eb009419b80af00e2072c0128075035201e40d58385280615bc46b897b019a022c9c741ab815e01c40e58025035201e4192824104920cf40d5868930f25d8492c97bd026e044c08c94cd29623c74a4f99192e9212d44c782e7187d06ae0d480af00f200940e5824d026e43ec37081130232045c88a826f2bbd06a605781cb004a04a406681b702d6235a073c4c501b502be01280af01fe040c9f140af8396501a037c46708fa4632012c1cb049a00943a481af1aaa368c90580af00de01e4a4881b50bc6362c073903f026e166cbae88f1259a03a60748c1104064d6a074cd55069a0d3c1a481ab2aea12d42348bf905c235e2073c24d015e01bc03c85e3004a368c09786d7289102be0e580250e92482c6d1834d069201bc03c80af2d525c646ba40af80de01e40128da31aaa1d440d4834d069e0d2409780af0db60bf4a6c949528a626449ca842f0e563412057c0251b46072c3a4920b00de01e412680af27a601d41c28567070202bc1a6834906020b643ac81b30eae0d3c19c80e72b96632c8e884231a962c8c6d640e7a9625594b3a8ef519d6222425f40af9aaa0d341a781ab09862ffa037c1cb24ee0092025cf4f20023f72012c241004900ae0da9147292206c2012c0e7039600aca4880252e7e501a012c0e7005652440e596cd0276039c015949103965b3409a82a501ce0934015859d292209240e596cd026a011442192752706042401280e90da20b6407385d32c2200aca4881cb0b3a5b3409a80450212009493a93832fa602bc07088432632102c126925f04920f3c1d885bd04da0cfc387890b2f62160c278860f0c62179c12680bd1dfe4d2c02590d5321254dc9d38ace8097641c84e804b0062164c305879b00dd03a6c2f91308057039c0e5824d005601d403c81b5300a178cb0880e904ca0fcc46f88cb3242451c2138d59011210a4c414427805603a412680e700f2178c1248265039606d403a980507e6232cc9095f911be01c49c597bd2c2258b42de81372c16166c36686d30d061a042d4961b0eb60c8495588e90a923e2c1f188d116be2c5cae743f38226563a132c0e70056093403c85e3300a06d403a81cb019a3574c909147036344bc4d040e981ce00ac12680790bc660140da812f02521b5c06690dd134100ae0e589e70056039c12685e325924b1436b81b503964a4406780ad271a546c47896f130ba4b34739402b8492072c07383d901d20bf4b6681350db21b442d6824d22a66154070802b085246ec271402b81ce0f6407482fd0396033c94886d1015617642d686d910da5b3409a915330aa0384084802b00264b244b49741225a2edc2ec85ad076209348ab833f0e1e160c76385e730ba489c83440e983965b3409a82a50396039c1ec9741019e072cb66813524ea0c04077824d30be1d542d682d90b7a02ac0578d110c62519cc2a98cd0d623fcc12996a724761d74074980717521334278988f225a587c0d880db17722e44a5a8a03102a1cdcaf841b185261fd43f98815118622b41aa8c5518ae4afc39b86c281d30934193878681cf0904074826500f201d403881cb017a039c13c824903620fcca018385292a102c2b3856b0ade63949c480cd271e01f400f8547024a356486e808908560ce414f85490d5e518c3a192b90a8a5cb4605967487e7039c07483f30dc20aac13281b1019a3c741f98f0501d25c0c4cd95e101ce) (ReplayFast.packedGroup 6 0x12ba4ebd5d513ad09a600882692b4d3d960218f8a9b670fc42224da3ad8e62da6c5cb91176a2eb4b2e8a689abf12042418f7a9aab188ca12978a9a830d24a674d23890e3dea68cc59d0b5a0f3c2ef4d158b3a20a2685c2372705304628e8ba8869b0d6c7604349869a0d2249cc08d0f110d369d98d411aaa0d341028d0a8eb30d9c0419548869b52441a6474988463d921a6c025069a1d643a4864329a10d361a48db3069a17b46af434d9b16345449c8da30c66350401f94d5069a01046788d490e1242f40978c109a2b107468c434d9b4618cc6c58d41007e0d340f6903d1f4a1c244c8c4812ce126362f687089273362c1a68d152e4226347d28025132253443198d411b66357c2cc8d550bda48ac6a4889304061e8469180f9127126364c68d8aa07b0f04685500fa9725c6a802c5af2ef540066a986e29fc308f4b9a959a9fbb1dbcb31443f92ee10fa7edc653312d3f5e1a286992b7d2f7e5ef89a09f570094bb895dd1acd3ea60de94e09ed33be47b48f5d091246d27ced1792342105c7794f958262482a5d1cba31bcd01c60388f589f1701641e8807a8f7b0d1c3de92549eff22643fbd27b0fee4902119c617046524a63b389289efb0a5c14a82d92821099e2b9826703fd36de0218db69ecb57cc414800f00225a0279ec08712ee1012598c2a12a7d08061578200946b03ac160865d1469290606a93c4941f2904777457f8af215fa347ca0f0d1d24861b489208ac716442b148d789fe235a3abc0b9166109963ab82649a0f0734683401b80363cf26d3c7531b4d3d8e02d97a8862f056c18b47518ea2500273fc3671cfd3d560e280252c5d3d4e8e18faa9ea3166cb874e75869a638a384c5911ce915fe2bf87089e7b0034c7645898b12624a799d15d22bd15de2bb980c9e3f1bb427b84d09e33064c8994f158dda564277fd54b0d853bd602291e093371d9c3b08cb687730ee47fd4471a73e11c478f8473200911c6238848b1e290eae25784ad0b6a0eaa4bdd8e523e1245e0e3897a8c5703244b389ca89d313c42158b0e87430e84315938d24010e968248fe08743632477f862b087a16b41d283a11dea3d3c2b885670b7248040d685771e325e0403380b3033e069c04e85b513366324c658573294644b4bb08d67084e010496584e909e23ccc48b8f3d0a7513a64bf84e927da288a7a7c77b2da12f5e5eb808a9e7b0cdc799c27311b64712791cf230ede1d9466b4f2398a61d8462b4f199dea18ac4cd920105fe11044ca82509e0b29ac9c98a629dff159c1c284289deb18ac90081ad033e069c4cd98c931963bd451f8d669deb18ac90081ad033e10f41d085ad133663242b9856708625ff477a870f225a3f8c21488d52c2e46748ba94f71ddd3bd621397fd025e58c4c2886869d8f4af4b8185f89b6f015c03d4d29808601ea5b2c27b21a12d568b58e6d077a4692520c41722e901960328f38931b34a42468db693173b040b48f4c88372f54b9a9785083524860ee94c885a348dc168470da5e6617cbbe434f8ef61b7a1a4c34f06921bce01282508be3097c5cf833d159d097e19c833706562be20a4c6f304be052226dc95108c10b1e012982283430cf40d782fd038e63bcc3c81a125aa0b1cc2241a1835e0bfc012825129a2068417e833d310e61e419281c731de5274b9a84db0be2508c36dc1c702d601dc0398129030225ea2f8c16b035a4e3405a80b116ca5ad226dc2fd064a071c0b58f45242a01dc039812912f6060411c90df09b61c322a3c98b31851406c3c92d483671bbc30193a48117022c5d941af838e04dc09c81a10dc25c0cc77816b00ee06b4198874f11d2605476391e2834300940b581c703421b5c09b813900ee15b4c6283d50ba663bcaf581af0da6151c0d983252b3e13c41988337239e23a428088db293e3d8c5aa898d0be22e4436d91828be30b849d38b8083432484c2281390c1a0bfc0128251067a071c0d998ef064a0684a5b8d730da20b64c2385d902d6567c2f884f10e9a1cc432f98c51afa1494aef90d531fa41a43018bdd11a62e7a490c1b3038e63bc9a1892125320cc43a7c0250e9d2486012816b00ee01cc49081c7025253440db41b3804a4b8c17f81b3017209420d9c1c7034e06cc9c68d3b004a05ac03b832531de4b8c17e82ff1dea00a40d683d32f3a1b642e985d9017608e4698870714813bd605882509d8f108cacf4ec580ee177a4c7c98f2ffd2dd62118b749d7f472c7994e839f3a4efa711ce410506388a73dc037297d389e2f692312455371e88397d51d8109de0ff857304ed370628996b6800b00140248227045649626d6c02508c6117496d842728f90b5e3a587431a6a0b5a6d3c743058a400a6d0d26728ad0bde3bf82f71e790f6e1a184ff0dee14fc1ed4d83814635e63b484c700da4e726bad2bd2e064f321f6d2d30f961e843e191fb006e17ac04183ed26d20264265953a9ac7067c0d68a3e9a973c74ade9688952f2a6c54984bd152d35160c684be9a7b007c0078eac9a7307b42f14cf1804a0f4cbb84ced8fb656d203dc02500f50f161e28e831ca20efc73d43c5878a0f041e191b8878b456c1e2915099d70c04a2a8c9da50e58223c1c7430f0641925ffcea72f9d2fe6377938497cb4dac1844bb7abd25784b5c4b7fa302319a030c06107bd2df6713859323392dd621e920107a2))) (q (ReplayFast.packedGroup 6 0x61121d5c00d002e64021d4d36f00ba06340c18337022a0cc40128bcd02d60ea40c092e9133a094411a9735016208e420183ab282e26845ef845d1a5a17e42b5877d22610eae9b794a507a2237cc62856b2c3e11747bd919508da46321d4d36f00ba06340c18337022a2f341928331038e06b408b8d732ec20c045bb828501b62ebc25c8b7a87033ddc8ce8ffb0b2605fe01d94e682f30bf40d740279f0212e435c8bbb17962ebc5e38027179d04560d0868880bb01740c698c50bc5017619b833100ba04540948ba90302009490e812f05b214840bc8067179a063412880b90806631489692ad2c2e02b46c5411580ba071c08a81ad00a604dc081807a822b01745d48115049e071c26785211afa0cdc0bf42db8bc63c720bfcba902f2631495689a0822b05ac0068017022a05fc833424f82d6040c0928fa4819f071c0b581ad00a602cc067417980ba2f34a01405d97861484254805d02f22f34127976f05b60ea44f042db979a093cbb7805d038e19cc09d424f80ba05e40e38521095a2f34c2292b7022a593c1c0837f305252a4a848567221a39548b783bb1ce10176bb0817900ba0d4429084f126de2f340e3802502d60cdcb1082db022e5e94c22900d049e03fc0818a0912ee12e43b58b5719222a4c64d8c8527a23ad216dc3512c420b6c12784b919462a4c64d81c11e29093e6548a9b196e07043b28357275a396a0bcd761030605e40e38521095a4dbc5e683372c421a248d49509134105e65e681c7049e05e4bb783ab22d65a221d5cbcd049e5dbc4f6424f838e14842568bcd308a4adc08a8b552c9d0176290936f179a071c02e92950756611cc2292b7095a045c12786f916ab0dfca5495090ace44345aa46f9a6de148402e92950756611cc228117049e19ce08a964e849f30fc6248c4117ce093c1928c168757017494a8bcd038e5dbc1d584cf02760454b278f6118750eae290867307560ea2339cbcd2ede041402e929526de63144f68689240e465202ed29500b90ea60e3816b024e03fc081817902fe25dc0d183a8895b54849c68d7c8953071c1d584ac80bb148402e8673023212c4a7f98f7308d0176290936f038e12a4b3a877d064a460402c811500ba4032254c3370df2615429083ab2d820094254877d084e3642254c4a90a420eac8d195bd179a071c19b86f92d4e009490e8dad20ca15e4af084070881468e29081c702d6159c2b885731b5a62121d5c11902d6071cc22900d01fe040c0bc805d12ee468c1d5857325b53a3e95c8a3f8e862592256c119095a12c43548dac8df3133c339d7612ce917be74783a4899f14840b581c7023249b476e810501fe040c6c0894d12ee0eac96d85730d52591a20ac3890b7a019c1ef42bb836a1a841a741f18232071c7d28a3f24d9043634c83450b8e070c29e87670c2a1054a2b93412afe47fc016889d114601a43fd88af10a20434361958926ba19cc3328083099e17bc0f8879505761be28e6c1a32a3547263079360a0e300a422c84eaa0b31d84a2c4fa98ed660bc7d450138dae0a9c7d5c0cd0c7e03346a0c7751a813e9e2f087211aa527a636b85e2850b0a144f48f7b050243424f4c28313d13ae62c98eb89e7f05141854eb98b1e3f4a0bacf3f042605d2748ce911d710e961d293be9d073aa420e905a874b3a0c1d24eabae8a3aac101821120b13aaeb9b8f9e9d3f3a7c101821120e13a46748820304223aaa747cfab1d1e3a4420e8e9fa026082c7d34e919d3e082c7484fab91ba107475c4e8f84060844755841d20e13a167438e85040e3a3a1a4c3491f5540061a49000a1670d248594277869209da36dc3490db540ee1a4903aa38b0d24c574631869218c23f9c3490fe51c7e1a4871e9aeb0d246ba4bff86922ffa27dc34909f524f61a4893c85870d2416141ab869206aa8dfc3492fa540361a4900ca2e70d248b94d73869235ca8ddc3493159395e1a48e56862b0d2418a49f7869227da6b7c3491add46d61a491c882ff0d240bf495586922552696c3491a592aae1a48aaaa3470d24bc9518386925cca8c0c3492d910c761a4831c9ea30d247a851778692483a8bac3492df945ae1a497a6a2bf0d24b354181869206022fac3490be9451e1a4914690db0d2443650e78692439a8a9c3492ca945161a493cca25f0d24aab5119869250a288ac349271d444e1a49144a21b0d248fe4d6b869235aa885c34922ed437e1a490dea1f70d248ec50bb869242ea85cc34921713a9e1a48ea699cf0d2467341a38692068a4bfc34912fd28ce1a48a329b2f0d246cb4d938692364a6c8c3491b21361e1a48d869b030d246c04d7d869235f26b8c3491ae135b61a48d6c9acf0d246b350e9869250826aec3491ab9215e1a488569ab30d246ac4d538692354a6a8c3491aa11c561a487149a770d2469d46fd86921bf2698c3491a61160e1a485829a5f0d246974d278692349a692c3491a4934861a48d208eb70d243ad41b7869206da86ec2372e4d0a8e1518842964b5d8429a49f393e62c9286bc511037e50f493993c09a47122469150d584f60a1c7a350bf801e47ca85ec0411085429eae6974ea13b180c73e5075af1a5a22836c34902561c5282fc3490c7e442a824c34925621c84c7f409b889a171404d503f837606f481ec02515013e961a481c7214d3e2e08b8014895f56ac62840e981d2) (q (ReplayFast.packedGroup 6 0x2a4eb3c89ca9437451c4d0498b85fa3b1c34146dd8dba434c3539460923b119c34448fda77a5fa425d84c71989238e3ad870722bd21067a6846d21fd20fe12a90d08d175f5cc3e90b48c9f150476b464d80625b8a302d003237635c2206c1cf1a9d0b560b08d6683c3193c3268d5081c7350434440bb9082194c150832704ea038c00c801f04e20ccc30291b70e4e1c840f0840d0ea65bfc16a80bb07c24fd451984ac8177009405d90b2881b194c150832704ea007c13892870e5663ccaa683330e4e1c840f08d6509f62bfc98f842d081a5664a4f4605804a1a2c33f87270e4223f46b2865303c21cc430289b68d170a84471865305421a2c23382c5064e553413a8025084e04e2345c91d0542194c012868b10820cf432982a1236e1cac39387210b36118490683270ca609d400f8019084e20fc49e8e43085a10346148a91190a2bec5d09747190d24761508d37064e4a1a47ec2a111c70c9ca4e48878ca60a84345484185421cac32981e10b3e0c9c13a827131e6004400f868b23c6210421548859316440a438c6a71465177e2cd8d530bbd215669a925890831c9c3908d6511fa594241fc65303c255ecace859f11c502ee27d823904a2188c05d482f859a16dc0ff882d8032361a3ded1dd2f691eee0b586048f33478c00894cc8f2708ac010873084b308ec83240138026096239fc0130f791cf60098fd68e6b004c77f46f980264b022a1c01323fd150600994888a7f004c44341998026066229ec0130f31146e00987ba8967004c39f447380262212233c7270e421d6a22ac04323c50fa60818fa4847708ec8c1439da6864b421c7cea703fd0e3608b8fa4854744747e682832151065e7ae8ef91ed2348c7c340f1ac5632c428b8b0281b3166c6b6849c8027036468d8db501e22a4c0cb8d2b0546004ca798d9f08d2369206cc0131b6a164415181971a56346c01c8a930df220fc40f8d9d10aa0e3c6b480d907190e3e6da8d1b002600e437c881f23ee065c6958a932a9a0c0ca4c8d60871b53cc6cf42a39b52004c23d8da4832f004c2418da480272a4c6c6859f00260ec40cb837f15263e342118d2b1b5211fc6d241978026346c6da80f19b3a350c20b80f0831f354c2f040f18a860fac8fd888d108a1e8c39e818f032e1cd42c9904527ba48b205bd213295d004e1518d1b15263634695838d002636a40b480b73052346c6d48169016e2a4c2a1853f071e03c4c258b1881e3346c6d481690a820ae40788b0c871f05a429e8b1101e3107c6da40b79526167c2a1853f0a8214f405b837b01e22c6c48e8b21163e0fc41ce940c81e336a4549859f2f364dc4a5584731b3d02de2a1853f0a7a2bf4581941b1601004e69580351526150c009840b084636746da836701060fa442287a30f9a02dca4a8d431a1a075c96994af2f6e03c4034800a816f102c2118d9d07d221143e68db51a56150c29e838f016e2c6c07c92d31a8502de2118a930b3e02dc1cb843d096605ac32888e2816f108c05b98c906f62a4c2cf853f0a8214f46728a1b225619444718b74871f2a4c28e838f05725dfc6cf846d1b490e3e54985430a7e150458c8cdb01f22ef408c81cf30a1004e549859f1a56478cc1480110026010c6d2846d1b3e19443a498bf299a367483e838f30723d14c0f94aa871f150c29e8cbb082e36d21c6c3371b4a34ac68d8a930a7e14f41c68da908da367c3a48f451b3a36d4afb852f26de105c664438d88fe34aa151cd1b15260a8c6c68f8d2b5a0f3c6868daf0426350a151cd99152636343e9840b071e36bc1c6882f105a1e4c438884107d236742118da905560a8c0b184551b490a8e0228a930a7e150477a82a30212367c6b480d12fed0e3e54987d3081652446d28d0d071e20bc416887110820fa46ce84231b520aac22a81631dea119c6cf4455952614fc29e851b08ce1c3c7a28d9e81b3192c06c8454871f150c2a0838e9527346c6dc8a931b5211f46d24a939b7236d46d28a9309023632549cb551b3e1d246ce8d430a860fac42287cd0f46105c5aa8d9f006e21fc96994af152634aa5aac46b1b492a4e13c81631de927863be89d28ac70fac8f48562900300e437cc59129f510de4248867086e1ce426a425984b21ba440046738dde5aba2afce832085133e03b8073114a419a256d8ff0e4e4122254d563046e34c222dcfc5083a3f421d4c3ad0876215a0a8c26f1b9209c208aca0f23390176b9a86f2804f6134013811900ba06045d4405d822a009c0b5856b00ba15e4c42405d838e069c01381190d5212c40d18331004a06340b58151004e116c198805d031a0094c23807731bd045601381c7022a060c96d983d0abd045602e802705720cdc19881c7004a611c76e807330aa118c00f80bb066e0cc4c628e750601009e19b8bcd00ba06349b783a91752060c08a8027271a01dc25488290ad215ac22e901b30c23e74242846b1ee112a689689a1010e602a013d36f00ba06345d48337030604540bd832506622f340e38d4f1ae635f44d084a9035e04e45bb94a507a24404142930501b61d14221802689532ea419b81c702f6353c198982687530cc4012805d031a071c1d4979b095203fc08184ad31be06aa256cbcd00ba4dbc19883a9066e5e6cacc84a92c3e1a24a90911d222e119c88844a9866e0cc40b583bb00e601dc48b43bba6ca) (ReplayFast.packedGroup 6 0x474a019c03329ea37e40168e96978f2f1c76980371fbd2f1e01f8e9c96cb25dc0148b652401093e6ac824f01ba04225dec16b025e4a64900844320760164c3395f901964ae25ddc5670ae61a8cc8f4b87a07652825bdc0252ef127660128793304500d67458e97006a3c3a151c9d90545181613c86052bbd2dd6a3c8b65811206da356c0270d592c8643e9464962b1d94c1a8e5a8c6b1cec31a4b138ebe580c38b49f3abc24b742214277858201cc09881f9046a42cc570827689d713ac4f945bbae0616ea588c6e1161b524409c402b8ea600ac2224aff82322bfc2584b0bafba441a57dc2a10ca602ec3464aeb839a169c97191ce95c301cc03b8f3895a718dc4b3982a958b3d544e38af2949b5d448804a278d1258647bd49d985b222dc4ec4a21abbe0ab406d4a11b13a4c8a4b1c4371131250e2a5800d1a2913a62788f9b09d124e6705907f21da4a7475e49159c4637da0bec17702fa06da01ec03f1bbd00be01e803b005d244e5c88bb928762ec2488c76b0eca3402476c03501e624e228dc2c322e9140e3ad83111ae10f6e0868baf175a2ed45d88b870c2a1d9c1ed434b8a3621ba0d8c1b1069614142818c8e8363321c0d88caa919733f42ab48c1853e571245bc28916c91ccec6a873290db01bc8c3846b233506763bd86430c424ec4bb589632a320f841ef8f3b23c6167c3e98f45001a003c513886d1e9e194cb2d98a52a1606940ce81851a0918ae0e1862a8ee31dc410187d19fb23ffc2468f128ee3410c793848d20b91cce54682e114f11cc67468f59083a3de237ec429225a0432272d3d7245512aeb498b2088af590497b436f8d2211ca17dc46726610b8e36784670cf619fc39842d18d9a439c06c4033807200cc01f8dcc84931f941d785b505a1091e82a81d384063fda09ad185232a11e47b9410d821a074c5758247162204d4aa341d38496074a123c18d03a504360e9810d161a1bf425e8b7483a7043458686fd09721bf435a9607162604d40868b0d0d2e4a8c45a88b710fa206c5de8aeb03a629345f392951621074e58981350dfa043458686970d6a581c95188b710362ef41248aea826b04d458981d315d6043458686fd0d6a00945269607252a2c4425e986f0fa104d609a81d385da1bf2086c1d315d61ccc37e810d15f6091c58881d327962baa123c6fd03a6232c57541d397be1bf4489810d15f61bf40e98b110386026c4608b1283a7074c1718ae10d62048c08686fd05ea50b45e3926d048e3f2a171c10d15f61bf40128a4d05c60dbc5ba42e3821a1bf434c8afb16262f1c2e28aeb11960b8cae38b10826b092c575410d88ae092c3b88b11004a293437e86b512222454589811909560734922926d026a581c57082d905f64b0c5698ac5021a2c2c1cb80b9240653fc42b8d9b1dea13941ee985f080d1dc694a84568dfb2c5437e8b13192215343b88aeb16f6250c586477199221bf45898025149a070c3b6823f158a4ed41998b1725bd1bf6125877115f61bf4575824d149a32441218ac500da23b23b8c7711616288458a46fd8ee22c2c5758b1514221bf45108afa8dfb324458a84bb0dfa2c32508c77116162bac6488b1505b2470c40c887d14422bec25d8bbb16191dc61268a4d19222bac58a877115f6115c5868a11096a551a508c2d905c25ee43538ae08ee302943b8806d2aaa284425d87331619324658a976116212f9e25e97b497bf09245264bc792262bec5898025047e293456280a32f065b6444e81e9115e397c58698dd2f5a2b82489c32b12252f0e0e1809a92270bac56948c18386091c6c18ac48fa308fc562473385b20d4422b8afb0dfa2c5446597c916211bf61a8845702d6046435288f1314e2f0c3bd86df2a3e194447c92890baa187c37e8aff0eb6073c3838b11161e4e9a22bcaeb0e662bac3e88b15178663c42ed97a108ad1f4657582ed178d12ae1258231162a01cc03b930f02d604643e8925924665f1c25585a705ea4a4c1e980cb0fca282435e954d04c6365a3e8cb1304622c5403398dd15c223041728ac50fee07ac3e8986a9183244c5898231004a293403392951182254c5884231839a046417f82312ab6485a489c025149a0294b9a8b0a91832c540128a4d00e6019c27888c11622070c1258b132c0e4d0458583972e565f1c57092c32e6a2b12399c73305b20bb458a8ed917851cce0128a4d00ce04643998b0b057208c45888b150986551a22bc18d162204644898139026a4adc16c81cd15d6551c46984f1162e356c23e847f09861bfc90684571ef62c54a2790de978f1dac0128a4d03820d5c40c887d11962c44261945c919706341768bc72b72019c5898025149a1ccc4658b0a978f2c4c0128a4d05b22f1c465c2b915f613144654bc7804a293458982d90612205c44f945716152f0e589976116f72dec440881b177b0094526876f2ec52dee08c8025149a23c41c48b11177a2c2c1188b7b15f52ef63b7958510a6206cbb14bbb823208c457d818d16222dee2608d948e67070405288ff254e1c7439987a5162a21249ed88f096eb0634588494f8336253a5abccc1198a12d46684b55ae764482590d025040e42aa58fcb1f259e391c2418e6c963f378c6f584691bd1169e0e681172ad507ce2d381f2963321d443d88050f5251ec1864aff804a05ac08c926d257204dc02c921d0195)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc081800923e2159c37d81aa8013060c21780011b0a049c0978183004e071c00481b702aa27b44688c891876321c27993f0801300046c28127025e060c19280ff020604140e38025034e282437d900f21f6530cbf08e43244a217a000c10301fe37a401281c7000205dc6b38183004e05ac004897727ee5cfc8e68de311a210bcb78985d08f64c52004c025038e040c0bb8d67035607b4bcb8df0800337a40c18105067a000400485db00c2629cc008ed91e8a4c9a030c5db0ef603fc03095a327c226b48bb40618e9a0d02004c177064a04140c180ff000248646f4816b00c201bc04c80092b461d2c2fb870320ca0aec6f84009a5961964004409999e660da037c10302d647141f48cf3283d01860bb8325020a060c07f8001243237a408181c702d6582442b930f06024cb44a683e922524dfc2eb976a801315e42b58655226235446f8400181fe37a419e81770c6600940c18325020a009c0b1816b00c206742058341085e10ac1bc83e904b219041e789551b2253fc2018d272262021c2f388a500925bc43448ceb11f601bc834809908fa00040038009139e275c84a406f80de466a04cc58f0c0e224c3d0847d139e38040358098880703fc0308de904b219046c8819d030610bc1e794ff064a04144aa833d06821a2401392fb16ee44048528c3284b3060c0ce842b04b20fa60bb80ff038e05ac81d897e84b305dc0e3816b07be068c4528087035637c20cec10301fe37a419e817703060414013816302d609640ce89770356364c6f842598c66176c68a88d10d12587c9458ccd21423c0c8e08bc709c906760ce8401080615a481d931907c10676081816b11d2018407f8de9067a060c1928105004e071c32198030d1206740978ddf28622ddc12c419d82760f843c196c31051018608180ff1bd2189419e8183064a0414013816b0c7e188430f862300c223a421583e91bd218fc3a687450ea6040c07f833d02ee0c9408281c703390fa62158753025e49fcbdc943116ee1a2412ccdc7199a587c1518912833b05ac1f0813b033a20a4b61825880c305ac20480172076021c03083e89bd3009412880ff020628240be8125024e5bb2675cceb1865378e1d8973f13d9377ea1a924c9b9b07140e18a8c9b0b2f5408c80ff020605ac03197e512ee0fa242fc8d110bd1b9697786e48c4b18947564d79838635e2132c2651b09345e45b8d169ab715ac6ad482f8e8620ba067c0cf265905e608281789b931d9cc244db98d4640022bfc6a90afd00d6b9080348117176c04549118ede2442326c03f0c9909a600f82688d97167c365401b8032006a6dac1db1c4d0fb620b83ec8e1b5e8c3864927924e64326d7c3511ea536166c291829b5322dc71648dd9d3e23726d2c16b2941352e1d88d4a8d5f045c3574d9f8762593a0d5c12d035510d621a98f49b3b400c16685029b3320941bb91409b2f3c4c1088f769aa70fc4c464b5596aa16046a94d8d9e9a3634108820b1e11363678d82031e59361e7a68fcf051a44826c1cf7b21a209f41424d7181164bfa6b4d109091a438a6b0c1df0ae607fc6adc5790ca64bc2342c68904ce1a1250ac35b04ff285445b827f1d45354e83990149a87180c28993af2e2535069a4945e9a6b0c9c9024d2b8a1a3f0a691c2532435346e0f4973499cb1b9c38b4943831a2c4467294d32dda16744a14ce599ca2c44a4893b1285a2d5c7fb8d0da32208448804ce59622469c126824b1c225ff49d896eb1993429cacc4b119a1a2c443e9859f19ca332409c4d0d96221f4ca52813896232c440228d150dc133f6a358c1899cb52a4c1486e099b70c040e799048d6753fc3594cd1ada6104c0b4905699933d94c0445978b2e164c8d04cc58c0641625ebd10109063d32503c3770fb652624b8ce49323a39424a4c35926f22442492c35926f23b7a471c515229522fe0de81c1148d21563908727221645cc42a46b78d6e150a345d21112e115be983868b050645c213fc27f1d250b4e3a58fb505a60a7c4aa44e982d6109c90e906c869f49d406f90bd117e540409d42bb8ba2545a0c0cb97173e5b14567408b8b9e1754012816b01161b446a887072ec20bf4213905f1466509c7d8812905fe1b5c1a7921d29221dec19f818111c644b4aef8bd6830310bc26f89950301022e012834f129e109c2ea85cf02d63ec4121938b2f7a022c503915706423cc2045c02504864e2cbde97610baa3ec4125834f129e4b8c21394910b9e1dec0b58d8701160ab4340833705a213a489692010852570c29d9165231e15bc98d408b8baa3ec4012824327165ef43bd84271b0e5d84125834f2922173c0b582bb0d9a0b442c1912d08520cfc68788db09e2022a15dc025069e109ca48877b0576274cb18434f804a0104bb8812f12920aec21381252f3a04ac66092cb0baa05ac3bd8cef243a041403d8d3b2922015c492834f2ec214ec4f2434f84f2179c1a7870f25de0cbc191816109c235dc896935f26b63d24101936920b52526020807b025634ec2ea85cf0ef61b34662857921ce476c8e28948998b173c3bd816b01b318fc06c4925924a33060128427008201ec8e2810899532de41708b8e924b0094213921d025e010403d812b1a7632a40b58105124a0fdc1908160995352442144c9b916e4292648cc91007e00dc7674c91b04a3f625efd283244a) (ReplayFast.packedGroup 6 0x2e1c0ac842906721ab4a868b0f23350dc61138ef7048604bc1b885e3253208f21b8c12f16a9089e2fb8243025e00940208227084e178c94c8eac844f524494591a1047e04bcb38861906e217b4000822b00fa40ec05898db044e0cfc8fb870f23dd0dc62fb83d307aa4684039812f025608ac0b583b10082032c88a82350c320dc4ada87e110622094400915122923fc41c94619a112408c1018fb28bef04bc2fb46058d5e522a2fbd109233e08447ff45c3828a1bbc37c457f96ea10a22bdc37b0afe4bb22bbd8130422083c6ed410981be0004084447d8a322612238cda32c35083610a820d057d10362068eed08fa3baa206c40d212a11f4849440d85064a748cc847d2325100e7fe8e9b1f5e3fe47ff95b523ce4552136c40d0b5e3d8c7dd840320f23adc7a090c501024a74ada8037025e1f848fb8e290f422094446809528fe581403686330e1e2004256833f2db61674022826d02111036160952f09524b12201cf79219e0b041f4d67d1a4d0f3e7ba8f791d1a455479a43ab879e18fc1d58d511a620b2418043ab879e190431f874b07d20eac84c43e9b06235b436b84670d0d0eae31f85af1ec61834779859723420fa40be83ab111a47dcada822b24ea4e0a1f4c081006e075c7bd8243258a4e0caf082c1009245a48688f6b06ca29021e7c4ad1de642648d0825107d208ac11b83cf0e824a7430295df003237d21f4c4ad23423bcc12884a904560f3c7b5929c879f12b4779859704564684ada91f7111a1f84412929d04f204bc735820520ba18342d78f63046e0eac6988e572f0e0ec44009140875705f41ad816b0e961d041d5812d06250eae387857b309e1674b3843839ffa382c89f4379a14a326cae84285850a4c246c14341962e238cbf542bb920a1b8a12cd48b1b3a1aba117c1bb012233120fec2ed0b8e24041ab873b305d0786959932d0819072e9bd8de1170505463b18f19288503ee424987081eb00040e3802701ea0cdc5cc80fb10de20340e58325184207846378155308613c4292852718f619dc0a841e1a48650cc129922517dd072e07a80011a1e009c63c80fb10ce22f419b8b9909e20cf463d81fd257d03ee01380fb067a31ea07dc027066e2e6407a8001038e1c3c33b80fb09e205ec0e58325184208bc637852502a30544c3c82591d920cdc3879879004e31441928b990cee03d40e38c6703c230845cc8bef293a0954b3d8eb30ff2431438d4259804e05ec19b8b9916be071c0f0d7bd1ec6353a0a8c0270a4a0c9419b8b990002071c7bd81e120c209f486898ef250e05447c9422f919a58ec6338221888e629a0f0c001004e0c946108337173203d40f08bef04aa43444b481511c25078600081c731dd072e0138337173203d400081c718f20c9461087f127fe2fba0d5c001038e3b2207dc027066e2e6433b870f01ea00040e38185308604fc0a98c6f1e6619cc26a8c21119a111c63398a718f21a24175911c81eb0cdc0138001038e2e6419e8c7b0cee03d40c29843029e054c6378f330ce6308407d8f7b03560be463c8d1f118a22f441d88052c76490c223828108e106ae0e58b9881f70b64a7782f903562fba07ac027067a2e6416c8001038e05ec07a94ef30f25f2c19282f918422fbca4e8255071e07ac07d98451e96044c86281ab0a4a314207dc027067a03d4a7782f917de0c94610817b17320b64000812901f61154c4b85252aa606aa07dc17b216603d4be5833d29de0c9417c949d004e2fbc5cc8c2104aa071cc3c838f03d63f8c07d81e083d73a9475d82071d2503ee07a97cb067a53bc19282f9293a009c5f78b99184209540e3817b30f20e3c07d82d9004a0ec421381ab0a4a26a462841ab98de62fc0d541e1804e0be45f7800102c6009462181a1048626545a6838303d601f481396490ae903ee7f180270002071c0b18df311b251f44bc8f4b1f6e020463384b7218a15d207ac02717320cf463d867700023dec07d80f502f613c416c8025038e0784292825905f2353c63c809d05764344140834103d20c9461086ef04b6347c46188bd265e49ec11a8a89138227145a688c90c36186410b8219045e01a42e1822102790d0663c8b990cee0b64b04906526021a4458981fd8dde07f215dc32503c2149412c833d004e0be463c969d09e22e6463d867705b2308494386ef1a3e230c457985526022dfa12cc02717320cf463d867700022fbc1928c2104aa43444b48151134107860138b99067a31ec33b82d918de07845f78301064a308412a880921a2319cb5398a683fb0c9461041e1804e0cf463d8c6f0dda13c417c8c791a3e231441d832518422334b1d8c67088e61520e5cbef2cfa20fa0d5d8a71012319a0c4c8630f56128c0ca8189018d06760e58cb682073774081417790da62c208dd2290235041691a8970820737647258e7c81ff5f6c97f9652813305ac1d5406f813a08f2030c3b1143a474c78e400983fa07849994001866201840e38105020603fc1928001001201bc0be81a5024a045c8e98bff07bd01860e38105020603fc192800100120184037c1a714121bec2bb90fa80c301840008243020a071c0be81172e210186000800901fe040c0828027038e0094c6f817d034a049408b989d02322ffc2b38bbb301e41d4baa4009825e000407f8103038e00240d581a71412403cbb640098002)) (q (ReplayFast.packedGroup 6 0x289a2fad2df10f61ea40e192a7042a55fa06cc64101b116a66fe8e6b051a641cae28de6887f346c7d144018002610a1dac0012bad0ea60009846871f073ca3e438b846a353c1c741f983460ea202dc1f900b627ca15dd4b125664432139cf8f1a6d089e3bf82ba800f1664969817f0f96001c3d0841d278d07be0f783b51c5d07be1db83c3218100561398015252a00940b5825103de02c401381cf12ca4ff43a18745047a4d0c6a7944d15c20cfa0f7c1ef04e6005494a802504a205ac1138057046a01dc0e79114844f0054a52838b225a089c013810c871709cc1e98015252a00941289425145e101411e98a930bd089e0f78273002a4a540128251076252948968227087e058c1159295080209e41c5443fa52a5d8451f8cc8880344b449c8fc687174ff419f4227a94a44b40f78015252a00941288321064e5d84999838b2c3e089a1c5c015252a0c9c19094a5225a566499995b083df09cc1e98015252a00941289425076205aca5280670b7a0b6409781291f2a5d84013807700e6073c9fe8ba90eba617c01484f1080a034489686fd207e0e2c7d181e903de005494a8f950e821d0cbb0816b20ca03acb56853883df44b481f838b04f200d416c829930a24a2c0f7438b98aa312c6299341150107be8968e7f1f460d5c0ec881510324cbc3db821f1c16488c89c87c30f961fb46cc838b0f1201440f790af1b7e3d5a1c5c143090a05ba139c01500ab5d842f1401580aa0094a52912d11a20e2c00a801f04e6617c20294252abe529402a912d11a20e2c00a801f04e6617c2029425004a109c0b584cf136e14ea139c025294a015489688d107160054213801f312a00640b58273145e34c4ba184cf0a761dcc8a296590406157a139c8d104a20b1c0b584cf04e50e2e01283d32bf258b42f1921d2b66629a00ac055004a529489688d1002a58b490e8405284a09441988273866614ea00ac015294a0154468912d0af2560c3aa965902d601cc21f81af2e86080c2af934304ce18a429d4015a94a0154b2c912d02d600549a1855f071626242fa827287170154a52985f11a244b4ac1965902d610fc1394015a94a0154b2c88d1225a0e2c2d7938b284a431c86e801530be5da42028401207613644d04015a716015ca5288d102d60be48bf8117002a14ea1c5d7bd00aa5294468912d02d6617cac1838b087f01dc79e90b28717529402a855f04e7080cba142479d6e4314867405580aa166c2d48cf102d6091c1c586d704e50e2ec2f892316ad09ce1398279048e01542d48cf1294a0094340838b02d605e4000921d20cd0e2e29d97eb22ca44ec7fc83b31c1509ce12380550b5233c4012816b294a16f406686d711e21b341c58997036a356c32881a1021a14ecbf582732f76152416e8c0287170cf433d810d04e603e421f838b1e9a438c96693de887f3f647898469259a3fd21c5c20304f602ec23390dd2051091e02a838b019a1b5c123438b8b52529489c80550b3633c41c58f73091211dc8c791850e3e52ac328853b0dae23c40e380e487170aac02ac62500aa091e123910080ab0e2c09586250b5233c4a52862b00aa0ec40da85e300f623c49ad805701ca080c829846b20b901561c594a5004a16f4b94805500a601cc2f18bbd1906322c644957f152101561c58001021a015408085a919e200940b585bd170e10fc32a8a9f15465fbc5524655871605ac02a85a919e204045c3843f294a5ca403385bd0caa333c65d97c10656314232ac4b509861954abf8cc311e2335232accb911e232f2315d0e309024422312c12f07170154a5283370672195202ac5a919e2009402a838b0c4a5094aaf44db8c2e136a312c12f175a33c4a528624871701542d48cf1294a009403385bd025e0e2c312d5df12a2505a1c5cbb3176a0e2c53444db814618aa1c5c0a50c2a18aa02ac5a919e2529401285bd00aa01ec1c5801f0bbe521c5d982731342635c08684db098606bc51045df800235ea1c5c07b02d6133c086827306f2127ca43427397662ed453497ef288a2eb4a128b3280ab01cc02b8055003216a46788025036a178c478929911765de4139837917662ed45348ba1175e0e2c5d645a980ee189402085a92196177c5d98ba10982091a2efc5a90082177ca5283370cab14ec1a0919b227612347ba45a98caa01049718077004a166c67485a90cb208f4704465982d6195403b962d0b3616a42f186d32eba562c6748fb90c4a06d4020801104e6236c5d98baf174212ec12345df8caa010403b86250bc652943b986590e42177a32cc7730dbe5c1c3538d330ee1195616c80770c4b189402094a50caa3d347ac89e91abe3dca32ac5e32f7a529432c90e3206e35a42cd865522025d7487893948cb3178c16386558bc65ef40da80412922608432a89e90b364b8c2d4823c8cab0104008802500ce35a4bdf8fed04e6577c6c546258bc60104a48934319d20be42cd95b0848f091c3128ff70082080c7b98eeb20aa0a1c9c5909304564a748c94247a92244e41d882472716424c1158ff72b6e3bac40f91f72b6a464a312c07b00ae091a311c0011a1d06be00081ae8c43066440542df801a005c0fa82de8c3f28fca16461b8c2a1db4a1b4619abc235522fbc00130890e4ea66991286e34d0c6ba41a180020682113c041292200041158021044e3bdc6ac837100e6) (q (ReplayFast.packedGroup 6 0xc760668f8d02d603642cd8fb11a721b4c366831d0b5e33a48b682432a9a401218ec0d92dd9074e06c81d303d25bb20e9c0cd004a03642cd94911f62487418e81d3011634bc26f801483a70364066859b1f620c74012921d292205acbed85e3124606340e9431d804a5de46b1844283a7166c2f085ab1aa25f6c06c84df080a44b447e81d32201038e87a8ec1220e0fb47e340cd819a038c16882ab1f550b460b5833a81c71b3436985db0ba60334000816b01b2166c1b880150fa60f6407190e705a21a0c3a6843924ea0c7444440e38fa60f649599761000200940b583d30a7614cc33d83390b0618a41998a2b01c50f4e959816b1f36523cb5596ec86e30334155802502d603342e986d30d9a03641b8932d25665d842ed80010b3649d47a88d0b2f7a472c07181cd066608fc8df899725b2454a071c74d02d609440718d0486e35d8436686d30bb6174c000816b00e60f540958429085e2e1c16886312076360411c83f10fe503360b580d90b3604e403983d5019a174c2ed86d30d9a06bc00a83d306e2342c6b282d10b0610943838b2487a7036409c80cd0bb600540d785d300ee0f4c1ea8073129e4b8c012816b07b6073488a95af081a08fc9328428881b05ac1958f5087b71b342ed85d302d6166c12880e3047a166c3a687930ca619f468240e38cf61e4c2c140cd81b204e403983db004a05ac19d92e30b36038cb2580cd047a26921edc59b0a95036625682a701b10eae3c594e529c1036636b859b2b5203620d4d8bd1a4a02240d440d98b36092c36b8301022e4abc2e8816b01b100c60188d4881b34fec06c43498b2651c219dc59b2746537c06c85dc85ab07040de8a5282ef18540bb426d814a077e30a92691d9900be0178f0e81c718fc32080e306722aaa0c7c61702ef1d9c31d401f803e063c16b95e10666167419e802504a205dc6aa85d70eea35444b286ff015e373c8de418f8672007c199859d0ad615a40ef833d031e262418082c9046e444c012822b032e03bc201826d081a0eaa0ffc9e508de03840cb418f803e063c12182371cae05dc37f801f0bc61dcc16491130666167419e855911a210bc8de418f8672007c199859d0ad60c04be791d300321b4447882372226279200fc3270ad60ce40c79551003e16742d7833d24ea07fc3f292cd1aed0b3e93a97ce831f007c7a6859d1ad1007e1998339064e0cf40c785d7004a094411b93fd045615ac2ce801f284a5ebc1e981392aa24b341bc9507041e012a00fc1df0ad615a44c485d70b3a0b3c4178275250e55448db9113003e521c6d5842f241a036c95c83da859f00945bb936306f24bbc06d84f105da2e6c5338b990bea2e4a0c7c17706660ce4193856b0b5e5e94c4e818f30ae0de4654418f8ee6274cbb09551290e263a0bbc3b100ea2c8c2d780750762178c3b98177004a487400a938926860be44ed842913a6627cb284177876201d42f1877313da2f548e980632bde4514380833931ce178a03ac3b100ea16bc12193892bc205dc97f859d13d905de03a8243258a05ac43840afa706186400b84de80eb05ac1d8863f106201d419d81770baa173c483808b11f2420c0f685f9084602bc09c4177876218fc19d8075049a05ac41887752fb605dc2b3859d03da063c0c682d50692475c37f875b0e5a268421382cf1af50d264d0954108dd0b5603a8177076218fc126816b10620cec2ce81ed084e1dd42318dc50dfe1cb426e84e9290e54e407398d6831f09340f68427243a1dd44ed842908c61024bbc8041134105de1d8863f067601d43ba818f0e460b542179491067205dc343813885ab0ec43ba818f0e461bfc380863f067601d41d882d5015e2c3216ac24d03da065c90e8427008204ac00082d486771dd42cd8fa7064705ac4838d2e80eb0c8c03a863f02d644bc3ba83b106b60d248898723031e167419d8527085604bc15292752ad21ac46cf442b8c7e05ac897877507621c8c0c7859d222610ac6a298d6885718fc0b5912f0d620ce4ab4433b8c7e05ac8978775076201d4191835b06921c8c0c7859d222620c421584650d6255a40c6833a88cb09341d889a108ca00642138d9e885718fc0b5912f0eea0ec4391818f0b3a444c2d5835b2fb620c409782a525b627b4c2a812d2ee6560c8b5434982d644bc3ba86e525de52a40cb871b054a4192191c3b10c7e05ac89787750b363e9a03ac63f064605ac8978775076216740c7874b234e524441897972e7e003c8099113085601d49c6961a864718fc126816b225e1dd41d8842f085214bc395852306920fd42718427025e364419198191a8a04d2191c24d049604c421385ad2bf207e4c2a832302c1138e1d8842f0c7e05ac897872b13da49f42d695e5006620c4bed849d0b0a14bc20587750c661c3c1258243064e182444a87cd0e460ce4911830109f63fcc97e927529250d261d897db0812005c90e951b13d90b3e90e8da5024a010409584e300b20d2416786b2906315cc2bc856b2172536a406c253142d202638292bc8ff30944115908522363b0c94e8fcc8f07143ca20472f8e5e1ce431d477b84a24e0cb8088d48ee30a9c233833e8e3f0be4c1082c68d1f46ec347471b85362552381c12d237d1bee00084e28d0f000477a46739abe635a32cd6f32321195602c893c8ca32fbc34f8c668c571a94a0946258e1e) (ReplayFast.packedGroup 6 0x3d94a48804300763c4c7f38ffb0b4a3ebc04290dd29164e2402b817b0ace01ec319824d07623fdc2d38ffd0ef6600c83585870bda02f420586070d0a223caa78ffe817b52447fd8ffd0b0e3a6c12680570ef6010c0c686332712159ca458faf2732250c272834905e2058c1fd8f5e810b00eca488faf03b63d947f38ffb0b4a0d947898d3f00863aac7cf80511ffa41ac74d80250b0e17b4040955f0c6602f4042840b082e478c7f78fff0e92191c7fa4085810217b430384e51b6a22340b2816723ee575411495b501a6052411686208077524404289b90076080684b8207203d00eea4880851d560094aaf818d0c66104cb9696d300760d6c2c984852dbe0a9c05e872b08aa3f6c20596fb02c6139205ec41320ae334420f84e4810b010ca4890dd29164e2402b817b055e159c2d185b700f618cc12681170762063446a980320d602141008887026e1af4a438597038e488c3e487c70f8a200c448878f0b9a44148ce9097233e3bbc17790eb22aa4e9cc084085a0d6159c021949122fa4cc4aef80db017a021484b90990d72424a05ed1a11ef212148c94085a73243aa026c0051b960c14af080851bce3c4c79a8f67041e084c0268f4d1eee0d24066859d27064b147bc8e8d1e8228e4aef8f7b001a006496980810f861f1c49088911ee20f3c414838708be14741f68f6c810b372c05e8dfd1f5e04e4af08fe7009a0d940ed81e906923ff474d8fbb010203543c6800b0f221194415879f010a3fec132c0cd1ffe12147fb4085912a21142f6836503b654142c385a51afe18743e087e9082e0214a57864b10765b14c2740bd88de079c1a480bc83cf534c0668264817b11bcaf08dcb0952033405e82811c52084c86640bd819a138c67c95e103ce1f2c3e387a1112202f406a84ac83cf4b4c0f3919c895b020406684ad1cce39a40f384df0f85138e84b82131c39137e04082a7019a075c2568e671ca60d942d294bd0f2a192c0248e6110aa3d12256c1d7042652b48b344a983ae372c8d08e6b213245a477990d12bbe02041b2804d1b864b4a237cdcb08de04e443f87c30f961f1c3f687a1112202f46df82af258a121432c40bda19e091c83c8eb728fe52fc31980bc88df0d2409c43818c7e1904281434986b60a641609563258a0c1e96e9803058d0ac61588de6817b02f4aaf4305a7ee0334b78830505620c1c2428ffe860f0814242905c860b379c2428e6a85633c4c1028f2685370094aaf4275a66a441a132cfff1cd6083c88442618c0a3aaa100c2c12915063e8668207205105fe0bf858d070105eea4580250b4e0942002d08b227e063c722800502f63f64767949923ee1f0c969812f21c60844144913d019a45020c7cecf1fb200140bd949923ee1f0c109820525a644f4821820f04f203342d790e32db6037c160875103f60d6c25440059eb2063c89e8005040239120c7c17b1fb203348a0818f10fd00167ac82611fb205ec1ad81311d9e52648fb87c310fe4b4c8a0800504f20a0406690b12e3e0c4418795630daa0992130cfd91eb200ec0bd859321c60a1c911818f8f8647dca4c8ece82f73b3c7ec818f2282033489e817b0422438a0bdc18f060600168a080cd227a02047ec835b000a08acada87e10f42084c722971f025e437402b82351eb23efc859827502f61dc2002d141054e02047ec80370bda164c0eb82611eb20a6ca6195e12162449c14080d506ca488c3e191f70f120124002885530f10a6e066971e84eb3f6401b913b11a2487a130c12f1c8a4504066913d0403084c7ec418f860612b47ac818f2162080414d9431058204bcc2e4201831e42c42568f591fb20c0c8718289253a08ac06f829f04ea50c42b98657249a438c7ec9389041e39120c7c4ad1eb202047ec8037060617b42c981d705060c1c3249223253a1f0c3e387cd04561fb4448915522760c14871818f30b644dc3e08921056209842d180490402410a182c1831fb2164c91187c9112e3624152835b067e44e43878589069219e430b87670d6d063e7ec8283095a3d6401b859324461f1c44891552276060c23787cb0f420c14871818f02de06e40dd8e7b081644b426c85390a661ca4905418f806e164c14192230f8e22448aa87cb0f424a7432485ed0f621ed43db927b113e23140c7870f09be181c20587e72259137e30b96b723ca52fc10588c8831f164c91187c9112e0d2433c86bb031d11be7ec80370b26488c3e3889122aa44ec3e587a1253a02042f6949729361bf420584d90a721c3c199846f069112b6077866107a911be319899288cb0204a0495b488c74d7442792de88b7102c6e38b0b22064c643a488408873529cc60826e885715dcbc7440d94ee024456f8ae887b70ce466043d5b1ae19cc8a084851eb10f4eb1c8d5f1e2d0dc6b85972e8677116c74a423383321fa4119431d9ec25872168cdff1cf2387c6eb41d398120b8463040cd819a03642cd81d30b5a178416881391f1a07b42cd80cd2e12074a168c5ad19e2022c76241d3819a03642cd82d10272074c6b88ce883a7036416881392922074c821905509063c9a168c2d1063a03347c680d90b363ec469c86cd08cd0c760668f8d03a603642cd804100f6015c2af8fb92086415482690371f3e472c1d98e0b04f640a2168c0cd1f1a074c18e804105a201ec478805727c2410c82a846920a5)))) (q (q (ReplayFast.packedGroup 6 0x31c10a8193032a57040b68479094502be1b4974d2f4a05ac16c80ff0b36167400280af25f60d2c14f836526b102beba682d92f4a090c0b580ff2fb602bc358859d04f218649c180171a8a4324202912d26b102be2ce859b066e49349b18d512706007c00b8619271602bc14f84052f6644b498d4369ae9a045cbd2824d05b24ec419c924d26c6534c90e89ff00ae28743218da5000a0d2c3c0833705424c6c1b2d671091a1cc21a5d7a5000a09e42058e0b0c660e0c7d785ed19221c221a4c2ed15350ace05184b30df21fac15988c8860f06ec0e08ae8860b564c01841f181be3672067c0cf03e10bbe5258a7f153a072c54a42cd804a359a02dd42500b507ae742828103d509deb7a8f7684eb071c85d916a84cb2bd45cd8c2317e25054638426186e600c2120c4bf220108b6236846b1ef508a68a68d5f3165079e1018e1683b746bc7fb41d9a2c211d48b441a986e64a2c2c8858b019a46720c7c0391b6105feaf08eaa82cf19b4a254149a56a007209acaad07822452090d12321de103c87e411f900222c46e8411bad9e18da07ed68b190103ae7bf8dc881c71f6431d40d7ad421a9c066947481830904b194095819a3bca042c603233101962c38ffc80bf23041bc403b8002278a018c005007600c402f859d054a1a1c042816b00ca1b4404a8001004a02f4152806506b6011469897970e0a242c19f40bd81b21d3431f865f0f26557a04ac6d10db20a9406f80250702140caaf8239054a349c17c967c80cb0a9406c859d292201148d39569004a019406f8da70702592c756955e80cb0a941ad8127000204b4022906522621d2c3a981a900ca4bbc1c3811a80cb341419f81a700c9021602f80310c1a16bc15280451ec605f40968d5c80bf017c097803080bf00c49fb82a506b6021402f83070601017e01893f7010a578402f82a50d0e50fc01282f92abe19641ef8d44810b00c49fb8235054a0004381405f854a0d24160823507d100c601894d31d560004095805f034e3d8c11a90fb0b6e0984a2690bc80bf00c4a6980451d56015c000812b1eca05ac6ac8d2102b235eca698eab00ae5f1c09582ab1afa017c68680852212024e108919e810b11ac87f82112311017e9a58ff68063011406694910b3a5bb42d780310d0e038413c829f066e0ce468a840b1422017c11580931f5e100c1c380950a69017e9628121023e4b2a018d4912dda16bc7b181e7019a0114018822b00be3f1cc50809302fa09e44218c9a80bf02146fe82892a0d00c6a4896ed04ea079c2ce80cd27064b1402f80bd06f2615c97b870d0bce18cc01880851cc611ac7304031a92216747e38e372202116c01840bda7060064962829f004a0b34963838104a10216107933f1fed014606a8464807700ec0028085017a01441158faf00ae3d9402197c71fee3c4c2368ff508fe05242428ff908163ffc3a4977f012b61a47f74051800a00ec0429491017a3aac7cf8ff7000a3c4c021813100a23eec14c80c080a300147b28fe700a207641b28f13045603547fe906b012903062368ff501d64a1c4b48a09058502f6a48822b0042030401280bd01c603f406b95de81c75b4c14682812dbe038c0c740bd818202f4a48822b082652444dc929d040102f611580bd008608ac01080571eca009411a90b302b204c4be38d7d02ce035c09a416788da462c848929d1dd103f613b8a1c81c7167c57d40d782520d6c021822b0042437411a8057143a42cc7df8fa515c21dc2069cd971e990306a488eab0182167c02180571ac23d9403d97c7004a43741158021048608fc06b80d32ec206bc07e91e30846625c205953d04f2132c0718eaf02cb0844bc440fd9d5635d43a192bd0b3e03f413c991e81fb03f40b280d1299a13aa0b2c1671b2e08440b2817e82cf3d34442817e81a7034c755416582d23bba07ec7f90422465a06bc59f00ae0ce423387272a6635d49fd40d38b3e1a12060d4911d56015ca4386e10d7a036c5108f652f8e0304075839281835be409a8211108102160428138812709d4a83820f2ded021601d8005010a024c1328f12812b3ebc2328e9a812737f46e5822b27ee3fec11b80c11f5e076c7fe8f131d360254ada80810fc21e840698ff506d2035c3ca806901f2024a069c2791d42577c3cc8f450d961a9423340c1a7ee3ebc0ed8dfd1ffa3c4c6e5822b1d3656d404087e10f5e03047fa80fd01a6035451a8fba81a71e843d780d30f2903f69fb836506ce3f9c7f792830e923eec7af94e881a73a6c03480fd2a1e3d7c3a48fee818311b432c40959d3656d48fb888d0fc21e8404081db0b0e34fc205922b012a526c2df80c100d202fc0b281691ebe108c7f78367115217cc3ca86f101a6035c1a584d4829312148fc408580760014042816727ee08dc115814882cf379c1098f768293138c0bd93f702ce0524735859f2a0e09e414082291c5105260bd93f70426467c2cf814904f20a0486682298582221ca9790de82f72cec8ce4167851a052694e8cf8810b00ec1158005019a0214158906913e205241028e6b051a541a0a4d05d051a4a7475440858b5e08dc2ce822b0042090c9798ce91a321b6469897670e0a021406680210b3a16bc9798d310e0e1b64aef80bd095212146968134817b3cd47bc929d1d190216160882d2a05013612390cf28fe41e201dc005009a) (q (ReplayFast.packedGroup 6 0x130c0578331195a551c62240af866202bc622409585b205fc656835b188a470c0e2881910fa07b45828095196607241004095812a0bf45d3409583da2c1416c817f195a0d6c62291c31026229c04a8201867a32d20f6c2d902fe32b41ad988b188905febb0802702fe07b46598ba70cea0b6458280f9252a311419f94b513ea205465387f51a460a4a0f6c17f174e0b649b78b0501f20ccc1938c45185a59dc439851503a74dc4645417f867232cc16c832b188a52d440988a7196a0cdc1908b0502da30b204ac027195a247c37783251859022e0e0811a80e3176cbe6406583a60b941768bea809b02ec344403780e200dc066804d1ff23ffc2438030806f013403280371e2600c41b98071019a00846fe8ffd0c663ebcaf6863f0c8257246b796d4806f01c40668031006e0fea038c071009a3fea038c04d006201946fe802100e218cc1e195ed1f5d01c67fe804d806200de010803700ca090c3198373009a4fdc0bd95e1083a3c74038404d812a022c0268633004205fc2468f7882ff00dc20e8709091a17b479a4095811601340328243091a2e8caf082b0811703340328095004101360328021009a022c06680959cd60fb41e0919481170dcc045404d86e60134045c06500425a2401b863302f61074038c7090bda138a026c373012a01341d894db00ea01c4330837300ca0934045834d054a5864bba408b8cc201c402683b129b605fc1e0903304f2022cae2417f84f20194c8385a90117037c1628380809b01c42cc8021006e0194121863301160ddc7058821050622440bf92c5058201320bfd069245627c2045c07106e601949298ef101160814741408b91a2102c121861905ae431c6a8407186e607b4032c24300ca0334a48938b000a05fc038812f008233c49ad808b232a0ecc8b4408b89024404101905480e30804126806502fe0ec404594db084e52446488005019a18cc18e82891e263dec7bc8d4908ea01c42f58f71311e3db2144c28907f712347ff42898c66123414491a0863b0194126817f0762109c0668279290e577c3a88da71aa10a2624684891a9211dc8cd85eb231a623c8bc420180ca05fca488375000905fe0329491019a05fc100831d051259c4146812f0e610c76032817f29220014066831d1322382a144c06529220014066928b19220ddc41088910c660a248d0922b21310a260329491000a03349458c9106ee2084448820102fe0a3409786331ef248ac79a420180ca524464880050c660804883974324421c22100c17f00ca52440028243271608041448e0b04063a0a100c17f00ca090c9c580cd040641720bfc06529220014066928b0c6600847fe965910022084448922b1f5d01960bf812f00ca3c4c1fd8ff680cb05fc09780651ef20fec8c94065881e01940bf812f20d618cc010841f040248ac27290eb112600c4412880101f20efc7b9441f8042104e20e8030840305fc1258243025e3cd412680310402123486e948b2712015c3bd909930060bc4998440fa12e3fec8ce859302fe46440978f7720d618cc010840f09ca03e4875440f8816590c021848523c6467a032c58d00c905fe0188243081e0dcc0bf8f1c881f0084207803106e66194b2182112e85103e3198021081e00e4018440f80625c141bb88211122103c915919d1ffa0844883440f9f5e425c108908087db18cc8d08e6b2bda42621f4d5b51f5d0d3664880050c66494c7348dfd1cd6352424685eb08ea121c6f38e591cc253c47324095811607b40b586d1284e28cc06682fd00760f52010c34d1de6008474d83e91baa0254777976b0826084486e8ec121be2354a774095869a02521f4c34d07d23bca010c02107d90d3601884811dd50086012840f0042094474d834d1dde03649c58f48869b3a6c108834c881f0fa46ea402180623bac01084831d19032e012842680430084065803106e60fb41f48dd50082015c03d80cd07ad0fa674d8067041e33e406c8ec081973a6c75482051e9204bc6ea40219dd600c41b983e91d8200842418e8d090211ec2348ef31dda3ba4a798441019a3bbc1f0820b2fca3aa2010ceeb0062120c746805904560084018848108f611a47798eed1dd2523c06584dd016235621f4ceeb07d204bc74683fb890600c21f4c3fb1dd600c46ea8e9b040a3aa42dc8cf92ed20fa21fdc3ed01b20be48e9841287db3bac01883e989023bca1e7c0db2bb6026c42c892517310e1e6568387160a0cf49468cb4870f3e84656436986d230e46564369acee009454c809117c6029464a81cf196606f41a882ed0de6538405c88190f6e0da409f94251a9e60721b4c02515321454a42436581224f921a5c31b18590d260a286ef0a2e1d8c25a890f0aa650ac43c887510ee2184402927128d64c2c1298479244a28f41958b7882db1bbc77340af815e0bb465940cf819e0b64057816c83eb184c928416d8bc6534a067c067019e0cdc01280af02da311c53f8c45187a0c1c9a0416d804a02bc1a4967703820d6440c87ab254e4e5a067c025243a5d341a581f51b4a0b6405c862f019e3b741b240cf804a5d341a581f5015e08ac01083690e8e033cb1e8c4714fe3114abb97ab0cda0ce462440cf8e8e0b640678fa102d90da631780b92e9a0b641b2ca1f08850d2eba682d9249a1d4cc7c823c82db0bb458340ff8d2e070c048850f3056) (ReplayFast.packedGroup 6 0x4386414f806e03640e38001029d001e0e38001076200dc00380d9029f09840da870d271a611c50d40ad8c66026a003c3b1006e1bcc05681c70002058c19e814f05f20984185924f03b60084018972d2da6001c1df919c86170ec420d8f1c815b0cdc01b802700020c2c13083b105b25a2400280cb21ca0c941df80ad2a7e09da185c3b10002098418580051eb60efc13b430d8c5e18b46a5430b864a0be419b81c7000235cc13780cb2719096e00083ba84af02e4379415388821bca0a7c337060200dc16c802702a603d44888355102a206440b88af0f56227c12b85cb029e1564254870106d1053e07a8117004e071c000806d0ef251b40e08fa3013a07a46a78d47029e1bccb9a93bb177e2cc4056425792220d5440b889f19f6138c2e4825726a601b40e08b6b087e337a0a9c337060200dc16c8a13079e1b5c0a9819d1a0232042338257130201b4a368b730c1e3e8c0c2c09d03d208f20a9c6d7038e054cb1e8c7d070e5e640368dbb16a23184b9a80b903d2353c10e81550fae2c8463941538dae036c0e380012386234c40c881109e213dc3d58805077606142008067027e054c67b8349145a2074a0c8c350b9226049a68be506160c3430985ff04b649421e7c337006e0b642e593cb079e31fc5e1834a879f131c9e58a13004e1c94a2e81c310f21b1c1e74725804e161c392962884bb095412e44d18c06464a15bc00102710ad61f184d084670d1c15a82b704651aee3de9514807b16e47aa803d0d751d1e1b087308e6711241e04731846e367209ac8b7026a345a0fbc1f70de516ee2dd85d486d70dacbda472da48e0ede0c9944080b7474c02d41d983b20edc91a449b8936078c7e2472985c221ca038c071035d0c763bf831c8e4b13c420086408e4709841ee427184de544c1384715896a4402386c0cd29220f52384c0371cca00548cb47078bc6467a382cecb1f591c0e7c882071e5d1c0617585c712521cecac4464d8c2a4f3a213c2370de500f60e08426805f00f4326802e8df300dc19886f28393154c6119585183505ae0b596b2804b00940e442ef804a0bba16ac02505a91036012840c817b009405e422782d6089a372c16b10111b5e0128dcc80c30094030457b82d615ea369c025117d1b360b58b8689d3009427446bd82d62d9235dc02515891ae6012960c8d6f05ac67746b382d62b82342c16b13150b8e0b582e28d0705ac838438d82d60e32267c16b099d19e60b58fa48ce705ac7c5447182d611c232ec16b20d9195e0128f048ca705ac48b464b804a2a5a323c0250e49190e0b5879a8a8b05ac2a24641804a5a0a31fc02530d918ce0128b288c6305ac87b462982d66222313c16b2d5918860b591308c3b05acc55461982d625da306c0250e65182601297f489df05ac277460782d65b9a2f9c16b1205179e012921c8bc305ac38245dd82d642e22ebc16b0c5117560b586828ba305ac31345cf82d626222e6c16b133116e601289c68b5705ac4c3415982d605622d4c16b121516960b589048b3f0094bb8459d82d623d22cdc0252b1916660b587148b0705ac2c1456d82d615b22cbc02511c1164e01288ea8b230094473458d804a29922c4c02514e5161e0128a668b0b00945314577804a29aa2acc02514d900a60b580288aa7009453d449d82d612722a5c025148914be0128a568a5300945304527804a2962281c02514b513ee0128aa889d7009455344e5804a2a0a271c0251569137e0128a7e8967009454e44ad804a2a42254c0251565128e0128a8a890f0094537447f804a2a6a237c02514bd11b60128a4688cf009455e445b804a29d222ac0251491110e0128a54884f0094528440f804a29e21fdc02515710fb60128aba8787009452e43c1804a2a121dec02515110e1e0128a8c870300945274371804a29f21b4c025156d0d360128aae869700945474349804a2ac2197c025150d0cb60128aa0863f379414081ee863b0334371431999d2007e066801e860f164408f41e79be203341838e4103ce381a183d70d06e102be05789e085d332c46218b1519490b5e07085de858b1974a7842b186c64bac4004289a2460a0c85641ef83de42dc85783bd1c4909462928400849b02740ca94d6840319b434b84b929c507266478c8d1522321425c90a282ff070c1838027188502be0669832812b02bcbb0817f195a009454c81c3015e02540e981c9193e2c141998cb506920d2a0f6d3872cf50726012833d196a14241928c2d0dde2a640e1832d03925af45d341d3839a07120e4c1cd015e025425a8c9f038b1a9457f417f870e3112057ccb3015e2c140bf8c45038a32b42619310838b05fc01281c5174e07240678250839302bc582817f188a0da464581bd19661dac0e480ef03a614a428e8cb5194e19b44fe41d3839207145d380af160a32cc04a81d3196a19b428b82ab2239074e0578b0502fe31141b481d2839302bc582817f188a0da46458cb3012a3b7464f86970972597c9b88cb4838b02bc582817f188a0da464581cf19660ba44fa8ca70a3a156a0bfd295196602bc5828cad098605fc5d3832f196a19b46de8319185905fe65982eb015e2c14659817f196a4a546568d5710ee49c4197831f174e246c616417fa52a32cc33680af160a32b426181bf23aa589c6de95d90d222e9c616940517f902be6598027195a))) (q (ReplayFast.packedGroup 6 0x52ec30893f281db0574076920d28ee094c67e8c5682bb111c22c8c4d096a128444591b282af04342858c50811301dc0398c5300ce314481e8129097a04a40988c5118a61db4033903d0386269c4d5810d0112034426d85c5216643a40ab8c4f1c7a3064c5191df12a6270c37b808f011a0284a6e8b188113022403b8c5318a205ac0ae90b30b0f2824233415d80ce40f40ae8e3d12a6270c0528b470882312a044cc5318a240f41f185870b8a05ac0448087810e42ca2e2c10d025204c46288c530eda019c26d90b321d2055c62797e71831136e0868c5109b640f22c3c12900ee01cc03384bd8cf202744a984f1079d0e3603b8073002a314c2268067207a31440e192e308ce00c41b983d707125074625844130420e34086876d07c60ffc62789590dda1bdc62b832718311136033903d18a2070c095812f024a00dc629876d0b0e12f40b5844d20765554b008c4b276a11045a344bd802a314c0208067207a31440e18c3b00620dcc78e838900b25074c6c8c4b18aa5c0c35e444d8256019c628903d18a612f42c3844d0b5312d462645878002043469084db813a142c4a944bd802a010461d859f2e6200c2226c01518a6019c628930f02d640ec2268c55314e1b8434282d6889b40f40e185c72682136c62586ab168d0cd681e960f10f6227c38789a71356314c2e3892930a65eac30886130ce2198c917424f98a61d9c3b68c552ec23142126d7b10b5259320c0c181049a036a0c0c0ad0b0e00dc5cd844d071256144258869066a2e64127863327fa12e45ca84bd0302143e4b28447307912f63198acf015a161c01b8b9b089a0e24ac2884b114e0cd45cc93fd173e3b843018c111721113612683351732093c06d84b90c3e2e52126c24d066b093c2c38633159e06ec01b8b9b015a1854052876d0986142cad284b501b60e244788b94849f0cd40568587006e2e6c3198acf049e2e642858463076f0f8c1d1d63f00610cd63198acf0b0e0f6c5c8424faec24ff45cf86892c324652126d761173102b65c980ad2ec2119c1268633159d093635a8037066a509207fc50f01220edc89940ad972602b407f82d9171e093405c8037089a2e54a1283a30cf656e41278edc889b2e3c06d849705b2093401b8b9b0b8a161c2f18b7700da509450f8e66849b036c01b8b9b0b0e2cbc05186172f06227445188af0f5618cc56781bb127e1134063806717320244adc8b91172a4dc415e9619173d03fe0568b9301fe2e54b958b7681ff18cc56782d901b6119c05c80ff039e156c5bb81a51a9d03fe05c862f0d2e0ec401b8b9b0b0e2e645f384bd10f221d443d886110ce227cc2989290c2203fc5c891d1088209340188b9707c60dac5c189fa81ff00dc5cd858717322f9c43d87a910ee49c443c8861097a03fa056cb93015a036c323868f09862e62347c2b909722e52323c5870c662b3c0dd80ad0762036c01b8b9b0c8e194c5cc89650eee464c8c88b9f0c061bccb9a97872c39194ea9596010e764be2323c0370b8e2e6a056c0db171e02b401b8b9b0b8a191c5c89371173e1a24b0c87068c8f102c32340ad806e2e6c0568b988c67009c3194647971e2e441bac375006118ce5cc8647171e18cc1e784f1067a2e7c3b193b710ee229c32984f10e2e1bbc1928b848ca7000433085a4879f00043118a19079e0ed2323cb990b0e194c03686468ca7001c1d88001038e3b245b14647806e161c5cc86330ca62e4c5cd836b01462cbcbe29450866b161c5cd833501222e441c48b990eda18cc3238b93014a185428595a48c8f19ec5c7839701b61a3c1718773064e276c323468f82c61a0613092d8866b19ec5c7838917322e6c3b685870c661a045c98397172a19fc06d8335173e14448ef95870e5a019c59780ef2e6a2f7c09c43359732161c1938b85028a142c19a46819a82561233fc4bd0d2e4fe40ca86ba8cf72e6c2e48b990b0e2e6c1c4876d0c662832329cb990ca655542c346538ed21d8c06d845d173d176e0068017039e167222ec33900e9041668d821c80eb0414171845d00ea546222ec33d05c611742d2c26107a911761d88261025e49d4b4489ed0e3e546a1edc09100410416082806705c61dcc4e9833d04c204e493a8d9e820b0b8c3b982610dbe1a84370807513a60f6c00a8139259a04121edc2e30ee6098436f86a113a6276c22e83b105c626841ed8104864700dc5ec42e3819a0ccc19185a505c604e2191c5db05fe0b8e19182e30de5176e199833d0d0249d439087730176489488585a506464cb4b81874e8b4b169432985a50cf619fc3dd89d88b4b03342d2872121bd1696130872b0cfe19ec340991f257a55645dd85a50d4e4b542a48a23074a11ecba445a58b4a46b4a66977f0022032c2ed83fd23c659a2329c0cd2e0518b6399832e834b066c0d281a7026e360495945db8d4a61ec2d243238cf619fc3dd832311a90d960dd83648a371a3c38d42d38e820b4a0bfc1c102fd074e17f81d288cf00dc379424b84963fb221fd6bf0779004e34d80128803037c75f411d876241d2074c11d01d10f3e09786da849f010412742d38e9a0b4a1ddc2990a3507e60fc8ce6873b00043294369838e00049c69847076a14946be826113410d2613083e086170cdc000870d00020eec0a7c14f038e000417c85db04c20b1c04c839d0616611cb9a88888617) (q (ReplayFast.packedGroup 6 0x68e08680891fba20543fa8ba1191a05140a38c29190e147c6478d2330b1065e044810d012a12b43b78f4282bb09ec0f7415385c61b820a7d76f225903961958466816700dc2f1401797520044bb080270bb60784bb795b9252a4ff46cf85392e9a5d0c00b4011839e0104166896501ba04bc0928041039e1d1400880258c3a016435e40118efa1e143bb8743008200dc00a81cf004e156c010976f2a4a14e40ac801100b2015c8708f1d249a1032008c7850eee1d0c020815909ba01646508010802f00340e7851f031a005c270801129665dbc46f83df0ad240ec6ac82570809005e4b28741001a073c28f801129665dbc46f804507be15ac039812f01ca189a008c18d00220f5c00a83d880235d840c682db011200941768c8c801b25943a187410e8a1df4008800d07362ea400b814f3076480423081ad0b5602ccc468da50a59053e0e7851f09c210ec1ff84d91a4e35646d285450d1256646bb4017802200345d4839912ca1df43c087410e86009c086903f039e147c044815309c210ec1fe83ff09b206dc2b6807702720b6400b837d093a053c32f82992c3e3dec07c8bb9175e080406d414f8efa53ba00bc3e101b22682006c01112ca073c28f800d075a005c2b985670efa4e8c1bf89a1032e531c1d04017801a0eb42b98567002225943be8741039e147c91c93a3259a07fcc0d8d21317613841ff865d1a4e36946cf97fb1aed00364b2875d004e043481f81cf0112003400b8059034616742e6813f05b203bc1ab88190f6e05bc08ec4f1175100464b2877d0f02073c28f808900220e9cad093e90ace04ec1bf82d9023a0092008cba912ca1df43c087450e861d74013810d207e073c28f808909e2053c16c835710321edc008815d11120ebc09793a307a90576013810d207e073c0ae40118112009c086903f12ca1d740e7851f0e861d143c0877d029e0b641ab88190f6e13c43a083d1002205741d740118ace15c42b988292632003c00892b7080a588a0aec0991462068a0a7d237039e49340ae814f07a21bcc69e854482bb00542ed8d10829f53e42b993a32e9e03946bb40e3857616b42da86e2815b5e6cbfc85e3236502ae629818d001502260058027021a073c0448c4d031a314c0558c571e4602b462a86970b8e4a0425c86ad0d8222b4453816d1832057c071814f2202057418082571a9d057600580ad18aa022462684b9031a314c2e380ab18ae009c086869725023c8c36088ad114e05b41908c18829f002c4b287430156315c013810d015a31540448c4d0d2e4a040c68c530b8e3c8c25c86c1115a229c0b68c192e9e5014acc40e3811231340568c550d2e02ac940800b031a314c2e38f2309721b04459889f28ae312a055d3fd00150226005818d0112053c358800b039e2bfc178818118765d8462a85cb05b250bc1c4903d00da02ac086903f134e26ac629876726825e646258b472e6a07a4c3580e30fae1f54997873b0c22184c40788b3113a1b0cac483c92eae16540abc665245d053e044800b207a0ae4a178c4b071202b462a818d18a63684ac240adaec2002a055c00b0a9a03d2044c00b2ec20224056800b18aa0c042628c3b0156019c152838e815b002cadc8067006e0054c198c55098a02ac61d408997d2002c044818105ba609c880408980160224bb08c5481130224005869905ca02ac0c68c3b0016009c086903f207a314c127979926825b945a38d1b189502ae0058027021a40fc81e818d0572314c9a08c4a8113002c81e806700da56e461d82d905fa063415c8c5518a6312ca2b85c70155002e01b903d18a202240e18c530eda002c056855710ea21240a78c4b0c2a5614b7083890b7a0f7a0a7c0890016057462a824302ae06bc0a7872282af02240ae8c550c563134628903d18a61db40e180ad0aae21e43fd80ed168e09d417e82f903022fa4088815684eb04340768b470486480c1f1815d18aa18bc628903d0112314c3b681c3015a155c43d889f00160ec44d389ab162204e439180ef0b7a17642e9952b0c6e1cbc308861312b2313c1fe85dd093a315c25786450bfe1cb415892512119090e044815d18aa18ac62680ed168e18bc05c8c51207a314c3b681c3015a155c43c886100160e241cc939317d2045c17c92250d4e17dc5888461021a38e428585d9019a160c8da983e82bb1ad40568c53207a31442e397ab066a4a02056d5bb0112002c629903d18a202b462580a500620dcc1f083d90b7a0e2493540ad811202b462841578d3e0b7468d82be811340f461d806d02ba00dc0768b4718a6314461d903d02ae117462b8763038617246dd8001000e312ca1280890172399c970827482bb00dc6298c3b207a055c22e84af00da172429d870882af314481e8c3b18aa01b46bc81570146090c5a34157a07a314461d84c72c1e21ec3d481c30192028c5a387692aaa312c62997c531b103b61158466815b18ac2d4408988ce3144629800b1876019c81e81c3284a0e242609450801701dc1d88c5118a61db400a844d00ce40f40e189a7135602244a7838d02d6133c2b680d1021a055c2aa91df12a621e443a8877011e02340c9819501420294430880524e21e540058893106621140ae8459189e03b429d810d25520ce4056445983861db42aa887b113e21d4433895917061ce437a872f27e61704305415d8eb2) (ReplayFast.packedGroup 6 0x2bdc1179839190103f62508c1126de03f4640852118aa144c19b86892c3247020afc3270d3e057c385851d056613b234fc38718aa0c941ed8af685670f8c1c384a128363184640935d064a2bdc0dd851d24360c8449a818110a61eb442687f50ec209b495382130566048c35896190d3703e47be42b38a3a51ba119c61701460d1c11982b28a933ddc241919085af0014090812f002a5b4c241972c8127024c13087d085173c6c14590148127024c09082112321024e0698121090a024a0d2d5b5065603b2090c03106e644041d88263090206944be8fd301c201cc2ef803106e609e436681211c15069613182ab04c60104018910108d20dcc08482d70a923f240d28d592fb21cac91298791e1a40e40668207221d1a3eada87db1001199638686e087d300141c18e0b07d1188e7cb8edb0e09182e00098408b1f110423344ff86160ada02fc05f290d06761d585cb0339135e0e0937506a512ce11b823525aa1a8c18943ab84ba32c4bb0854d18920eac1768cb68757153462484b3012a0c2440b889f103220ec12e8cb1004e2c2434d953111e61cbc64c8b5d0756506c2208cab07c6051c27f84d68757153462484b3012a0c2440c87ab07560974658802716120474647982b00ce04e21d5c68f196e188c5ae869b0166025416c84b304ba32c40138b09037615346248981269a1cec1d5858f05e230041849531193220543fd81cf054a5cd492781e928b6328a2c7c58f012a184c308825d1962009c58489ef096627ac5d5866511061f0444687e303f2182c0488eb08d371a3c65b85c701291a3e12e97611961188e076854d812a0cac2a682d905ea0bfc6008cb713361a642e396210d8608fc45587f716b9153612e8cb106562eac2a69761196d153604a86b505d6171cbca80b30d12448212ec4b30d36019c04a825d13862d74347869f180109762a680f104ba13c4311425d8d36019c3478c010d4a02543b684b305b20bfc17e962b18922eac19291c328da0974618469b8d3613c42a683b501e11a6e352869b05b20bfca88469b812a1a3c600876d056e04e458480ef0d360c6c96b8c308d1f1a942a6811705f21a3c18e8c4901e24e9a18ec2f90d4e0c747c246a5996e130c2598095196e583c440881b0eda070c9da987716ba08fc624469f847e1a6e84f8c488d1f071c00081368cb35094233405d897e196201bc03700b9072601b81c8884f00dc21341f7806e07da18cc0370631025601b809484cb00dc13242d5806e0b5202ac03700a91a1601b871e802b00dc00a429b806e0a6a0cec037033919ee01b89488cbf00dc488465d806e232a0bcc03702f1196e01b8d188c8f00dcb3b41a1806e0682322c0372d0d18ce01b968c8c4f00dcc8a461d806e58f21aec03706b9181e01b8dae8bef00dcb7745f3806e585a2f1c0372cfd06d601b81b48bbb00dcb1645c5806e1d522dac037165516b601b985e8b5700dcbdf45a9806e284a2cac0372d1d15b601b8ee28ad300dc97a455b806e4bca2a2c0370f0d14b601b8ad68a3f00dc5c544ef806e2d3a26ec0371781136e01b8c5e899f00dc67044bd806e3372254c0370951128e01b84a2890f00dc24344af806e2bd2256c0371795128601b8c7c893b00dc63b4459806e308a22bc03718e1113601b8b6e87f700dc1fd43ed806e0fb21e1c037078510ee01b8be0882f00dc5b4440d806e2b221e2c03719ed0ebe01b8cfa875b00dc60943a7806e27221d0c03713990e6e01b895e873300dc4b0438d806e31a21bfc03717690df601b8c7e86e300dc6714335806e2dc2196c03717a50c563079112858f00dc1634271858209c2188c2fd0dc10c3e27785f30af2115a16dd5212fe64b6a166c5890ab211b494b858c857f051494d42bb834e341214cd4b506aa1d94596408780ee01cc30390b30d72021c0b5427596362bb46848b1c84c72f5c018425781420322127d02b077e3c92126cc9d1a6d090e990932484770b8c12640f581ea2bca118cea505023a1a112c23f0c09080615b803c83f308ac11f9543044907be15582d683170ab4131818a83a7105cc8b41afab6a4a748fb888d0cee58120d1c3731e39065e3f281230d62065c188865b128a0c545db41978fca048c358875b047657bc18796b8831b0d0429d8e3a82af08c40e9400daec2011494a8157031a047409783d90112009c086903f05b25b5c40c87b70b7a047407793fd175213c477d930d035e065c0d18bad001a2ec20cbc089004e043408e80ef197a065c006c2b9001906bea98832d24360dc20d1c813114e009c08681a32c3e3ea20d1c7370d2e1a6495f8cc7197e5cac603418d804e043481f80890b7a0b640c68bb506a6205440988af114e5d849fe8ba919aa335c27896252b11055e09783e10239053e2c78156808b44b40a780452966283c1099336808b52cc98c8567039e0114097802703463d2a0a7c021039e04bc9308045004e053ca5993191cba159c70282071c2a068e7b182a51ab9053e09784171cb104760d1814f0239068e0d18011039e5d845d4976f13da5a242d697db2b0607e20d1d3fd002e068cbb094ee83475dbc0d1811d12ca1df498e41ad8e8225920d1c2a5002d047600b82a52ec24ff4b0f93fd023a5d840c680112ede1a242f183c4832f332c7378cd8823b005cbb0818d01de4a5404a802705b2073c0d1811d032d))))) (q (q (q (ReplayFast.packedGroup 6 0x37606e80250eda070c9ea404f804a142c1598333004a142c13480dd037e4a7c3b693b505be0094285823301b609a415981bf01ba4a7c43b88a724e221d4402927b10f221840b185970b120b342c681450dde51a486b930b2d6e4aec12980f301ee12149128157205a161432b804f24a90b7e012850b06360ace01293a7030109a601281bf01ba142c94f8881103609a415991c303010ace11f82690466036c012815705fe1c5459b426984d20acc11f80dd004a2ccc19992a1167909a601281bf01ba142c94f8881103609a416f823f03020bcc0c080250a164c0a179d37b0b110b7e19982b3804a06fc06e850b253e220440d82b284d300940df80dd0a164a7c440881b04d20ccc159d36d030109a6297802501ba142c0b185f50d022cd212bc06904ad08ce01281bf01ba142c94f887b113e08cc6848dc905660602119c025037e0374285929f0466102c01284c31102206c43d889f01ba61dc2e3985312520604bd586130c2219b4331867104d248bc199896a84d30ccc4b74233804a130c11981812ce609a4119c333004a130c16f82f304660602179d67300490b7e11982698d6a532c0c0423382c60094285853b037e037494f887b113e08fc1198dc9167908ce35a868909cd082634c82e50b8e4a8a073c5e90dda1bc491740dd804a03740c0833301ce10ea0e5c0910f0504ee1f1842881cf0e6c1cc848706360cc428f869d0a59037606e80db004a039c440881b30ed039e06d84c31b29037601293a709e2142421d845d04760252068c449032102fe1b380bf07de277c3cb84530f7d02fe228844f027901d617189da804b02fc0688ba50302009403a845d298101d60c0855903820c8c03a8bb31a862f72068c55903020c8c03a8bb3004a0b640688bdd27422b5403894ca81a306042ac81c106461dbc1ac881900ea2ecc19e8ad50a2a261203ac559017e06040e083230ede0094a6582e117025ef40f480d116720d6440c87ab00ea08542e480e7254e2e945df863d05c6068406e4075817e06042ac81c106461dbc1ac8817113e01d431d40e7804a0b642de86e081bb2f7456a81810ab20704191876f06b2204c453881910762f4451281471c6a5b1423c8f4280eb02fc06e88050ab20c8c012818129960b845c097bd03d2034459c922504a61a9c16c87390c2a2efc073813b04d209ac0e580750115072e05c843508e20dec03b85d907c101d601280bf0302532c2ac832305c22e04bde81e901a22ce430a8bbf01ce2b5405c860f174a01b403a8bdd26f6205440c932f0f56086c06292d30f8647ec1f581cb23a22f4209dcad51e7e2e22073c5590646009405f818129960b845c097bd03d2034459c86a705b20b7c33940dd8ab20c8c0c081c110224de2068c76f0c2e23dc464821505e502fe01283230ab202fc1988ad506662f743b080d106362e2411f86ef028a2ce4119831d170103461918559017e009406d823f1672185c0518dc9114622643d5927b041102fe2ac81bb06622b52012c3230ab2034401280bf0302070406e934d1cd2084c7fe40dd804a02fc233822b00620dcc06e83b10042107440087db07d1034601280bf004a019c06e83b10646255c4ad85590302119c3b7830917ca23fca36812900ee01cc1158811177e02740508679100a42cc56a86b302b202440478b8917a22ecc56c9425086a0f4406884650705037601283230ab22e9406e85c9017e06043b781c111fe3e8c5df81e902b902fe1918559047e0bfc17a80bf167103765d2806d0ab102fe5c097ad01b5009606e81390ab20c8c07381810612205c44f802501b61d9c05f85c711ca495ca2b8b39177e5ebc61940e781ba009406d83230ab249145c097ad047e2ce2012c26100490166018837302420164059961481bb048405fcba5017e039c88040bf80620dcc05f80251e9902fe0778262804b0c8c077800115aa009405f8bdd0476175c193833309e22e045c481810ede1ca2012c0dd030200945268ba481bb2e940ab8bc9096e4402012c559064616f40008ad5037628a45df89810c2e2ce405c860f027604946ac812b00820374012413b974a15640368e36817f15640008ad506460ec409085210a4602fc0c093a131d502fe959855903760c8c0e6831d063608fc09d8d6b17022e2445c8b390216051405f873e8a4704841f04521824238da289d76101b50ace11f852e82bf0e5ca7f415dae6a0a6a06ac15d2bf901261c884a480170e1c4ea89d10942132c07e8c790dae1db40af8c8100162bdca1e851110ea21dc4029271114e0acc1158513184a1ecc94b8bf90dde08bc86b8f3f261617b445495b50bfe1c5c04780d508c61f7c3ee866708ca31843f7856500925cd4ab885a32acd144e159815f1902128407e8c7900162bdca1e887b113e21dc45388790fea15143b6832124360604344961904a6347407c86250526037c39885810e5d0ace2508b51070e03f463c800b288a2bda005c4a101fa0944005815f190231e436b898310ee229c1928dc11849057e07e8c790dae0e1c250815f0a460acc57b93a92bee31841f1935d10a61eb4953806707690ace19c84a101fa31e43b68181056604fc276c0f932210ace0af84a101fa31e41c38a4326e60f8c630850b08c5057e07e8c7900160cf457b832709421db41c3892d184903f60af8c2509420e1c6088c5501fa) (q (ReplayFast.packedGroup 6 0x40c043838c820712bcaf3837c810f009c25793fd06fa115c37692b9088e5b1443388bd1dcd01960438c110111016e043808927fa044c3b080650572506c01389652ec21d0c0818c7318ca2bc42e3866d0d2e12e436088ad114e05b460f805b280a1a248ca405b80b62fb4b9a8f0b1695040e5d484f12ec2009c03282b902261d840818aef15ee1a5c25c84490b8e19b4467410382261bb4043808900ca0ae4a0d80272ec225943a2810300362ea40e787610376051c487802502ce31ac46b8867117a119c05c84411afa108c1fa8da52626512a0b3c11300ca059c4338b8307c6163a081c76107820cbc1c384550d2e12e408185c70cda383a0acc46704560b42032c065010e02245e681130062119c1b9815908aa13941e0861502d659a41eb85710b6248dc69e84cc82d716f48f2842f1146147441d9357065d0566043808900620dcc0328bcd02261d841d8815915da06ec0b583d907ae1c34066842f0a3a316ca9086ed028e012c4878e0a82d7021c044803106e648dc0b5888907c20064066842f0a3a117c73996f082d748dc01883732bf25cb4755932709065b4a0acc087011200c41b98bcd022605641c481230b7a171c1f080672ec250740dd8af682b31d841eb85bd027609b2032c08701122f34089806518225d84639838718c22bdc37680a50a0a00c44da83730275048e30a958524ce4792032c087011201940ac851d02d650bc091839f02ee0fe41fb857b085d0566197815918b505de28e81d1084a1d041bd863082d70194043808902d6056422d81130cda171c3b0808701120b9434c86c3116a21445d4861f0a3a0e24ac2832e82d7304462d4065810e02245e6811302d62bb40bb80650a1e5b12032cbeb0d321ad403285c702261d8443588af1da105de0b58113010e02245e68aed0a0a051c69b844702ee4ce20b5c615022605640b5817790ce059e45e816682d7021c0448bcd08aa044c37685c70d6a1d84b6284471a6e116c30683450d321cf4235873482b3171c0bb88a310a256141c4861e8227021c04493fd0696009c5d489652ec22be4278851d0e86320463a8147022631b415c92b9285a318c2238389014a258ca2b4113a7fa021c04497611902171c5d4851d18ea0d2c0138af9037625943ae83b10972044c63180a52682077c018919300d60f9c9134113a7fa021c0449761190212e434b85c71752147463a89650e8a1d0c3ae802715f2006c08188ab0d820824364867517ea0b64012924d03c2623436693e68207112425c885d10ce5b2c269838907c610f2043d3fd010e102c35640e98816005432d905081b717642e787930bf1021e06d8119010e03a408940fd8832084c081408781b65d840058159081603f40138015025e021c50785c709460f6c2574159839e49b403b8073024205641758857004a63e423340fd81b64c3c0e7840b01fa49b400a807700e623740ac838b08cd03f606d80fd01d33a3c26c8ba8810f04640d681cf05724ff41c78099010e01dc6cd80290d0614ac07440fd81b65d84005840b0232009c9fe8113002a04542e384a3095e0df40dd80910a321d7c3368b9d23421164344829d2435036e06d976101f9044e205899d008a4c8a06dc2fb039e009c9fe80db1752119c01880b908820dccc0b83ff09c20e2c0db855f02265964010816b040a107473440db8ece171c18e83090c06146431b889b114e578c38c80250642154c06d8c1a863b1d9c2e38af915de2bb434b9457097219b4ba943098696036c63142fba7fa0df401384af0a32128c04881bb071a5d84005875f097219b46898459064251bc9568efc85eb0cdc01242f3839e0464258948329fe1aa428e8dac85bf198433b86e105fa0092166c3970cb10ace1408e288517418414542ad955a36a46814289916e0a22113c5670ae216bc2d985b7044e0bea134c2ad050a00920fec057008205ac03d41f588fa228c462937683030ce401240f786560092075c9850c062314af140db86ca259ca2b4025804a036c94a818081b7009428980f701b603ac0e0802527fa1ad40fa81fd087612b429682b92c32145c9bd84dd162a206419687ab06ca30441bf41fd83ea036c07581c1004a4ff40fe8bcf057224ac5e241fd8ed603ac0e0866d03f907d634b86b501ee00949fe81f5087614b425c94cb2cbd08ce34b84b91f0507d607581f5061212e447241f58d6a532a06dc0db03ea532a06dc0252ec203ac0e08351004a4ff406d865f0bc6538440a8819265e1eac119806d0ef208740f484672e6a1374480946d00df183c0374233804a4ff432f80db01d6070404a962103f903ae07581f5aec20092075c23301d607d406d8487004a4ff42c4852f068e185c134831b0b1a2edc37785610aed09a61ad81f481d7036c2438585046603ac2974233847e07d60c080db004a4ff42c480f70da658640c08487004a4ff42c4876103f903de013802481bb4af40669706809f1bbc02793c10e324a5c92d86950d264942027c8050eda4f04377946b0e32150494b866b257619240fa4025809e060407b93a70049013e06e804f066208fc55f40f7809e009428480f7066608ca07bc0f7004a492c0c040dd81da0ccc076802501ba1424027823386622b6a07bc0250986036c260850909e2013c07b833d04762b4207bcadb079e097206ec22b08ce013c06e833108d9) (ReplayFast.packedGroup 6 0x31bc31e80890c0202440c480c70896065402440e78022000c02d8c790016319c34b85950b8e039a075c6970b2a171c07541038d2e16542e38c5d28ae03ae44e88af01cf55bc36082eb0cda00ae012833918f5002e001801118f20ef402d804f0016227445188af10a208245f7972b285e61c462e400b809e000c0088c7900b6515c1668c5c8007016c3b6804f0006002c4e889d5070e1b5c63984f325be21d49da884910ce2d4401585c10b7e03ac08b810318d6233422484b5184a06441c480e718c202e49018d8f07c6134c57b40e7889213cc96f887b0f52095c44f887510ce21243b692a728be118c1f297c300d6020c07388d709aa052ca944103870e5caca17987118c103ae02d804f00061b5c3b68387001631cc27992df276a2d4401585bf0b8221ec44f8875109221e443089d513a22fcc1a280eb18d604640508c610c2a56141f2838909625f0c073836e81430b34027402b870e002c63984f325be21ec44f887510ce21e4430957f0e5e318405c80a117e600ac63580eb896a0ca2015d41302be00ac22382b48143002c63981172e5631ac46688d7184a363c57b400380b6171c00184c301d61574050887910f622bc44f814d02060d2a0a6c4c30cda180c31a97de8207000c26180eb0aba21dc938833d064e11542a9891b030103ae284850b06960cf422a40a180b6022405084e50c2a130c2e38a928143130c0278659059a119c1c483c10c7a0cbc31684f322c5000e02d804f0142171c1d884c32f6a54acbd5887b0c22184c33686710cc6227cc2980ad245e000c9138030815b0d8c01840a18a0e070c02d85c7253e4d3c43b887b0c0217f493887a904ae104c02d85c70386028426186528143016c027801105d6009419b84c30b8e5eac172876d0142171ca9686132afe070c1d8827512122b74331972b072219fc57740a1a882064c0b8401f803e156a04dc321004901ee31b860306961afc57c405b8022128424e84a300b612bc03d809b06fa00040e38119026e0b644b9409b80b60cf4257407b80b612bc19e84a1071a1a5c02d84af0022127425181c306fa475400081c705b24ffc2b6405b802212842ca83a1074e1274251805b004a01ec1be869d0642116203dc011093a12842ca818100b7142c25184c32c1e21e4457885b03860bac07c86752ae61244362838d088e1a4495c404f8c3a0044027807b004a026c2ca82eb00b612744e089c501ea310c2dc806d2f3236ec5a68c5d2e6a07a4c3587d70faa4cbc3d588b3113a60ac050863680b7026c02781c300f60094175861d00b60bac263960f2cc221e202dc05b01290286175863b0e021cec3088613029e1b0a04dcc470c3a013c03d8025002231e40e184a10eda36ec036979916a2318404d8007038e002c639833d064a15146408c25283213dc0a6987f2e6a0f8cbad81970ead026e0058c7309421db40e189d115ee471cc51895323be54dc9a788770142023c39c927112b205043ac407b809e18740088337007a01ec63c84a1001627446238af70eda36ec63991c700da254c8ef9537269e0284047873927de2564228875880f7004419b803d009e187403d8c432aee0254329986f019e2d1203dc011066e00f4027861d00da01ec579809b071202b417883211842131424e806d079620d441e8837100a21743d6889d01924f3c39781950e76129463387e504a63cfa056c3890022127430e8bef098a20e4104409b802201ec19b803d009e165424e8dbb18ba5e64a128b4c80f7013c03680b31e0e131c1c4960f10f220dc0d1961280b755dc329404f870e016c19b84a300220ef426f84c7007a580443a887710f649c4453889f268e0c8419c855308aa128c3b6859306961824027405b870e137c00883bd09461874059802505d6016c1c3802505d6137c032c0072209016e01e809a80234ff402d80650022019c013807b0b9201b41a584552ec202cc1c384c50cda02b41e082bd115a229c0b68553098a0c84bf640ad8cda073c08c97ed055246e203dd76127fa016c1d5802715d2145c26f801100ce0194623807b0112047430185e501d60e3cc298b45004a30fc44e80cf115e08ca03dc05b0c3a02cc9fe83ab004e2ba428b80650ec2137c0bf840b00f631043768147121e00c47058ffa80f714748cb4011aec2004403d802715ed01ee02d8011188e01941c393fd19021d8430e80b303765e646dd8b5118c250940188e670b3e01042a4401180b61874059806527fa1d9c08180cb0062009c1b9801100f6137c1d5817f015a2ba408980892836310437681470452243cc5f8e0b0a8d044e3018ad280f7016c0818031002201ec76e861d01664ff42628f89091a53bc8dc407b80b6032c30e80b32cea3e2424691b9299a11dc8d2401180b6040c0598041025e004403d859f00ae0bccb3a89328207016c30e80b31ccd02b626f817f188e4d0461e40ab88ce08ac043d29d211d014e05980270196179ca018385292a34a46db856b0516014c69d8d8d16aa451c012818b02c211e4245851d2355019602d809500ca0dd4055406580b6019422b851d2f3618742508027095e02549fe837d0a2e13140564065aec24ff41be84fd0996128c02d809500da128430e875f0cda1314032838d0ad2520434b857c80cb02cc73b91b9019662fc747405ba7fa016c0328457004e2594bb087430942))) (q (ReplayFast.packedGroup 6 0x136c05c844100e2000430582612166136458f40e7801600ac0618467011e039c128808881cf002c06197b510f61ea40628031083a464a047c5a92aaa12bc5768af90c7a023a03dc6670721004e00585a90186070c015855710f221ec41b889f01ce2ba425785c928a20f3403d838900260222073c25101b7022420f9192818700ac1a5845502aa030c292860a8187128c047c4d1011100ae01580a1011e0222056c63d09c902861a584a32542002a047c00b00560d2c952887b113e128c00885b908ce18f42728615137e272c02dc4a30b7e0d2c2ff822b254a21e43fa859300b6154c190921b004a094c33b80f9052a0844149405ba52e36f402d90d68057002c2d49555002216e42ab80c310f602243d480c9014600ac631863d16a500ae00885b90006002c01584670b52030c04495550a22155c43d87a90192064c44f863d09b62814047872f28561234018408f8a22155c43d87a90192064c50295550186022431e89af09b602b41d880c5011e027c12b85bd0b8202841bb881f01e61e22050d5550c7a144416f84951b7a03e404d8c1a805700442dc800b0b52155c43d87a90192064c062825710ee49c4061802b014200c2024c5a9009102860058511011e16a41b1858b014217244cf8377103e23b4abc40a180160e9c34e84590642012627680248057002c28880030b5200442dc855710f61ea406480a304ae030c044955502c600ac0248c3d00624eac1c48012809314442dc855710f61ea4064809f0146065404e80c5113e21dc453887910b6218406180891b660e249d580952dc24d3c397873b0c22184c2528c3f009202542ff89a30a22347401298a70642111c60b848f252e016e3339250809302542ff89a3133e023c40082b1103e23b43c4866708a61242015c60f2a5a136c31784ee802700441b98429085e3c74c6784e1019a26842749234801700441de80131886127400585b90006117463d806d0b92145c015805b096e319c478838906420124610848509024c2c9c083c880b70044001800b0026127462185c9077a01b42dc845d18f61d846dd8c5d2f322d3402d802b04f2044c044816302b20c44a4891430c7a14d202dc0030cc2002c00883bd0026310c22e8c7b093a16e43b09799169a36ec62e9425009300ac005801100060ef40098c4308ba31ec28b849d0b721d8403685c907120c8461081450dde1ee438b88c3106e0f2424183ca80570044001800b0b720ef40098c43093a117463d87611b763174bcc8b4d0b9201b40898089004a19dc07c89fd2e6a354c63740138022002c2dc849d077a000c0158c5d014a004c63d877305c60ce411d8327004a13c46108343028a10fc99e87b10122212429e80892b0a042c4ed83892f3a31bc5ed8c6680270044015800b0006004c01282fd093a1d841de8c5d0c2a012409191e50712226447880db0ca215041908c2080930bf41de85b9093a16f437080490712507403382ab303d01262de82fd093a1d841de85b911e21c8c633806702424a9cb33820b0f4a180c93d88051092219c6bf935d26ae22a419098e8802700ac005801100b601245f782dd0025012602d8049001600440158c5d0b720ef400186a70142493408b923701b616f410a82110dc24a9c33087a70fea1a6a06dc6a7249a07a49b18253093a1d8430a85b9077a09b48f283e3114622643d5927b100a4a9c6bf946b00ce2d3461087230dca09ac06d40a18d4e319c24e876118ba18541de81212202493409c92b3022e48dc39185bd0bb2174c136812323ca0f8c24c88a3061e20ecb628c6e80b701240058011005631742dc849d077a000c02d942f0fca0e2412981232b0a50742de82150426213437087f50cc20a4202dc4970092000c00883bd093a002c027802b18ba0ec435a8bef05ba148409091010992219447888230712474c13081232aba40d2024c279002212743b0802b18ba002c2dc83bd00060b6417c8013314e23c422389690712561442588692d8a31bc90d89b11841004e5f78345077a1274027876118ba029430a85b9138a270463386510222170c0098c210092016c3ff87fd0ff621440cc889f0a7e051c0a197c30c761bac2ff93c880b704441a2849d0ec2317430a93c3041a094c2a1921b1c6101260888345077a3174052849d0c2a4a9c3d387a50ff614f4239880d278500ae015802500160044001862b18ce012463d85d704760c9c5f78c2105ba07b421f40498006004401580250092002a027c7610c0614640fa4049893a1d8431585b9136219dc07c8c2113fa31bc02483f10745012638781630a7651ba015c00b02c6004424e83bd00060ce463d802b00ce0bf409c85d10202041c28b8629011214ec04886031e0100ae008800300160ce463d851702c6127417e85d1005604e408081070c52022429d909c80570bf403b802b033e0fcc30c402b85fa18ac19c8c7b093a0ef432195f931ca1b8433e832108e2308411780888017004407a40038022000c1de800b037603d2005c011000603d4008800318f2165402d85c7077a002c980804918ba515c44e88a3115e2144ac28389285e50b4b8a86910d8619b433a802a809300440018c7900160284980400b8006004402d8c790b8e27041de804f0762002c6338697020610c4075892930a6372439786110c262d3407388b510c61eac41d825711ae) (q (ReplayFast.packedGroup 6 0xc19e800b0022132c01e97590672009419384cb08ba00ac96f887510ee201493893b900e22ba2015c327067202542eb826480270044009833d007a002c01584a308aa580419c832710ee00942a99271123500ae008801300060cf401e800b005600b403f806909f2154443b927100b501a626584af121a5ed41b586bb064e21d4035806915ca5d6440288672c762b6422889d680ff117438784f50aa221d443d88050f52031c0488ae904be17c4193807195ca50cc2eb8adc805b002c009833d005600b40c984cb002200f41938071095e2b943b6858f0dee5d641f1987e80e3004c005833d0056004401e84f90aa221dc9388011067a00f402dc33927720092016c0a509b62bb43b683391f7a03e4012402b8026000c19e82e30ee6002c015802d0326029426d8c5b15da1db44ed8070805b00ac001801300220cf401e82e30ee6002c01689db01b500b622e845715e2310462d876d2f6a4ed419c83270bae186c0e58875004a307c15f8bed11522014b37402b8022004c001833d007a002c016845d05c61dcc387805b13b61bfc04497b109e2154443c887b0ff61ea406380910055016e22e845718825ed419c83270c56175c43c8025183e31944ee8bec805b000c009845d00220cf401e800b0326028c0168c4116960ce42eb9820805b117417187730e1e276c37f80892f6213c42a8887910ee1fec938948500572ba412f85f1064e18ac2eb8ae515de2b7416e967a803b01b4a284013802200740058013247a14d48c74023888e629c316401d803a058c009800b0b520044016834b065e19042a7887510ce008c1db840b0dda0ec453881870055008e00585a90022004c01686410a9e21dc453834b065e008c4a38088805b008c009800b2f6a21d4424886700fe00b463a805b011233d41f28c63017218bc49b9391064a309a02dc01300fe31d4011800b2f6a0074001915d00b6318c32c82cd07120344636405b8b52016caaa407f8006008c00597b510f6227c028801d0762058c03f840b0106027c046c0310aea0082041c36b00b7019c02d407f838602244a086030e724caa02dc1a106d1008e00e83b102c6004c00585a909460df422b85f703861bb402d800b0946070ca32887b0f52008c04780c48047022400581c30062519443a88670dda104420e8f1f08ea38ca00ec013001616a4011801d011233d4018854f10ea21ec43387a9113e01fc251837d08ae070c036807b019210440c98a7080ff5d5c301841d00f60d2a00ec01300164574205802302c6004c00585a90a9e21e443d883710c21ea400e8457065e26ec4de85c9038601b46dd825700f65b841b59451079a1cec309809f00724f1ca94879d021e0e5200ec00b0b52153c43a8867003a061c0e18261069604ec538401d8816008c0b1801d004101ee03680c4803b002c2d4854f10f61ea443a886710f220dc03d84a306fa01b437692a70192136c04e8193014661fc26a84ef07c618bc2228389078e158c23a801c80f7002c2d4854f10f6227c43a88670b925d5cb70861500f6164c2c8834b012e01443ce91fb11060fac2278f1e80f71724b7086110c2a153c43d889f0e5e21e441b806d06d60f340c9809f30fe4f1c90994ba804700440b18013001616a426f817f04ba5ba462086ed0046016e205802a80a317042ff8636805700c401081a90aea01fc041987e80475ba404a80890c0614c48cc40138016004c011802b038601b404a825d00a20c9460b86ef04a234ac044405180da070c2d480950aae4ed443d889f10ee229c9388875100a21e43fa825d1346267c034806b15d2014460b8321243600941298d1d0cee03e43978215052501462888a0126164a5ca35805121ad00ae00880230016128c1a584df0b9200ac01e84552dc2028430b8615011202b4293402b864a0cdc2a993450049008e009806700b6008c01584548047119c009806900d6002c0e1808d00b6008c1d88067000600ac25789092f6a1aec43c8877032a027c0528861108e2bb431e862b011256ac5778603128257fc0a484210e76184430985c100f602fc253408d80b6004c033802b15f1016e011800b0b52016c1be834b005a1aec0c980a518c618f4038d1330111016e005802300b614442d4944103264d9a02dc16301420224233863d0185008e0118466805b16a41be834b16a65c94bda40238026019c00580b700b6008cab08091095e2be430195ff0b7a0d22011c00b0b52004405b803d0026016c2ab887b113e00b426580890c7a008c2578aed00e22be2011c00b0b52004405b803d0026016c2ab887724e201a4115802d011a008c1d383a106fa1a742888459064200940a087950fc2088c8494023816e016c04680890c7a004c008803d005a132c00585a90046318c30a9437137e54ac2f581d30b8247aa011c63d001616a4008803d0aae21ec44f8877114e49c4009805b00d2000c033851101ce54ac397957f0c2626bc4d9942b0046184492d80eb0049008e190981f0046306a075c1410cd204f2073c00300ce16f410a910105f20f7c8e9894a80b7004401e800b0946115430480a1011218f402d40c3802200f400584a308aa182402dc4e50c2a26fc02d9536816f004c047c067005501c60e18615286e26fc46380b703a500ae13084ff07c1004e00585a9000600ac061955508ce004c047815501ce) (ReplayFast.packedGroup 6 0x361a008c011003b4a5400140118092000c2338011003a002c3b585cb004e4ff41768299102a206440b932f0f56227c028864d03d25cd41c081c10055012600581bd0006119c008801d0ed60d6440a932f009207a4028c2ed30d5012600581bd0ed60d6440b889f10321eac40a88af0b9641bc9fe9735005613ec17689f8805718ec03780c8803b002c3b585cb004e4ff416a82ed06ae3e8c40a881903d222bc3d5801d0ef25cd44fc8370803b0bb49fe89f907d90046005876b0b96000c01393fd00220b5403682ed06ae0fb440a88af13f1004600884c500160b64c70401180ce000c036800b0b960bb4a9395b927fa20544578e5f13f20d32001c003003a002c17693cb00060074008803d08ce002c17694e1005612a426288e48057002c01e82ed29c220643d585950b9601b43bc871d1f4602740f49735047a12f48e48b1a803b0ec400e80030b960d6c0599104803b000c17580f680230cc400185cb076202cc00880648007000c028801d0762001c0d584be803b000c00e85c9009100761d88003097e0144005801d0056016c0128339064244d433d93a71032204c40b83af164e33fc61b87b7114e227c39792bb090a4c3202dc00b076202cc13c82e70c0e205440c8837265e1eac8828301285e0e24034806d00b60f241b9830c80d3110cc4584e280b701b406481850439014611f801d8006119c198801d009313041d7401d8982166c5b584e3164e185c0dd93dd0ec20ccc67f40038006119c02485c900a2016c00e83330c7e06ec2858b6b310233fa00ec0490b9201a4a9b81bf0aa21ce4307861713ce21d443d846f10ce1ea4036801d30560dac1c48b61013a11146d983e311422d9a034c0490b920ec4059859b09c601b40dd80c90f4e20dc1e683cb06e60e2478e405b88862b2cc378b2680a3000c37c4049875e11341fd80a300da070c06487a910f60ccc32e400380060ebc11f804880070ec4015822b0166000c16c823f1d56002ca6582e7002217240f4804909c62c9c190806d186e091408d9361102a206439c932f0f56201c10d929d00f50126925800a805b01b403d821b253a3882015c23f00161b5c0e084e280071724015823f000500ae3b783572a8e28a440a84e319be4cbc0368104804739348034013ae6a519a008c00b05ce0bd2005c00b0046000c009802b002200b426084f3096a4b7c43a8867009201441d58ae9187e0884b62405189e64b7c43b927110ea219c42484b5038616a40288aef18da051c02d86ed121e026c60e4051b14e23c431584470712561463196c515d9012600580230006004c0158011005a13cc96f887510ce212425a84c1064a0124b1d8c17183a18ac03840498002111c11698a7034230fa016c4cb038616a42fb84c1096a02541c698a711e218ac223838909b61554052887510f610dc3d48147254e12bc03383a88023002c01181c3005616a4009800300220e9c1d0837d0982142425a8095071a23c4315838909b6155405296a310ee21ec39c88a70f524a9c03383a9095e1a7468e809b08b10046005801300560044044802d0092008c0e185a9000613042849447096a155443a884904a2310403f806a8093094463a402d8016008c0e1802b0b52004c001802d15f2130428584b5288a09742aa8c6d00fe21d447880fb18c500b60058023038600ac2d48013000600b443c887510ee21ec9da87f5109249c445387a9113e12d4024807f00a22bb40348aee80a312d4016887724e221d4424805b00a201c2035cc5b18ca01a6035958480a312d428484c1005a21ec44f80510f5221dc9388875109221e442d85a90106629c4788447071256144d7832100d2009439c872f0dd61ba433b80f90c7216fc24982b102e5020e0e18c59254e561420a97ee80ff004404482cd18ca18f45a4405b8a12070c02d407183923074035c38911e101a699484810061012628484c1038631045748049182e016e377930b090a4ca2024c1c30b52486c1908253004a012433b80f91a3a064c14a872f04260322016c50925bd00460058023038600ac00980030022102c283929f10f61ea4016853b010a2be41b284c1096a318c12e862b18d900b6005802b0026000c01684c1096a097463681a1075200044788f6507a900b600580230386250439c8d2a8047004c0058023096a0f02011c0030016004c011832f0982137c015834b094616a400885090c56629c47884e5071200b404480a10c0600c422a919906e6120c00084d92d0900b625186150a120cbc2c885930816094401e8455253e4d44a9a95a510ea17fc2fd85bf032602a40538849086622a4bf892970f2e154c3df83210dd2243c01240238026002c001802308aa00b426f84bb0782071c00381c4805b008c22a802b06961bb400584f70026000c016880b064a00040e381790aa663bc012943308b500b6251887d10764a7c0c384d500020684116402380560d2c37684cb0946002c001802327dd00ae005833d0056115419c8327004a154c0a284a30eda13b2015c003067a0b8c3b9801300161174015802d095e115c04a832713b608ec22c808909e2051404884b5267a0e34052862b09b500b622e82e30ee61c3c0168af115d2097c2f8832713b62b9404484b515de175c21c8add04aa091a016c76d005a03fc044402d85c61dcc4ed8339064e009415f84ec8057)))) (q (q (ReplayFast.packedGroup 6 0x134036407188ce04bc17c967d2a5e42cc11c90df07a901b609783d480d3032c09782f92d260f5202dc0250092119c094812f02620b64130806700d263bc03680cd00fe07ac9dd809d00f6002c001846700b608ac26b807080ff04c4097806931de01b402b88550d11016e8f6805b040e246203dc703206259b2038d5b50fc21e844128e7b10024314140972280db04bc2d24069804a01a40978f6a80d30124130806900d70c040d082e30daa119c0948131067e12cc35980372436626485980b108122c9416c842d05ad01a6024830105c60094280804905c603343308467045604bc16c800b04c209dc0f281d7040e40c41188f2500d2093c1df82811e5101a604a83ab100216fc2fd881f056247dc37495b514061224790404986b601a406580f704f201ac2de8207042233047a6828d0502012403684ab208101b607b8279009201a406582252a8a4b52035c0690196179c07b8279039a098403680410b3207f40d38d072cfa01bc038820300d501c6018910121560a0c234912103de443a037c5e7002a033405985dd27364a645bd406d80d203dc13c806d1e9a0a34140806f21560334868406f819601bc0da933a80df448418d953e80db01a406580f704f2080c13d828720c203341b08f2d1e8e43743a3825880d303dc13c806706b61484108827b050e01a483080cd15d63d1a034c26101ee0d6c03385210422080c13d807700d21bec035c27b116e0334817406986c20ec413c90dd00d207c4302907b216e3aec86c822b0d1d01a611f938a80cb45640438ed480b74064103907a80b3382c90484831bdd014e1a9952705a90146097870c809f119c00180ce809308fc00e4039847e00aa016c05106560ccc3bf86e12e0635b4c4b877f005a1b8c34883b1065608fc029804f0092020446e85ed0056019c7f185ef074a00e42ba818f1002263493181bb0146032440f86170ec21e948fb864e805b0cac11f8053009e0124040802b06be019c19992950efe09840ab801d1fc617bc1d2802d075602542ba818f0ec206ec9da9875287a2fea029c01d29150146195877f047e37c436e9873044e07ea027c35b1d2100ae02780510056119c198805307864a842a5405388ce0c6c198802b00a2013c2868151158206cc206404f80a200ac23392950a06105c198804f158d0146028805908ce4a54029405180a2119a02cc467066600ac23383350eda0cc407f8acc80a70ccc5b64051866614a2015c46706b6119c1958467003a009401580cd00a201640298121016501667c286a100bd0146233801d004a00ac066826106660734198813924de4acc028877f252a0c6c06e801b08024464b528b5916ba2b0c3d98b4280a3098423380cd25164b1471f80250006014c2e2849b28e657141bb8a15103e57d470c402b88ce073401580e500a2522c95990fa80a3009402880530006119c199805b00b20c6c59f8b5d0fe22d0a02dc00316b601660908df080a70bac16e8b4080a3119c0e6877f02ae098495e94611d220e9446e802d1002207c8fb95b500931c14311821104064082016c93304c20e941d883b3077e038c82790f304063faa015c4670656007608b81cd026e491435783312179006e0168001019a00b400d846706561dfc17b802508020de200dc26100560f6402480cd2532037401685d30456006c4e997af073e1dcc02885f9003a092469b82c5085e0d042018e65041e440a028c0cd003600ac94c85d30bb209cc00ed717265a08f200dc02b04c20f6402480cd253203742e9928531a608f42209821003645fc02885cf25b2098400e8267004901462bc917b07fa14dc0ff40498056037406685d904c24a543be80d7015e119c35b83d93042453a016c13900570334130801500561c3401280730852010481d849f06f100ae00a8261085200ac03986cc805703343324029825601cc090812505ce15fc6d28024803b0d0429d91250545005e2ad85ad0c41004606a893080070ec4001801d00220e3cadc80b3252a0a94c2a86872d11004600e81190006004401393fd0762019c94a84670016197c014801705b20bc491980511fc208f43a9942c802f032c2f38edd002e63e40fe8fe105e500a61d88003003a4a5423380cb00ce00440e7802727fa00a42ef8edc8053002c32f94cb06aa2054997833f30aa0c04223802900a20b0a014c3b12c12486c0f4821d0b9206742da896d078900761d880b3003a002c0158049005a179c065804103fa00a4499805918161bec97d402d876200740168466809300ac00e8467025e0ec4016c0b308360c12015c02b00064ff400e800b0cbe00b416c835510321eac233822b0022009c1d880b329de106c02d804900da01ec7408e031c4237b494e402b80064ff400e800b0cbe00b416c8355102e227c40c87ab102a4cbc2338011004e0ec4033841b00b6012410e81c10ef207a4b9a802b099d014604e80b928da0fec22184eb0b9241ba016c01d0016119c0088003004e0ec420d805b009201b4016404987f6110c837942509d500b61d88011003a119c20d800b00064ff432f976310321eac0628779102e227c40a932f038202cc013805b009209e411581cf00a2022c01581e91f4600b410d80cb00a64a740558393213611dc79b405b87624ff42e4819d0b6a0fec9bd88190f561de4028d425099d012601286890516) (q (ReplayFast.packedGroup 6 0x94130829b04560364053800f00ea00ec90d85e11a620c5cace964480eb174c2ec86d90da201d42c190bf2cad02c60148df32e3a3d2c47788d88147098401281e303ca00441d8840b06b60a6c115807f01b20c2c051801f067e0c0c0028377103e47dc0108ee5015f003c83c82832131028e205802504c20a6c115807f01b2029c2d685c506b60c2c1808117055e078c0f280110762003c014815d27764194b0480a3034e02c43a58d05259a1c3cc638409015e0ddc40f88210f9e224405b820503e637ea05bc029016e402c2349062816f53acc27901c815f003c0148fb7050660b2053c00f21860db451d8f7b050606bc74440a3a77602d4a33407f8022098403f406f86ba0c4a022c00f0052412c10980a28023004413c8045081600a419584670456019413080cd29ea4a2c91187c30f9647dc412806f06ee09e4233822b00ca03340da80a7010f003c1348029244a021c8e988f1259a0762032c0290856059403240a788ce08ac13c80290166013c032c0651c6d0046014826129ea0094022840b001e004404a81e500ba016c07780a700c2033445b828904fe0ab468b8307103e209c41091f70f462244056949b1cf65264c2781bb028a1bbc3b084810f7102b600788b721120a0c83b406180ba079401494f5004610ac01683770016119c40f82e7045647dc03040a7804a01740f2802929ea02cc0118df108560ddc40f91f7014e08fc047c0292566073404740a78166119cbd2822b00c3029c88f401184c20094022800f0052000c09a8661019a079c008868b23a501760148211042638da022c0450b56011405981b501b2098414d8025015a018414d804504c20364059805d004a02b41ad800b05b20254a938817113e2064428883b0ede1b442de800f012a10bc0c180b7062a18ea056c00f07a501762d581b501660364130829b001e00a401292fd00ba018620d9791314d017600780290add011614d822b081600a402e8279054a0a9c6e58b7d24461f0c8fb8261015e382c022405d8536017420d806104c20d6c00582d9015a0254a938813114e206441d800f005210bc21484f107c60ea403c83ab012a1dbc19f921b05de4c0c05c975f181a066c3308ce51a0902e65818b8319490186056829b00ba106c1ad800f0602090c69b96090d6202e431780610052096c00582d9012a549c40988a710321edc012842f0852354c278911307c60eac177817f260602fc66d80ef1a4e588409f8e5b02de2c0205fc3ab195e19bc17440ad80520246130968880c31a1c03080ac80f30b8c03c405d85360d6c16c802904c2390c02e80bf00160254a93881910a220ec012800f085e02dc0c182770426024205fc02500520b8c19e877301565604b4b92750d46257202ec35b00160b6401482611c860254a93881910a220ec14d800f0602096c02e80b7867e486c1d58095085250941f182ef26ba2bf45c18c9280bb50bc9fe802900b9028600780291c56084c05040af85fa000a056c0250157003c0148174815314e49fe8532814f56d484340a5a18a3a22051c00f216e0a0c8ad40a1801e3caa02dc00f050a033402d409fa0fe56d4876409d801e22dc86d4097801e00a418f4091801e00a41598de6801f0984007408fa48a43ea032c0290856084c88f929d210d0116014807b0426019200cc5c5003606d2007c019053e037c014808f0ea20d6c233800f118259f418085731a4e08e405a8d3112b9003e00c800100320a7c084800f011e0d6c23382c12e6a002c16c802501de094c029812d05f220543fa8293012217142d6955107760c9c11c851b06ba1334b0f84050089024600c829f011e0b641ad846705825cd417c80030016014c40c87ab102e227c01280ef04a620543fa829300fe002c0128647012a588433a93fd08fe325c01e937c811f006414f808f063608fc00e9430811f006414f80250016023c8e5896905ce35da047c46700320a7c01480df0122023c39881f7142201fc00d801f0a89023e014932d011d0246233800b0052006414f802501be03bc129809103d208d411b873105961d743a0817d069e07840dc8359102a1fd404b809d22fe16f41738fa322020a4c924867707550276005802501de1b8433082e70525025e005802505ce151469a82408123119c04880cd01664a6449d4091805237c2047c23d0ea6493203fc02907c1006603f835b07aa0364150802900320226ab193f6803301fc1ea80d9054200a436a80892ada54bc00c808ba2164fda044c2f900fd021e01496ec810b00a4a39928f1c19020e3e191f700dd01c6038925280ff00a409c407b9ba6393cada8e1a80e3083cba1406f80de083c75e90ed034a41fa037c0291ba6393c0d28e1a804700a401140618d960b8c7a2401380260f5a02dd0d52d2101360978058809304bc03884668087010c4bd402984c2013401480490e1a016606585e7008204ac037859880af009c6bd40498052032c2f3804d009207f47554049809a098c026804908ce00a400582e7004a013c038821104c263e41889703047a015c6ba874300b60164150936300c101c606585e700823bdc0fe859f062228dc2dd40298092119c026800b04c2019c1d880730a42084417380250052016c70580590d9a045202dc22b00c900a6005801500521c32026c12f04c2013415383d4809b016c024826100e2) (ReplayFast.packedGroup 6 0x9203ed8e5004901ee2d5802480f34eec0154077801a5792038c23d005501be05a802a80db08e4015406b853e0092034c1010049019e0068fc080cb00347cc4063801a3f3a030c23700550176083802480b709e41374047801a3f42022c00d043100fe006828e8077003414b4035801a3f4a019c62f005500be1558024802300346fe400f8022009400780070242008e173800a8023003c003812100220a7c155800d062201cc366800b04c2168474c8429124e3012008c007001a00c406984831fed003e007833900220092010c00d0016119c173822b1fa23eb474a833b1f8a56d43ed811e802f00347e3400f801e0046006800700160b9c7e3400f804a0cdc0038df102724acc14f810702020f7c8e990f900c607841248b8d0319001e00b8013000e003c006800305f209847ea91d305fe0b1c0978279006e106cade98a700f2159c2b989690d1a3dba007c00f0662004c04a800b0ede0b641aa800d00260254007800700ce0b6440a932f043e17040b182612cb200847d794c50009003e1ad80070026005c011800f05c600a2007c00d000e005c13c830105b2002c009809500464ff401e96d710321eac40a932f08ce019c00887210e4e45cc01b821f0b8e003a008c00700460c9c00982d927fa016c00b8279060204bc13080350022558c12684be8047001c009801700460be41308279025e032c19f80292d26486c00698bf0a8d00a6130812f006a09e4034801080470034003801704f20c04009809500161dbc16c8355102a4cbc1d584670252019c011804503d2085a011c00d012a002c3b782d906aa20643d588150fea019c13c82532ac60a4401b866f001d001e1ad8023000e00041308fe3008e007c0e3800102c6173403e808c80470034017800d002e09e4011927501de004c16c802905f2002c02988150fea0a5c33090112ec200ec3b9808a8053004c011801704f203bc0148fe3006600fc00f800d05b209e4005830100a6205499787f5052e5884193805b097e1ac412681e9084e0864889842f0be5016e0068633201100fe00693fd023a0cfc344962108160c0c80b8fe51f66281c75140298026008c096801704f246fcc0785671ec64fda011c00d004600a417c83b923a64fda017c2612bf500a600180238026005c13c82d904c200bc0118029001600ec1718327002209c49fb403b801a014c40a87f5075603c446986772d762c0a014c2d9002e004c130802f0016014c40a87f5005209e4180811708ce4e3401d80bb0e4e1c848b993ba807700bc00b827901120042014c00d04f21a24b1095d30021008e130802f002e4ff41c79761001a09e4344801108c23e4a00fc00d2cb1004e0068013069204bc098809900ee0e7413087d1034258da009c35b001a098416c83490016014c40a87f5265e005c13c812f02620264094846700ce085c0f4806d0cc20a44129801300d50046006827903aa58e451d836d00222004387881f067e47dca8e4011801a0754b1c8a3b06da1074b4f400f88fe325c0e092a6801b007c13c800d001e00a40088261019a04d414482ad251600fc13f80ad00fe107440080810bda15d440f926302c647dc38781f90109004600680290856004400f805d013a016c3e980231be25a24042822b047e002c173911f210e5a64051401f8052007c130800d019a53d494592230f8647dc01280e50456006401d80611c16021c001406184c20034014807080770034014807b041e027c75e401f801a0194012400d801a005e01282a5054e1692006c061007603641ad846704f20044007830b001a48941678029002e107c83440178456003c0148021015e641c83481af2ec90036093812d06b60c2c130827908ce003c18085ad002e159c00f93fd067e486c022838b02b6101c0064045867e4eec8d882ba803f02cc1ad830104c2119c0228235084e007c164806e808b003c01497352c124eec05a888880770114130827900c20d6c233822b00160b64008800f0052000409681272d12014c40a87fb01060b8c36a86cf012e00ec060921b1b36457a041c02904f25a241ad84670456078c0f283012fb2020c04780b0812f003c91281e303ca0b640088029016207a48e983dd11e23214a2d8bf6808b01840008261008a0d6c23380110052025c0608083014208d469384e1015102860148f4b083a236204bc35b05b2002c030800100a620643db802904c20044b448045014203bc233822b03c6079408680b1037a08d4693813f08f605ba030c09701b2018204bc261015619841ad8011001e00a49c692b7014a0b8c9128097000e0ed401381a109e24c5420f817a812f0d6c233800b04f20b640078029067e341490d86e70e9a08f48e9809707ba0eac0d88a02814b00a4055938d06b6119c13c800f0602045c9dd808f884e0b2448e4083805203f203ac2a50049018600790c314760d6c7bd8467050608ac05280a6802301d400883b108160984041801b00c2382c011408380520984a7a807500220ec4205808f04f2382c01180cd2516020c91140a399da0c1a047c01100ea0984012805d00b601fc007802900024acc042823f24ea353408b82d307c2007c6824085811e119a03fc029010a079c240892e80cb0cac076806480eb09842058011076201d413c8e0b000901d60518685014601fc36c801112ca0d6c01484ff0816))) (q (ReplayFast.packedGroup 5 0x2541d58761000a01ac1ac9225102a4cbc94c93a700e26464033401381da03340e780d70b3a4a642ed97cf0055004600780b5000d003e0038001001202cc00180ef000a03dc04d8181005e002c02783ab00a6018c02380351032189c33687130f6e06f49858c2e800f001c002870d0271001e07b802503020bd400380050012003c04f81390dc25c0c03e80cb00862bec038922523a623c4055808a801f002c00180ad0756018c3228a0b0c4d001e004805501ee03b40028edd0012028c0e780f7013e04e403f808f04c23c74131974d0dc24af43be8db90101001600380cd001206d4059824b04c201ec18582f9000a032c0979343208e00dc01495c31e2100160038261019a4a2c004824b061601ec00585bd05b2014c00f8815102e1fd444f801301de00ec01f81dd0c92001403b801106c622c404a881f0ede220c31d4009801e00c400d8015066603dc00480190072007402f4015801e00c401081210e1a008c00a8261085201cc0544021801e03340108031006601ac0c082f5001e5bb4076800b003609842de81e90b5e018450882010a8a19ec40a8819265e21f402282ed05c244d402887e513ee012a028c60d2e2a4b7c1d64021801e00c413083b10046011c0668eb9004100ce09c803186b6003c028806500020194037800f0da203bc16c80750016014c40a87f5007e094c2ec8079017a0384076842700da349c0578031064e5ce411d4031815e03b401980ef0016014c40a87f5007e094c01d800f04c23fa490d867705b6567407484292ec200c437e8cd3090259ca03cc5d90ba61b442c18d310bc23fa2037c06501de0b6403a800f0016014c40a87f5007e094c07682610106049c049809d00f2582403788888127002c0298815265e16f4033c1e900890196007801381b21692007c0650002003c03380130059019e1a48013001e0ccc09080bb0072007417582dd182a103c1d68ae303764a54607851127d5019600780b7002602e404981210176007405280891b1a09f4032820b00cd02ee07b800e8173003c01c8013039a4b840998087810e37c205bc039001d02d603a802f0dc102c6129803e804b08ac072802480930124012401d84f208ac00e405784f2015a027c04f0049010e0218024815f09e485f400d801a076a015cd3d005502b601580cf004902ae1c9802481531b3401240a784f21002052c27915d5028e20d802a8097003402540a184f2341204fc02b31f2009204ed73500550266756802a812f09e4bd2400984f20022047d6dd00550236006935a811700342a340898456522a043c22b21f502160128ef70055020e13c956881031754012407f92ea) (q (ReplayFast.packedGroup 4 0x9c06b929501ba4acc09c80a70141000e0068009000602540008007000a002c199854d00721d841a3801d0c2e00b42de80cd2eee38fc0f38f850e221a442a1400b801a000c000800701da002c0048095000a037415b92b3265a04e410080ef26f220543fa800f05c6054c94c831900e1003e00580a105ce02c2006c009019600040038005001a0c6c01c801d04c200b402d80cd009a09a2006c0ed0012032c2f38001000a0034020826100b207f4b818098801b001c002800b05ce098a001c0130002001400480dd001a000c020826100b2167c78e400d82ae1dfc32a82610119000e38680ed000a4b8c00080092e0601c46db800c8003000494a8009001e032c0008003000e001402b8010800300240018095001e02cc00380050002253c971801106620ccc2d3831b007207340448ae718563a4449988571b1a06fc0b493eb0c95004604b82628003002400780cb000e010400091f4801f003c00480b2801f000c0048005000e003c04b8016801f001495992450072073404340078012001c007826101ee004402680488027098403b4011800e01a400780f700ba161c00980ed019a0044130800500d6489494c89ed23a601c2009c0910023004406685bd001e03dc003805d000a004c00380090002003c0c080f101ee00f407680850016) (ReplayFast.packedGroup 0 0x280070002003400193fd0efa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39262 : (runProg 6 (evenMask 217) (s39262,get4 s39262 0) p39262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h42 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39262 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R (R Z7278 u82 82) u108 108),(R u1 Z4 1)⟩,⟨Z969,Z4610,Z969,Z969⟩,⟨Z1918,Z5616,Z1918,Z1918⟩,⟨Z2765,(R Z6760 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R (R (R Z7427 u40 40) u85 85) u104 104),(R u1 Z200 1)⟩,⟨Z1296,Z4850,Z1296,Z1296⟩,⟨(R u42 Z2150 42),Z5752,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3004,(R Z6881 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z488 76),Z4130,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u76 Z488 76)⟩,⟨(R Z1442 u84 84),Z5152,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2356,Z5872,Z2356,Z2356⟩,⟨(R u127 Z3154 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4448,(R Z7813 u118 118),(R u94 Z713 94)⟩,⟨(R Z1760 u106 106),Z5517,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2539 113),Z6482,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),Z7160,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7304 u85 85),(R u65 Z29 65)⟩,⟨Z1037,Z4686,Z1037,Z1037⟩,⟨(R Z1948 u40 40),Z5659,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6790 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R Z7485 u85 85),(R u15 Z305 15)⟩,⟨(R u94 Z1321 94),Z4871,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2211,Z5777,Z2211,Z2211⟩,⟨(R u127 Z3045 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,Z7686,(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5183,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2378,Z6120,Z2378,Z2378⟩,⟨(R u94 Z3210 94),(R Z7053 u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4514,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z745 79)⟩,⟨Z1808,Z5542,Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6632 u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3378,(R Z7182 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7342,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4730,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2027 u104 104),Z5712,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2903 88),Z6828,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z364,Z3875,Z7602,Z364⟩,⟨Z1369,Z5090,Z1369,Z1369⟩,⟨(R u42 Z2253 42),Z5803,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3092,(R (R (R Z6975 u40 40) u70 70) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z619 15),Z4366,(R (R Z7753 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5441,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4537,(R Z7851 u118 118),(R u15 Z766 15)⟩,⟨Z1833,Z5563,Z1833,Z1833⟩,⟨(R u20 Z2660 20),(R Z6678 u108 108),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3467,(R Z7224 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7384,(R u65 Z129 65)⟩,⟨Z1259,Z4812,Z1259,Z1259⟩,⟨(R Z2133 u106 106),Z5730,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R (R Z6863 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3995,Z7644,(R u65 Z441 65)⟩,⟨(R u20 Z1399 20),Z5118,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2330,Z5835,Z2330,Z2330⟩,⟨(R Z3121 u108 108),(R Z7010 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z669,Z4411,(R (R Z7776 u40 40) u104 104),Z669⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5479,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z6323 u40 40) u85 85) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),Z7134,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4574,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5585,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2697 u84 84),Z6735,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3524,(R Z7254 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R (R Z7284 u82 82) u108 108),(R u1 Z14 1)⟩,⟨(R u20 Z978 20),Z4618,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨(R Z2777 u22 22),(R Z6764 u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R Z7433 u85 85),(R u65 Z238 65)⟩,⟨Z1303,Z4855,Z1303,Z1303⟩,⟨(R u42 Z2154 42),Z5757,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3014 u106 106),(R Z6888 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4145,(R (R Z7672 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R Z1468 u30 30),Z5156,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u42 Z2360 42),Z5992,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3165 127),(R Z7037 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4458,(R (R Z7820 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R (R Z6541 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7164 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7325 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z4696,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5663,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z6811 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7574,(R u15 Z320 15)⟩,⟨Z1330,Z4882,Z1330,Z1330⟩,⟨Z2229,Z5781,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4318,(R Z7739 u118 118),(R u76 Z599 76)⟩,⟨(R u94 Z1536 94),Z5189,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2388,(R (R Z6142 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u94 Z3219 94),(R Z7063 u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4518,(R Z7836 u108 108),(R u79 Z749 79)⟩,⟨Z1813,Z5549,Z1813,Z1813⟩,⟨(R u113 Z2621 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7187 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7359,Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4757,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2084 42),Z5716,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2921 49),(R Z6843 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,(R (R (R Z7613 u40 40) u104 104) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,Z5099,Z1376,Z1376⟩,⟨(R Z2267 u12 12),Z5807,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3096,(R Z6981 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z630 15),Z4382,Z7758,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6216 u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7105 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4541,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1841 u40 40),Z5573,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u20 Z2666 20),Z6706,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3493,(R Z7232 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3735,(R (R Z7390 u108 108) u118 118),(R u20 Z147 20)⟩,⟨Z1273,Z4817,Z1273,Z1273⟩,⟨(R u42 Z2138 42),Z5740,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2972,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z450 65),Z4006,Z7648,(R u65 Z450 65)⟩,⟨Z1407,Z5138,Z1407,Z1407⟩,⟨Z2343,Z5856,Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,Z4416,(R (R Z7781 u40 40) u104 104),Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5503,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7142,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z917,Z4584,Z917,Z917⟩,⟨Z1893,Z5599,Z1893,Z1893⟩,⟨(R u49 Z2705 49),Z6742,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,(R (R Z7260 u82 82) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7289 u82 82),(R u65 Z21 65)⟩,⟨(R u20 Z985 20),Z4636,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1931,Z5649,Z1931,Z1931⟩,⟨(R u63 Z2808 63),(R Z6774 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z262,Z3813,(R (R (R Z7468 u40 40) u85 85) u104 104),Z262⟩,⟨(R Z1310 u30 30),Z4859,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u42 Z2159 42),Z5762,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3018,(R (R Z6901 u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4153,Z7677,(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),Z5161,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2364,Z6008,Z2364,Z2364⟩,⟨Z3182,(R Z7044 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),Z4476,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z731 15)⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R Z7170 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z7330 u118 118),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z4710,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,Z5671,Z1977,Z1977⟩,⟨Z2855,Z6817,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R (R Z7590 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1343,Z4896,Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z5785,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6943 u70 70) u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4336,Z7744,(R u76 Z608 76)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5421,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2395 u106 106),(R Z6152 u108 108),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3233 63),Z7067,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4522,(R Z7842 u118 118),(R u79 Z753 79)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u113 Z2632 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R (R Z7199 u82 82) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R (R Z7370 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4764,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2090 42),Z5721,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2946 113),Z6847,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3885,(R (R Z7617 u40 40) u104 104),Z406⟩,⟨Z1389,Z5105,Z1389,Z1389⟩,⟨Z2316,Z5812,Z2316,Z2316⟩,⟨Z3106,(R Z6995 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z4390,(R Z7762 u108 108),(R u79 Z646 79)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R Z2476 u40 40),(R Z6232 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),(R Z7113 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4545,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,Z5577,Z1848,Z1848⟩,⟨Z2679,(R Z6719 u70 70),Z2679,Z2679⟩,⟨Z3508,(R (R Z7236 u82 82) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3746,(R Z7395 u118 118),(R u76 Z172 76)⟩,⟨Z1283,Z4824,Z1283,Z1283⟩,⟨(R u42 Z2142 42),Z5744,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2979 42),Z6871,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z465,Z4014,(R (R Z7653 u40 40) u104 104),Z465⟩,⟨(R u76 Z1423 76),Z5143,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2348,Z5860,Z2348,Z2348⟩,⟨(R u63 Z3136 63),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4420,(R Z7790 u108 108),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6448,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u20 Z926 20),Z4590,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1899,Z5605,Z1899,Z1899⟩,⟨(R u49 Z2718 49),(R Z6748 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3563,(R (R Z7267 u82 82) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7294 u85 85),(R u65 Z25 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4676,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1941,Z5654,Z1941,Z1941⟩,⟨(R u63 Z2821 63),(R Z6781 u85 85),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3826,(R (R (R Z7473 u40 40) u85 85) u104 104),(R Z272 u22 22)⟩,⟨(R u94 Z1315 94),Z4865,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2191,Z5767,Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4158,Z7682,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1527 94),Z5167,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2368,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2368,Z2368⟩,⟨(R Z3201 u30 30),(R Z7049 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),Z4498,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u15 Z741 15)⟩,⟨Z1797,Z5538,Z1797,Z1797⟩,⟨(R u49 Z2551 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z7175 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7337,(R u1 Z42 1)⟩,⟨(R u88 Z1165 88),Z4718,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2015,Z5704,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6824 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R Z7595 u118 118),(R u79 Z346 79)⟩,⟨Z1362,Z4901,Z1362,Z1362⟩,⟨(R u42 Z2245 42),Z5790,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3085,(R Z6967 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4354,(R (R (R Z7749 u40 40) u104 104) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5427,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2399 u106 106),(R Z6186 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3238 63),(R Z7081 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4532,(R Z7847 u108 108),Z758⟩,⟨Z1826,Z5558,Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z7218 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R (R Z7380 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1239,Z4802,Z1239,Z1239⟩,⟨Z2122,Z5726,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3939,(R Z7630 u118 118),(R u1 Z426 1)⟩,⟨Z1394,Z5113,Z1394,Z1394⟩,⟨Z2326,Z5816,Z2326,Z2326⟩,⟨Z3115,(R Z7000 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),Z4406,(R Z7766 u118 118),(R u79 Z657 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5469,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6276 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4552,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5581,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2687,(R Z6727 u70 70),Z2687,Z2687⟩,⟨Z3515,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3760,(R (R (R Z7416 u40 40) u85 85) u104 104),(R u76 Z185 76)⟩,⟨Z1288,Z4836,Z1288,Z1288⟩,⟨(R u42 Z2146 42),Z5748,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2987,(R (R Z6876 u108 108) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u42 Z478 42),Z4034,Z7664,(R u42 Z478 42)⟩,⟨(R u76 Z1430 76),Z5147,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z5868,Z2352,Z2352⟩,⟨Z3149,(R Z7026 u70 70),Z3149,Z3149⟩⟩,⟨⟨Z704,Z4432,(R (R Z7802 u40 40) u104 104),Z704⟩,⟨Z1750,Z5511,Z1750,Z1750⟩,⟨(R u113 Z2534 113),Z6470,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4602,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1906,Z5611,Z1906,Z1906⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6754 u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3574,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z7279 u82 82),(R u1 Z6 1)⟩,⟨(R u20 Z972 20),Z4612,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1919,Z5619,Z1919,Z1919⟩,⟨Z2767,(R Z6761 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R (R Z7429 u85 85) u108 108),(R u1 Z201 1)⟩,⟨Z1297,Z4851,Z1297,Z1297⟩,⟨(R u42 Z2151 42),Z5753,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3006,Z6882,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z496 76),Z4134,(R (R Z7669 u40 40) u104 104),(R u76 Z496 76)⟩,⟨Z1447,Z5153,Z1447,Z1447⟩,⟨Z2357,(R Z5962 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3162 127),(R Z7033 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4450,(R Z7817 u118 118),(R u94 Z716 94)⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨(R u113 Z2540 113),Z6490,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z7161 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7306 u85 85),(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),Z4688,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1955,Z5660,Z1955,Z1955⟩,⟨(R u127 Z2840 127),Z6806,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,Z7568,(R u15 Z308 15)⟩,⟨Z1324,Z4872,Z1324,Z1324⟩,⟨Z2212,Z5778,Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4182,(R Z7687 u118 118),(R u79 Z557 79)⟩,⟨(R u94 Z1533 94),Z5185,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2382,Z6122,Z2382,Z2382⟩,⟨(R u94 Z3213 94),Z7055,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4515,(R Z7833 u108 108),(R u79 Z746 79)⟩,⟨Z1809,Z5545,Z1809,Z1809⟩,⟨Z2594,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2594,Z2594⟩,⟨Z3380,(R (R Z7183 u82 82) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R (R Z7355 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4732,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2028 u104 104),Z5713,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6839,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z375 u40 40),Z3876,Z7604,(R Z375 u40 40)⟩,⟨Z1370,Z5092,Z1370,Z1370⟩,⟨(R u42 Z2254 42),Z5804,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3093,(R Z6978 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z620 15),Z4370,(R Z7754 u108 108),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5444,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7101,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4538,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z5564,Z1834,Z1834⟩,⟨(R u20 Z2662 20),(R Z6686 u108 108),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3488,(R (R Z7225 u82 82) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z7386 u118 118),(R u65 Z130 65)⟩,⟨Z1262,Z4813,Z1262,Z1262⟩,⟨(R Z2134 u106 106),Z5731,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2968 42),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3998,(R (R Z7645 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1401,Z5125,Z1401,Z1401⟩,⟨Z2338,Z5836,Z2338,Z2338⟩,⟨(R Z3122 u108 108),(R Z7012 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z671,Z4413,(R (R (R Z7777 u40 40) u104 104) u108 108),Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5484,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7135 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u20 Z878 20),Z4576,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R Z2698 u84 84),Z6738,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3525,(R (R Z7255 u82 82) u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),Z4620,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨(R Z2778 u22 22),Z6767,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3794,(R (R (R Z7446 u40 40) u85 85) u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨Z1304,Z4856,Z1304,Z1304⟩,⟨(R u42 Z2155 42),Z5758,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3015 u106 106),(R Z6891 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z512,Z4146,(R Z7673 u108 108),Z512⟩,⟨(R Z1470 u30 30),Z5157,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u42 Z2361 42),(R (R Z6002 u40 40) u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3166 127),(R (R Z7038 u82 82) u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4462,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z728 15)⟩,⟨Z1770,Z5529,Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z7165 u108 108) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7327 u108 108),Z35⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5668,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R Z6813 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,Z7575,(R u79 Z328 79)⟩,⟨(R u94 Z1333 94),Z4890,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2236 u108 108),Z5782,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6929 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4322,Z7740,(R u76 Z602 76)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5190,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2389,(R (R Z6143 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u94 Z3222 94),Z7064,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4519,Z7837,(R u79 Z750 79)⟩,⟨Z1814,Z5550,Z1814,Z1814⟩,⟨(R u113 Z2622 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R (R Z7189 u82 82) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,Z7361,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4758,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2086 42),Z5717,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u49 Z2932 49),Z6844,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,(R (R Z7614 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,Z5100,Z1381,Z1381⟩,⟨Z2295,Z5809,Z2295,Z2295⟩,⟨Z3097,(R Z6992 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z631 15),Z4384,(R Z7759 u108 108),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5459,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7108,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4542,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1843 u40 40),Z5574,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u20 Z2667 20),(R Z6713 u70 70),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3495,(R (R Z7233 u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3737,(R Z7391 u108 108),(R u20 Z153 20)⟩,⟨Z1274,Z4820,Z1274,Z1274⟩,⟨(R u42 Z2139 42),Z5741,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2976,(R (R Z6868 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4007,Z7649,(R u65 Z452 65)⟩,⟨(R u20 Z1409 20),Z5139,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2344,Z5857,Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4417,(R Z7782 u108 108),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u20 Z922 20),Z4585,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1894,Z5600,Z1894,Z1894⟩,⟨(R u49 Z2706 49),(R Z6743 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R Z7262 u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7290 u82 82) u118 118),(R u65 Z22 65)⟩,⟨(R u20 Z986 20),Z4638,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1932,Z5650,Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z6776,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3816,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R Z268 u22 22)⟩,⟨(R Z1311 u30 30),Z4862,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u42 Z2161 42),Z5763,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u63 Z3019 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4154,(R Z7678 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1483 94),Z5162,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u42 Z2365 42),(R Z6012 u108 108),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3194,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4478,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u15 Z732 15)⟩,⟨Z1789,Z5534,Z1789,Z1789⟩,⟨(R u49 Z2548 49),(R Z6552 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7331,(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z4712,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1998 u40 40),Z5698,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2859,Z6819,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3862,Z7591,(R u79 Z341 79)⟩,⟨Z1349,Z4898,Z1349,Z1349⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨Z3068,(R Z6959 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z612 76),Z4346,(R Z7746 u118 118),(R u76 Z612 76)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5422,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2396 u106 106),Z6168,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3234 63),(R Z7069 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4523,(R Z7843 u108 108),(R u79 Z754 79)⟩,⟨Z1820,Z5555,Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R (R Z7201 u82 82) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R (R Z7377 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1235,Z4765,Z1235,Z1235⟩,⟨(R u42 Z2093 42),Z5722,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u113 Z2947 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,Z7622,(R u1 Z408 1)⟩,⟨Z1390,Z5106,Z1390,Z1390⟩,⟨Z2317,Z5813,Z2317,Z2317⟩,⟨Z3108,(R Z6997 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),Z4398,Z7763,(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5463,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2477,Z6256,Z2477,Z2477⟩,⟨(R u127 Z3257 127),Z7115,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4546,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1854,Z5578,Z1854,Z1854⟩,⟨Z2681,(R Z6721 u70 70),Z2681,Z2681⟩,⟨Z3510,(R Z7237 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3756,Z7396,(R u76 Z176 76)⟩,⟨Z1285,Z4825,Z1285,Z1285⟩,⟨(R u42 Z2143 42),Z5745,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2980,Z6873,Z2980,Z2980⟩⟩,⟨⟨(R u42 Z466 42),Z4016,Z7657,(R u42 Z466 42)⟩,⟨Z1424,Z5144,Z1424,Z1424⟩,⟨(R u42 Z2349 42),Z5864,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3137 63),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4422,(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z696 u30 30)⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u113 Z2531 113),Z6458,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z943,Z4592,Z943,Z943⟩,⟨Z1900,Z5606,Z1900,Z1900⟩,⟨(R u49 Z2719 49),(R (R Z6749 u82 82) u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3564,(R (R Z7270 u82 82) u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7295 u85 85),(R u65 Z26 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z4678,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1942,Z5655,Z1942,Z1942⟩,⟨(R u63 Z2824 63),(R Z6783 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3827,(R Z7476 u85 85),(R Z273 u22 22)⟩,⟨Z1317,Z4866,Z1317,Z1317⟩,⟨Z2193,Z5774,Z2193,Z2193⟩,⟨(R u63 Z3031 63),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4168,(R Z7683 u118 118),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5168,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2372,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2372,Z2372⟩,⟨(R Z3202 u30 30),(R Z7050 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),Z4502,(R (R Z7829 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1798,Z5539,Z1798,Z1798⟩,⟨(R u113 Z2569 113),Z6600,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z7176 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R Z7338 u108 108),(R u1 Z43 1)⟩,⟨Z1174,Z4720,Z1174,Z1174⟩,⟨Z2016,Z5708,Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),Z6825,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3871,Z7596,Z349⟩,⟨Z1363,Z4902,Z1363,Z1363⟩,⟨Z2247,Z5792,Z2247,Z2247⟩,⟨Z3086,(R Z6968 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4356,(R (R Z7750 u40 40) u104 104),(R (R u76 Z616 76) u108 108)⟩,⟨(R u94 Z1545 94),Z5429,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2400 u106 106),(R Z6188 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3241 63),Z7095,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4533,(R (R Z7848 u108 108) u118 118),(R u15 Z760 15)⟩,⟨Z1827,Z5560,Z1827,Z1827⟩,⟨Z2645,(R (R Z6652 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3460,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z1242,Z4809,Z1242,Z1242⟩,⟨Z2125,Z5727,Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z6858 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3978,Z7631,(R u65 Z434 65)⟩,⟨Z1395,Z5114,Z1395,Z1395⟩,⟨Z2327,Z5823,Z2327,Z2327⟩,⟨(R Z3118 u108 108),(R Z7001 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4407,Z7767,(R u79 Z658 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5471,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6291,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),Z7131,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4554,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1867 u104 104),Z5582,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2690,(R Z6728 u70 70),Z2690,Z2690⟩,⟨Z3517,(R Z7251 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3761,(R Z7420 u85 85),(R Z190 u84 84)⟩,⟨Z1290,Z4838,Z1290,Z1290⟩,⟨(R u42 Z2147 42),Z5749,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2992,(R Z6877 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u42 Z479 42),Z4038,(R Z7665 u118 118),(R u42 Z479 42)⟩,⟨(R u76 Z1432 76),Z5148,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u42 Z2353 42),Z5869,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3151 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4434,Z7804,(R u94 Z707 94)⟩,⟨Z1751,Z5512,Z1751,Z1751⟩,⟨(R u113 Z2536 113),Z6472,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z965 u84 84),Z4604,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1907,Z5613,Z1907,Z1907⟩,⟨Z2755,(R Z6755 u82 82),Z2755,Z2755⟩,⟨Z3575,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7282 u82 82),(R u1 Z8 1)⟩,⟨(R u20 Z973 20),Z4614,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1920,Z5623,Z1920,Z1920⟩,⟨(R Z2775 u22 22),(R (R Z6762 u82 82) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R Z7430 u85 85),(R u1 Z213 1)⟩,⟨Z1298,Z4853,Z1298,Z1298⟩,⟨(R u42 Z2152 42),Z5755,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3012 u106 106),(R (R Z6884 u70 70) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z497 76),Z4138,(R (R Z7670 u40 40) u104 104),(R u76 Z497 76)⟩,⟨Z1464,Z5154,Z1464,Z1464⟩,⟨Z2358,Z5968,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4454,(R (R (R Z7818 u40 40) u104 104) u108 108),(R Z719 u70 70)⟩,⟨(R Z1762 u106 106),Z5521,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,Z6492,Z2541,Z2541⟩,⟨(R u127 Z3300 127),Z7162,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7320,(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),Z4690,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5661,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6808,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R (R Z7571 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R u94 Z1326 94),Z4873,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2214,Z5779,Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z6919 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4186,Z7733,(R u76 Z593 76)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5186,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2383,Z6124,Z2383,Z2383⟩,⟨Z3215,Z7058,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),Z4516,(R Z7834 u108 108),(R u79 Z747 79)⟩,⟨Z1810,Z5547,Z1810,Z1810⟩,⟨(R u49 Z2597 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R Z7184 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z7356,(R u65 Z70 65)⟩,⟨(R u88 Z1216 88),Z4753,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2029,Z5714,Z2029,Z2029⟩,⟨Z2912,(R (R Z6841 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,(R (R Z7605 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,Z5093,Z1371,Z1371⟩,⟨(R u42 Z2256 42),Z5805,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3094,(R Z6979 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),Z4374,Z7755,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5454,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7102 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4539,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1838,Z5565,Z1838,Z1838⟩,⟨Z2664,(R Z6688 u108 108),Z2664,Z2664⟩,⟨Z3489,(R Z7228 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3729,Z7387,Z139⟩,⟨Z1264,Z4814,Z1264,Z1264⟩,⟨Z2135,Z5738,Z2135,Z2135⟩,⟨Z2969,(R (R Z6865 u40 40) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),Z4002,Z7646,(R u65 Z447 65)⟩,⟨(R u20 Z1403 20),Z5127,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨(R Z3123 u108 108),(R (R Z7014 u70 70) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z676,Z4414,(R (R Z7778 u40 40) u104 104),Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5486,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6404,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z7136,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u20 Z879 20),Z4580,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1873,Z5588,Z1873,Z1873⟩,⟨(R Z2699 u84 84),Z6739,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3536,(R Z7256 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7286 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),Z4628,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1929,Z5643,Z1929,Z1929⟩,⟨(R Z2779 u22 22),Z6769,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z249,Z3810,(R (R Z7448 u85 85) u108 108),Z249⟩,⟨Z1308,Z4857,Z1308,Z1308⟩,⟨(R u42 Z2156 42),Z5759,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3016 u106 106),(R (R (R Z6894 u40 40) u70 70) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4147,Z7674,(R u15 Z524 15)⟩,⟨(R Z1471 u30 30),Z5159,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2362,(R (R Z6003 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3175,(R Z7041 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z729 15),Z4466,(R (R Z7822 u40 40) u104 104),(R u15 Z729 15)⟩,⟨Z1786,Z5530,Z1786,Z1786⟩,⟨(R u49 Z2545 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R Z7166 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7328,(R u1 Z36 1)⟩,⟨Z1141,Z4703,Z1141,Z1141⟩,⟨(R (R Z1975 u70 70) u118 118),Z5669,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2850 127),Z6814,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3859,(R Z7576 u118 118),(R u79 Z331 79)⟩,⟨(R Z1338 u82 82),Z4892,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2237 u108 108),Z5783,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6931 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4326,(R (R Z7741 u40 40) u104 104),(R u76 Z603 76)⟩,⟨(R u94 Z1538 94),Z5192,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2390,(R (R Z6144 u40 40) u104 104),Z2390,Z2390⟩,⟨(R Z3224 u118 118),Z7065,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4520,Z7839,(R u79 Z751 79)⟩,⟨Z1815,Z5551,Z1815,Z1815⟩,⟨(R u113 Z2623 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R (R Z7190 u82 82) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R (R Z7363 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4759,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2087 42),Z5719,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2940 113),Z6845,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3882,(R (R Z7615 u40 40) u104 104),(R u88 Z385 88)⟩,⟨Z1382,Z5101,Z1382,Z1382⟩,⟨Z2300,Z5810,Z2300,Z2300⟩,⟨Z3099,(R Z6993 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),Z4386,(R Z7760 u108 108),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,(R Z6220 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4543,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1844 u40 40),Z5575,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2668,(R (R Z6714 u70 70) u82 82),Z2668,Z2668⟩,⟨Z3496,(R Z7234 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3739,Z7392,(R u20 Z160 20)⟩,⟨Z1280,Z4822,Z1280,Z1280⟩,⟨(R u42 Z2140 42),Z5742,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u42 Z2977 42),(R Z6869 u108 108),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z455,Z4008,(R Z7650 u118 118),Z455⟩,⟨(R u20 Z1412 20),Z5140,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2345,Z5858,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,Z4418,Z7783,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5505,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z6428,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u20 Z923 20),Z4586,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1896,Z5603,Z1896,Z1896⟩,⟨(R u49 Z2707 49),Z6745,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7264 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7291 u82 82),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),Z4642,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1933,Z5652,Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R Z6777 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3817,(R (R (R Z7470 u40 40) u85 85) u104 104),(R Z270 u22 22)⟩,⟨(R Z1313 u30 30),Z4863,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u42 Z2162 42),Z5765,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u63 Z3023 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4155,(R Z7679 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,Z5163,Z1492,Z1492⟩,⟨(R u42 Z2366 42),(R Z6030 u70 70),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3198,(R Z7047 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4480,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z735 15)⟩,⟨Z1791,Z5536,Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z6558,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7172 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,Z7333,(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),Z4714,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2001 u40 40),Z5700,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),Z6820,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R Z7592 u108 108),(R u79 Z343 79)⟩,⟨Z1350,Z4899,Z1350,Z1350⟩,⟨(R u42 Z2243 42),Z5787,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3071,(R Z6961 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4348,Z7747,(R (R u76 Z613 76) u108 108)⟩,⟨(R u94 Z1542 94),Z5423,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2397 u106 106),(R Z6184 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4524,(R Z7845 u108 108),(R u79 Z755 79)⟩,⟨Z1821,Z5556,Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R Z7215 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z116 65)⟩,⟨Z1236,Z4766,Z1236,Z1236⟩,⟨Z2109,Z5723,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6850,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3923,(R Z7624 u108 108),(R u1 Z414 1)⟩,⟨Z1392,Z5111,Z1392,Z1392⟩,⟨Z2318,Z5814,Z2318,Z2318⟩,⟨Z3110,(R Z6998 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),Z4400,(R Z7764 u118 118),(R u79 Z648 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5464,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2478 u40 40),(R (R Z6266 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),Z7117,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z811,Z4547,Z811,Z811⟩,⟨Z1860,Z5579,Z1860,Z1860⟩,⟨Z2684,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2684,Z2684⟩,⟨Z3512,(R Z7248 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3758,(R Z7397 u118 118),(R u76 Z178 76)⟩,⟨Z1286,Z4827,Z1286,Z1286⟩,⟨(R u42 Z2144 42),Z5746,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2981 42),(R Z6874 u108 108),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u42 Z469 42),Z4026,(R (R Z7660 u40 40) u104 104),(R u42 Z469 42)⟩,⟨(R u76 Z1426 76),Z5145,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2350,Z5865,Z2350,Z2350⟩,⟨(R u63 Z3138 63),(R (R Z7022 u70 70) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4426,(R (R Z7800 u40 40) u104 104),(R Z697 u30 30)⟩,⟨(R u42 Z1723 42),Z5509,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2532 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z960,Z4598,Z960,Z960⟩,⟨Z1901,Z5607,Z1901,Z1901⟩,⟨(R u113 Z2738 113),(R Z6751 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7299 u85 85),(R u65 Z27 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4680,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1943,Z5657,Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3828,(R (R Z7480 u85 85) u108 108),Z300⟩,⟨Z1318,Z4867,Z1318,Z1318⟩,⟨Z2197,Z5775,Z2197,Z2197⟩,⟨(R u63 Z3036 63),(R (R Z6913 u70 70) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4174,Z7684,(R u79 Z551 79)⟩,⟨(R u94 Z1529 94),Z5170,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2376,(R (R Z6082 u70 70) u108 108),Z2376,Z2376⟩,⟨(R Z3203 u30 30),(R (R Z7051 u82 82) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),Z4506,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z743 79)⟩,⟨Z1799,Z5540,Z1799,Z1799⟩,⟨(R u113 Z2570 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7178 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,Z7339,(R u1 Z44 1)⟩,⟨(R Z1181 u85 85),Z4722,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2024 u104 104),Z5709,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6826,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3873,(R (R Z7598 u40 40) u104 104),Z353⟩,⟨Z1364,Z4903,Z1364,Z1364⟩,⟨Z2248,Z5794,Z2248,Z2248⟩,⟨Z3087,(R Z6972 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4358,(R (R Z7751 u40 40) u104 104),(R (R u76 Z617 76) u108 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5430,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z7097,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4535,(R Z7849 u118 118),(R u15 Z761 15)⟩,⟨Z1828,Z5561,Z1828,Z1828⟩,⟨Z2647,(R Z6656 u108 108),Z2647,Z2647⟩,⟨Z3464,(R (R Z7222 u82 82) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7382 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1248,Z4810,Z1248,Z1248⟩,⟨(R Z2130 u106 106),Z5728,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6860,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3990,(R Z7632 u118 118),(R u65 Z437 65)⟩,⟨(R u20 Z1396 20),Z5116,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2328,Z5832,Z2328,Z2328⟩,⟨Z3119,(R (R Z7007 u70 70) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4408,(R Z7768 u118 118),(R u79 Z659 79)⟩,⟨(R u94 Z1645 94),Z5472,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2503 u108 108),Z6292,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,(R Z7132 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4568,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1868 u108 108),Z5583,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2695 u84 84),(R (R Z6729 u70 70) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,(R (R Z7252 u82 82) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3762,(R Z7422 u85 85),Z194⟩,⟨Z1291,Z4840,Z1291,Z1291⟩,⟨(R u42 Z2148 42),Z5750,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2995,(R Z6879 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z480 u12 12),Z4042,Z7666,(R Z480 u12 12)⟩,⟨(R u76 Z1436 76),Z5149,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u42 Z2354 42),Z5870,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3152 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4436,(R Z7806 u118 118),(R u94 Z709 94)⟩,⟨Z1754,Z5515,Z1754,Z1754⟩,⟨(R u113 Z2537 113),(R Z6474 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z7158 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z966 u84 84),Z4606,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5614,Z1911,Z1911⟩,⟨Z2756,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2756,Z2756⟩,⟨Z3577,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7283 u82 82) u108 108),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),Z4616,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1922,Z5624,Z1922,Z1922⟩,⟨(R Z2776 u22 22),(R Z6763 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7431 u85 85),(R u65 Z233 65)⟩,⟨Z1302,Z4854,Z1302,Z1302⟩,⟨(R u42 Z2153 42),Z5756,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3013,(R Z6885 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z499 76),Z4142,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u76 Z499 76)⟩,⟨Z1465,Z5155,Z1465,Z1465⟩,⟨(R u42 Z2359 42),Z5982,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3164 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4456,(R (R Z7819 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R Z1763 u106 106),Z5523,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2542 49),Z6536,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3316,(R Z7163 u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7322,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z4692,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5662,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2846 127),Z6809,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R Z7573 u108 108),(R u15 Z315 15)⟩,⟨(R u94 Z1327 94),Z4881,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2215,Z5780,Z2215,Z2215⟩,⟨(R u127 Z3051 127),(R Z6920 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4314,(R (R Z7734 u40 40) u104 104),(R u76 Z594 76)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5188,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2384,Z6132,Z2384,Z2384⟩,⟨(R u94 Z3216 94),(R (R Z7061 u40 40) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4517,(R (R Z7835 u108 108) u118 118),(R u79 Z748 79)⟩,⟨Z1812,Z5548,Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z7186 u82 82) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3672,(R Z7357 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1217 88),Z4754,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6842,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,(R (R Z7612 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨Z2259,Z5806,Z2259,Z2259⟩,⟨Z3095,(R (R Z6980 u70 70) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z622 15),Z4378,(R Z7757 u118 118),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5455,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4540,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1840 u40 40),Z5572,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u20 Z2665 20),Z6690,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3491,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7389 u108 108),Z141⟩,⟨Z1265,Z4815,Z1265,Z1265⟩,⟨(R u42 Z2137 42),Z5739,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u42 Z2971 42),(R (R Z6866 u40 40) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4005,(R Z7647 u108 108),(R u65 Z449 65)⟩,⟨(R u20 Z1405 20),Z5128,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2342,Z5855,Z2342,Z2342⟩,⟨Z3124,(R Z7015 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z682,Z4415,(R (R Z7779 u40 40) u104 104),Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5501,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6416,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z889 u22 22),Z4582,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1885,Z5598,Z1885,Z1885⟩,⟨Z2700,(R (R Z6741 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3540,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7287 u82 82),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),Z4634,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1930,Z5648,Z1930,Z1930⟩,⟨Z2806,(R (R Z6772 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z258,Z3811,(R Z7450 u85 85),Z258⟩,⟨(R Z1309 u30 30),Z4858,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u42 Z2157 42),Z5760,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z3017 u106 106),(R Z6898 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4148,Z7675,(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),Z5160,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2363,(R (R Z6004 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3177,(R Z7043 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),Z4470,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u15 Z730 15)⟩,⟨Z1787,Z5532,Z1787,Z1787⟩,⟨(R u49 Z2546 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z7169,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7329,(R u1 Z37 1)⟩,⟨(R Z1150 u24 24),Z4704,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5670,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6815,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7588,(R u79 Z335 79)⟩,⟨Z1341,Z4893,Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z5784,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4334,Z7742,(R u76 Z605 76)⟩,⟨(R u94 Z1539 94),Z5420,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2394,Z6148,Z2394,Z2394⟩,⟨(R u63 Z3232 63),(R Z7066 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4521,Z7841,(R u79 Z752 79)⟩,⟨Z1817,Z5553,Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,Z7367,(R u1 Z101 1)⟩,⟨(R u88 Z1228 88),Z4760,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2089 42),Z5720,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2943 113),(R Z6846 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3883,(R (R (R Z7616 u40 40) u104 104) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨Z2303,Z5811,Z2303,Z2303⟩,⟨Z3101,(R (R (R Z6994 u40 40) u70 70) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),Z4388,(R (R Z7761 u108 108) u118 118),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5461,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2475 u40 40),(R Z6222 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),Z7112,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4544,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1847,Z5576,Z1847,Z1847⟩,⟨Z2678,(R Z6715 u70 70),Z2678,Z2678⟩,⟨Z3498,(R Z7235 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3741,Z7394,(R Z163 u12 12)⟩,⟨Z1282,Z4823,Z1282,Z1282⟩,⟨(R u42 Z2141 42),Z5743,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2978,Z6870,Z2978,Z2978⟩⟩,⟨⟨Z459,Z4012,Z7651,Z459⟩,⟨(R Z1417 u12 12),Z5142,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2347,Z5859,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4419,Z7784,(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6432 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R Z7147 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u20 Z925 20),Z4587,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1897,Z5604,Z1897,Z1897⟩,⟨(R u49 Z2717 49),Z6747,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3559,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z7292 u82 82) u118 118),(R u65 Z24 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4646,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1934,Z5653,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z6778,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3823,(R (R (R Z7471 u40 40) u85 85) u104 104),(R Z271 u22 22)⟩,⟨(R Z1314 u30 30),Z4864,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4156,(R Z7681 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1499 u85 85),Z5164,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u42 Z2367 42),(R Z6062 u70 70),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3200 u30 30),(R (R Z7048 u82 82) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z739 15),Z4494,(R (R Z7827 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1796,Z5537,Z1796,Z1796⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R Z7173 u82 82) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R (R Z7336 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u88 Z1162 88),Z4716,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2002 u40 40),Z5703,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6822 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,Z7594,(R u79 Z344 79)⟩,⟨Z1351,Z4900,Z1351,Z1351⟩,⟨(R u42 Z2244 42),Z5788,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3074,(R (R (R Z6964 u40 40) u70 70) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4350,(R (R Z7748 u40 40) u104 104),(R (R u76 Z614 76) u108 108)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5425,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2398,(R Z6185 u82 82),Z2398,Z2398⟩,⟨(R u63 Z3237 63),(R Z7079 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4530,(R (R Z7846 u108 108) u118 118),(R u79 Z757 79)⟩,⟨Z1822,Z5557,Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7217 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R Z7379 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1238,Z4799,Z1238,Z1238⟩,⟨Z2121,Z5724,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6855,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3931,(R Z7626 u108 108),(R u1 Z415 1)⟩,⟨Z1393,Z5112,Z1393,Z1393⟩,⟨Z2319,Z5815,Z2319,Z2319⟩,⟨Z3112,(R (R Z6999 u70 70) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),Z4405,Z7765,(R u79 Z656 79)⟩,⟨(R Z1629 u30 30),Z5467,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2479 u40 40),(R (R Z6268 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),Z7128,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4550,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5580,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2685,(R (R Z6726 u70 70) u108 108),Z2685,Z2685⟩,⟨Z3514,(R Z7249 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3759,(R Z7411 u85 85),(R u76 Z182 76)⟩,⟨Z1287,Z4828,Z1287,Z1287⟩,⟨(R u42 Z2145 42),Z5747,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2984 42),(R Z6875 u108 108),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u42 Z477 42),Z4028,(R Z7662 u108 108),(R u42 Z477 42)⟩,⟨Z1427,Z5146,Z1427,Z1427⟩,⟨Z2351,Z5866,Z2351,Z2351⟩,⟨(R u63 Z3140 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4430,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u94 Z703 94)⟩,⟨Z1735,Z5510,Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z961,Z4600,Z961,Z961⟩,⟨Z1905,Z5608,Z1905,Z1905⟩,⟨(R u113 Z2743 113),(R Z6752 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R (R Z7300 u40 40) u85 85) u104 104),(R u65 Z28 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4684,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1944,Z5658,Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R (R Z6788 u85 85) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,(R (R Z7482 u85 85) u108 108),(R u15 Z302 15)⟩,⟨(R u94 Z1320 94),Z4868,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2210,Z5776,Z2210,Z2210⟩,⟨(R u63 Z3037 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R Z7685 u118 118),(R u79 Z555 79)⟩,⟨(R u94 Z1530 94),Z5179,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2377,(R Z6104 u82 82),Z2377,Z2377⟩,⟨Z3209,(R Z7052 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),Z4513,(R (R Z7831 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1800,Z5541,Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7341 u118 118),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4726,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2025 u104 104),Z5711,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6827 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z354,Z3874,(R Z7600 u108 108),Z354⟩,⟨Z1366,Z5088,Z1366,Z1366⟩,⟨Z2250,Z5795,Z2250,Z2250⟩,⟨Z3091,(R Z6974 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z618,Z4362,(R (R (R Z7752 u40 40) u104 104) u118 118),Z618⟩,⟨(R u94 Z1549 94),Z5433,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7098,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4536,Z7850,(R u15 Z762 15)⟩,⟨Z1832,Z5562,Z1832,Z1832⟩,⟨(R u20 Z2654 20),Z6672,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3465,(R Z7223 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R Z7383 u108 108),(R u65 Z128 65)⟩,⟨Z1254,Z4811,Z1254,Z1254⟩,⟨(R Z2131 u106 106),Z5729,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R Z6861 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z3994,Z7643,(R u65 Z440 65)⟩,⟨Z1398,Z5117,Z1398,Z1398⟩,⟨Z2329,Z5833,Z2329,Z2329⟩,⟨(R Z3120 u108 108),(R (R (R Z7009 u40 40) u70 70) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4409,(R Z7774 u118 118),(R u79 Z660 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5477,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2504 u104 104),(R (R (R Z6322 u40 40) u85 85) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),Z7133,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4572,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5584,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2696 u84 84),(R Z6731 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3522,(R Z7253 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,(R Z7424 u85 85),(R u1 Z199 1)⟩,⟨Z1292,Z4849,Z1292,Z1292⟩,⟨(R u42 Z2149 42),Z5751,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3002,Z6880,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z486 76),Z4046,(R (R Z7667 u40 40) u104 104),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),Z5151,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u42 Z2355 42),Z5871,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3153 127),(R Z7031 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,Z4438,(R Z7811 u108 108),Z710⟩,⟨(R Z1759 u106 106),Z5516,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6476 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z7159,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z967 u84 84),Z4608,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1912,Z5615,Z1912,Z1912⟩,⟨Z2764,(R (R Z6759 u82 82) u108 108),Z2764,Z2764⟩,⟨Z3578,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39262 ok39262)
