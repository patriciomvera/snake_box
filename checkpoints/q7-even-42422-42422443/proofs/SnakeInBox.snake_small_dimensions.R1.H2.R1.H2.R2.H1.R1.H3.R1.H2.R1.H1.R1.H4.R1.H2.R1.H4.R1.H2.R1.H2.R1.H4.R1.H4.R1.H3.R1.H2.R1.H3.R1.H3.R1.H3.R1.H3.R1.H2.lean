import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 118759201898546) (lf 57349)) (node (lf 121508719730829) (lf 107214598438966) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745223) (lf 963856087935991836) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 93467615510536) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 7969939299124273365052) (lf 9740205138888510980100)) (node (lf 1908901) (lf 117658683621460) (lf 1908901) (lf 1908901)) (node (lf 8707854107422429315212) (lf 1135009369000722478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 6936723446222775697420) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422773267) (lf 100066497314832) (lf 8707854105766852788298) (lf 3422773267)) (node (lf 11363464596172407341076) (lf 1116978477548142608) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 48934106603545) (lf 900822187572265018) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531562716496056) (lf 107762072190996) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101715094462613) (lf 89620667334684) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094124061) (lf 9297861658262689251352) (lf 4094124061) (lf 4094124061)) (node (lf 68725987057693) (lf 1008918474234003532) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056889) (lf 127554355527716) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8707746009480191049784) (lf 1335435)) (node (lf 1319055) (lf 981891933633462330) (lf 1319055) (lf 1319055)) (node (lf 1044953874296258756) (lf 9297996768450533867548) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 7969840191345168711688) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3375481) (lf 7969903274725300846660) (lf 5033517067)) (node (lf 1400973) (lf 1008923977362178134) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 113255335444526) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 103363488743436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1946361877) (lf 123158389325840) (lf 1933420) (lf 1946361877)) (node (lf 101717107957911) (lf 963870381587218448) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 918844280784126024) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846315739) (lf 8117540251321749930004) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161576596) (lf 100066497314862) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175930450870304) (lf 819738702581776408) (lf 175930450870304) (lf 175930450870304)) (node (lf 1135030266232520908) (lf 1008926169741606996) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3350935) (lf 8117459196424061763622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 129754720993336) (lf 9463472261)) (node (lf 10805813401) (lf 109964249923656) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 963856087936303132) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016103) (lf 108860778528776) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 8560280149878373056580) (lf 9887797105876965343236)) (node (lf 1360147563759878158) (lf 123158389456992) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 51133264076883) (lf 1008926169741606958) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 120955675049996) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 918817891968114712) (lf 1677910035) (lf 1677910035)) (node (lf 466969) (lf 112155823800336) (lf 466969) (lf 466969)) (node (lf 1794139) (lf 8043744296414825070664) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 101166076067876) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 117658683621422) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 7896125281440327368728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214430691488) (lf 1117015860944175200) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522833) (lf 103365502009386) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 8707746011679214305340) (lf 9597689991)) (node (lf 1876133) (lf 112161125695564) (lf 1876133) (lf 1876133)) (node (lf 59928551661581) (lf 100061195714606) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 120955406614536) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 112161125400643) (lf 8560280150977884684358) (lf 5301985295)) (node (lf 133603213598867) (lf 918817891967762448) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713690646) (lf 918834385179476022) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440295481) (lf 7305649324896429572116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 1134996726496591896) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446281242) (lf 119854284357648) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1810525) (lf 7896134317226884448332) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 108862657576996) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 138551552344110) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 963853890657894424) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7969822200036403380274) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 7231970454783723536440) (lf 90119)) (node (lf 8117414157133615939724) (lf 1135014320695902262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166948361) (lf 1116978477548290076) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 6936777487219280986120) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 3195245) (lf 8560262131081817030716) (lf 110511187370119)) (node (lf 1044936279761125512) (lf 123151745450019) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1504245711217672206) (lf 963880277192015918) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1135037413930598604) (lf 6936777489418304241676) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403094675) (lf 109962102112272) (lf 127557442535506) (lf 10403094675)) (node (lf 1387141674337337364) (lf 109955994992656) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 66526426882121) (lf 8265060181606887161914) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615731) (lf 8560172037099036901396) (lf 8389615731) (lf 8389615731))) (node (node (lf 119309428007063) (lf 981874339434151964) (lf 119309428007063) (lf 119309428007063)) (node (lf 1024061) (lf 927825091356901400) (lf 1024061) (lf 1024061)) (node (lf 68725718491165) (lf 1135019264605814860) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 93469628776486) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7969885253729721565240) (lf 7158066364012550996100)) (node (lf 87971266216078) (lf 107214866874426) (lf 87971266216078) (lf 87971266216078)) (node (lf 1044953874296258696) (lf 8265042150715703230492) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3473785) (lf 115461874925636) (lf 11476787339)) (node (lf 1548453) (lf 1117010368419266646) (lf 1548453) (lf 1548453)) (node (lf 63227757748243) (lf 1135020364117164078) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 7969876222341210996748) (lf 7986896947) (lf 7986896947))) (node (node (lf 5704458261) (lf 136352529055760) (lf 8707854110164899299410) (lf 5704458261)) (node (lf 828762948696850582) (lf 102260219002896) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136903762043081) (lf 918844282663174216) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 127553281785876) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 109955994992675) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 837753099212242968) (lf 581699) (lf 581699)) (node (lf 1135028616763637916) (lf 1117015860944044116) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3211529) (lf 1359910) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 8707836081472738623544) (lf 10000375941)) (node (lf 1335331) (lf 1135017065582231619) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 1116978477548601372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 120955406614536) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758472331) (lf 3473791) (lf 127556503011396) (lf 13758472331)) (node (lf 3959873587) (lf 1135030264486920288) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 123152819290158) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 8117513225325939146764) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 963859940656201752) (lf 3691175955) (lf 3691175955)) (node (lf 12416639129) (lf 1135019264605519888) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388745191374874) (lf 9298122893429356281928) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104127525053) (lf 7969840206738331500580) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 123151745138723) (lf 14698373275) (lf 14698373275)) (node (lf 125907571875973) (lf 9150503878454858579992) (lf 125907571875973) (lf 125907571875973)) (node (lf 876645) (lf 5460866824533992112136) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 107763548586026) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8560181066288524214332) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 1135019267223158860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 100063074762798) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 6051198665889813790732) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 123158389325859) (lf 118760812511306) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 981868287690473488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415303) (lf 9150503894947532996662) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259286072) (lf 91269397528596) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 138546787516432) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 981896874993287244) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 115459727441956) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 900827140072210486) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 1008889886931681304) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 8560136024794692288562) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 103366441533496) (lf 1138821)) (node (lf 270359) (lf 918841538850160698) (lf 270359) (lf 270359)) (node (lf 128106595147973) (lf 8264961085922410414108) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 7305739390291907379208) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004101) (lf 3375473) (lf 7453376426261984362564) (lf 13490004101)) (node (lf 10994736874783047434250) (lf 10939662420) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 1135017065582231598) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 7969822179145682452492) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 113260637044752) (lf 127557845188696) (lf 14161207443)) (node (lf 30239992635415) (lf 117653515911184) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 102262098264122) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332443) (lf 111060607123476) (lf 8255332443) (lf 8255332443))) (node (node (lf 101715094446217) (lf 89620667564060) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091067) (lf 1008889885857529880) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977949) (lf 1117005965339295822) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 7305757421183091310630) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 7969903268128231079992) (lf 2483101701)) (node (lf 270365) (lf 1135014320964337722) (lf 270365) (lf 270365)) (node (lf 99740291179273090748661770) (lf 7600977378459460927516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243913) (lf 8117450172732132589576) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624500363) (lf 3219847) (lf 129755526299716) (lf 13624500363)) (node (lf 1941693) (lf 1008926176385433690) (lf 1941693) (lf 1941693)) (node (lf 133605361377491) (lf 7516880942) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 107761535320076) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 89620398587928) (lf 8707854113463434182744) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 1116994970222805008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622395033) (lf 927851481917931592) (lf 123709622395033) (lf 123709622395033)) (node (lf 68727732019261) (lf 91270471270436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959644179) (lf 112155286855726) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 900803493995544600) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098144) (lf 1008923971792142422) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178765) (lf 129753513033766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 127555697705016) (lf 13221798021)) (node (lf 417827) (lf 112155823800355) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 9298140883638609985564) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 7969939270536971042824) (lf 7315742795) (lf 7315742795))) (node (node (lf 918820095354028164) (lf 89620398759960) (lf 118760544075846) (lf 918820095354028164)) (node (lf 7718002739) (lf 138551552344176) (lf 7718002739) (lf 7718002739)) (node (lf 51132995510293) (lf 138546787516462) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 118756651761676) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 1008895936929988632) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475160) (lf 7516880912) (lf 136351858475160) (lf 136351858475160)) (node (lf 121510733439131) (lf 9298140907827865796680) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 107763145932836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237069837) (lf 10939662382) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412634141899923931268) (lf 9298086838244058185752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 7305541231908302716936) (lf 843843) (lf 843843)) (node (lf 3473693) (lf 127554758180906) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8117477222917199183932) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 981897981551394894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 918836583665713198) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722712141) (lf 7969660049559096819724) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1224996691971784716) (lf 83565232717840) (lf 1654858) (lf 1224996691971784716)) (node (lf 3825623061) (lf 1134990677302771728) (lf 3825623061) (lf 3825623061)) (node (lf 972895731106496662) (lf 8265105215404137693238) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775456473) (lf 7969795161945964691476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48932092846089) (lf 900827138327379996) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126003273486450858) (lf 7379400274593406222360) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605901) (lf 1135019264605585484) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754267586798) (lf 129753378816036) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 88521223348365) (lf 100066497560630) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 1134990677303492632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990851) (lf 7305649318299359805448) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 107764085456946) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 7748515317645549535288) (lf 1138823)) (node (lf 188431) (lf 107214866645050) (lf 188431) (lf 188431)) (node (lf 128107668906181) (lf 837755298235498524) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3482023) (lf 8707755023276515573828) (lf 2885787659)) (node (lf 15771984011) (lf 138551552344148) (lf 15771984011) (lf 15771984011)) (node (lf 113813011087502) (lf 1008918473160097838) (lf 113813011087502) (lf 113813011087502)) (node (lf 131407344877774) (lf 103363488743436) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7748434236364146507923) (lf 117660831105040) (lf 129757136912476) (lf 7748434236364146507923)) (node (lf 11437512781245968695334) (lf 136347495284752) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426865689) (lf 8265123232001670463546) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 129752305074196) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428072601) (lf 1116978477548462108) (lf 119309428072601) (lf 119309428072601)) (node (lf 8657543225) (lf 7379517368183718068248) (lf 8657543225) (lf 8657543225)) (node (lf 139103322218701) (lf 9298276019115222040654) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227907) (lf 7453367402570055188518) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 115461069619256) (lf 4630618117)) (node (lf 6509830169) (lf 981894683016511560) (lf 6509830169) (lf 6509830169)) (node (lf 113813212455051) (lf 8265060165114212745244) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196222757368004680) (lf 108860778528776) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42332338626571) (lf 3441021) (lf 8117540277710028996676) (lf 42332338626571)) (node (lf 15906349197) (lf 1117012567442522202) (lf 15906349197) (lf 15906349197)) (node (lf 1089990970954113218) (lf 1008923970718318638) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1126035163082014898) (lf 7969903243938975268876) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83572884127876) (lf 878304192119652376) (lf 8707908158857985982556) (lf 83572884127876)) (node (lf 8120639543) (lf 963880277192015888) (lf 8120639543) (lf 8120639543)) (node (lf 1008925627905540248) (lf 1008916274136907848) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020102025499227422780) (lf 6936777502612443775012) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361555) (lf 5637521443) (lf 10537361555) (lf 10537361555)) (node (lf 46734412161093) (lf 9150485864056349065240) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 9298276023513268551766) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326221) (lf 7231952432688632627242) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 107764756545596) (lf 2617319431)) (node (lf 1466531) (lf 963882483530252364) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 1116978477548830748) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 8560262102494514708488) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 107214597963811) (lf 1622086) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 83565970915344) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 900819986669961270) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8707908114877520871436) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1116976278524944408) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 1008923970718318608) (lf 67623924949035) (lf 67623924949035)) (node (lf 990912328639266970) (lf 1117002666804641864) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056887) (lf 8707745998485074772004) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 136347495456814) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 83570400591896) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 8559919828922833928200) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 120957688315946) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 120958896275516) (lf 13745036271621)) (node (lf 1908903) (lf 113262784806990) (lf 1908903) (lf 1908903)) (node (lf 1062970472097464516) (lf 981886979388424238) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429734148749317144652) (lf 90169349013516) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 89620666875920) (lf 115462277578826) (lf 1543675923)) (node (lf 4094107685) (lf 85767544340496) (lf 4094107685) (lf 4094107685)) (node (lf 1777753) (lf 1116992771199991862) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 101165002326036) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84628054252196339615170568) (lf 918841536836894748) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 8043483061248158040088) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 9298122895628379537484) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 118758262374436) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719763613) (lf 981891933365026870) (lf 121508719763613) (lf 121508719763613)) (node (lf 1646665) (lf 900805692213280796) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 90169080578056) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 118759201898546) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 120958225186866) (lf 90117)) (node (lf 6936696433977169445004) (lf 1116992774085738550) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964745) (lf 981870486713909276) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 8560054936911655288840) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143286557491204) (lf 3309929) (lf 8117513251714218213436) (lf 9740205143286557491204)) (node (lf 1515657) (lf 117660831105108) (lf 1515657) (lf 1515657)) (node (lf 1062970472097415308) (lf 918844280247222318) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 91268860657676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5570256915) (lf 107214597963792) (lf 127556905664586) (lf 5570256915)) (node (lf 1387141674337452068) (lf 1134992876326060048) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 53332287348809) (lf 9150485882748046737466) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302006923448) (lf 7748515297854340235284) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507029) (lf 85767544659996) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107771) (lf 837753097467314200) (lf 8389107771) (lf 8389107771)) (node (lf 68725718556749) (lf 9150593979034708475980) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 129753378816036) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3178821) (lf 107764488110136) (lf 1597579)) (node (lf 1269911) (lf 1008908582051905594) (lf 1269911) (lf 1269911)) (node (lf 972888033719779464) (lf 7527172387765978988572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 8560136001704948105224) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3408249) (lf 8117477227315245695044) (lf 9597722763)) (node (lf 1941675) (lf 117658683834454) (lf 1941675) (lf 1941675)) (node (lf 50033618231379) (lf 981897974504865838) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723052) (lf 7305793435686459179020) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 46731190542357) (lf 10939662352) (lf 8117540285406610391122) (lf 46731190542357)) (node (lf 135802102669491) (lf 981884780365135888) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 7896125307828606435400) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315707) (lf 118757188632596) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 107214597963822) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175930450837536) (lf 9150404799263056248856) (lf 175930450837536) (lf 175930450837536)) (node (lf 1008927827197264028) (lf 119854284357716) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1507384) (lf 10000343173)) (node (lf 15100813469) (lf 1117002669690388552) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 981870486714220572) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257865) (lf 111059801817096) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 8707854102468317904964) (lf 9887797112474035109892)) (node (lf 1360147563759845390) (lf 1117015863829921888) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 48933972369477) (lf 119854284357678) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 127552744914956) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 918841536568459288) (lf 1677910023) (lf 1677910023)) (node (lf 991289) (lf 963882476215304208) (lf 991289) (lf 991289)) (node (lf 51133398278219) (lf 8265105225299742343240) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067049149) (lf 7969822192339821985828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111123) (lf 117660831105070) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 8043699234030272217112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589652128) (lf 1135030259722092640) (lf 140752589652128) (lf 140752589652128)) (node (lf 3326229) (lf 7305793452179133595690) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 107764756545596) (lf 10134560903)) (node (lf 1368103) (lf 112163273179212) (lf 1368103) (lf 1368103)) (node (lf 59929625468941) (lf 963870381587218478) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 8707908112678497615880) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 13086916643) (lf 120959567364166) (lf 13892706443)) (node (lf 837769598262853778) (lf 927825091356721168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 7896125297933001785398) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 90169885884436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7896026202252887867526) (lf 1135014318682636312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104750433446215706) (lf 1117012562409111568) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555817045) (lf 9150512914241415659596) (lf 53332555817045) (lf 53332555817045)) (node (lf 1720445434587955310) (lf 111061680865316) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 85837127663780156267462668) (lf 837769597188259894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 9150548914451132366872) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 101167015591986) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 103366441533496) (lf 548871)) (node (lf 8117414155484147122316) (lf 900822190994817082) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 1134992876326207516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 97865662087176) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3244397) (lf 118759872987196) (lf 13490004103)) (node (lf 1400875) (lf 123156241842260) (lf 1400875) (lf 1400875)) (node (lf 1504262753983479822) (lf 981894675969933358) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 109964249595920) (lf 129756465823826) (lf 12013707411)) (node (lf 1499191) (lf 112155286683664) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 9298077849736501100602) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615723) (lf 107762072190996) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520954912905) (lf 981891931620196380) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107741) (lf 83568521232408) (lf 8389107741) (lf 8389107741)) (node (lf 105180088500219139439820828) (lf 9298276018015710412876) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249050849) (lf 6936777503711955402790) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8560181064089500958776) (lf 1089541)) (node (lf 1318945) (lf 1116994973108994106) (lf 1318945) (lf 1318945)) (node (lf 1044953874296242312) (lf 900805694897848348) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076870068535266164902) (lf 107761266884616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3506553) (lf 118760409858116) (lf 13624270987)) (node (lf 1351821) (lf 1135024764781297750) (lf 1351821) (lf 1351821)) (node (lf 102157552558725185994768402) (lf 117653516222510) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332403) (lf 8117450174931155845132) (lf 8255332403) (lf 8255332403))) (node (node (lf 5704491029) (lf 138549404860432) (lf 120960372670546) (lf 5704491029)) (node (lf 1107986675685277862) (lf 963872580610506768) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 119311441666201) (lf 9150503904843137646664) (lf 119311441666201) (lf 119311441666201)) (node (lf 9298289549712696230074) (lf 129752305074196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 109955995164718) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 9150422813661565763608) (lf 614467) (lf 614467)) (node (lf 1135030266232406172) (lf 1135030259721961556) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3227913) (lf 115459861659686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 118759604551736) (lf 13221601413)) (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 8634058123378647646346) (lf 1134992876326518812) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016073) (lf 127552476479496) (lf 16712016073) (lf 16712016073))) (node (node (lf 10537246853) (lf 3506559) (lf 129755526299716) (lf 10537246853)) (node (lf 3691405331) (lf 136350381572208) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 1117015860944044078) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 115458116829196) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659603) (lf 963877532842246168) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 117653516222480) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191309338) (lf 8265123239698251857992) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606910172) (lf 8117414159328276348964) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8043618171440365453450) (lf 123156241842222) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311429) (lf 9298077831044803428376) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 6051162634893771505672) (lf 827459) (lf 827459)) (node (lf 3244315) (lf 8560181056392919564330) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 108864268189756) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 1135019269370642508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 1116992771199516718) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 6789068428839538032652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 18143082815497) (lf 123156241842243) (lf 120959835799626) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 1008889885857349648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 1008906378532257846) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543862660726840) (lf 8117333085738890510356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48929945329673) (lf 878301993364799516) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 1135043453861691408) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294605) (lf 1008918473160163404) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 118758262374436) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 918834390481076278) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 9150593950447406153752) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 6789140484234552836104) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8707709977384637136946) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7305793459875714990136) (lf 1204357)) (node (lf 270351) (lf 927843788759089210) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 9297978754052024352796) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3408241) (lf 108864805060676) (lf 13490135177)) (node (lf 10994736881380117200906) (lf 13087146068) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 112155823800366) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 10939432976) (lf 129756868477016) (lf 12013756563)) (node (lf 65424633258023) (lf 119852807602192) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 1116994970223018042) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255332411) (lf 115458653700116) (lf 8255332411) (lf 8255332411))) (node (node (lf 119307280490633) (lf 107212853608476) (lf 119307280490633) (lf 119307280490633)) (node (lf 139100906021021) (lf 83570400280600) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766861) (lf 1135020364117213262) (lf 139103053766861) (lf 139103053766861)) (node (lf 3187075) (lf 103365233573926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 8117477220718175928376) (lf 4630585349)) (node (lf 6509830173) (lf 918844288233209928) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233316286277107722) (lf 918820091528314908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642341) (lf 8560172030501967134728) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 1605700) (lf 7453250302387237781643)) (node (lf 1941645) (lf 119857707090010) (lf 1941645) (lf 1941645)) (node (lf 120410953375891) (lf 136347495596078) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 108861046964236) (lf 16846315731) (lf 16846315731))) (node (node (lf 702645114753925252) (lf 819744752580083736) (lf 120960775323736) (lf 702645114753925252)) (node (lf 1515577) (lf 1135009369000722448) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 9298086864632337252424) (lf 136904298930329) (lf 136904298930329)) (node (lf 68726792364093) (lf 6936741473815424745508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644171) (lf 112163272884270) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 7896107267041817853976) (lf 1663171) (lf 1663171)) (node (lf 12987084341976316444704) (lf 9150593984532266614870) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3195149) (lf 6789203553321033809962) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 129754720993336) (lf 7231862348606289805445)) (node (lf 1351843) (lf 112161125466188) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 1008892085954936860) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 8117513223126915891208) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 107212852977692) (lf 120959567364166) (lf 1171471)) (node (lf 7717937171) (lf 1135043456478969976) (lf 7717937171) (lf 7717937171)) (node (lf 12544200349672429731908) (lf 1135043453861691438) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880279) (lf 8560280119092047478796) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 136347495596048) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1008916275210747976) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548160517701820) (lf 7969876235535350530084) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537050976269) (lf 13087146030) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 963853888913047576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942187) (lf 76974940848136) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 129753781469226) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3539297) (lf 8707773033276978577468) (lf 1122313)) (node (lf 1368229) (lf 1008919577168183374) (lf 1368229) (lf 1368229)) (node (lf 130306960629957) (lf 927843783054671918) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 8117234002149041668108) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784712) (lf 89620398407696) (lf 7969939306820854759498) (lf 1224996691971784712)) (node (lf 4094058533) (lf 85764994203664) (lf 4094058533) (lf 4094058533)) (node (lf 1108004270019068054) (lf 9150548930943806783542) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775325369) (lf 97866467393556) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84626873552489231146975240) (lf 918820090991108124) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126003273486450842) (lf 7526974227183351070744) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51133398229021) (lf 8043744298613848326220) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 1343524) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 107214598209590) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 9298275989428408090648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 90169080578056) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 108863597101106) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 7969876246530466807864) (lf 1204359)) (node (lf 1288047087359016974) (lf 963872585778118714) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 119310502109321) (lf 8264979100320919928860) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 7231970428395444469768) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3506545) (lf 108864805060676) (lf 5033271307)) (node (lf 1053944578863022218) (lf 981902377450422358) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855776895118) (lf 112157702848558) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129856946281) (lf 7969840193544191967244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 119857706909712) (lf 1802332) (lf 1220629)) (node (lf 11437512781245968695318) (lf 138546786975760) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526963769417) (lf 9298167921729048674362) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599019) (lf 1212436) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007049) (lf 1116999920441557020) (lf 119309428007049) (lf 119309428007049)) (node (lf 175925887434784) (lf 7527091320773662916632) (lf 175925887434784) (lf 175925887434784)) (node (lf 123709890863261) (lf 1008923970718318676) (lf 123709890863261) (lf 123709890863261)) (node (lf 3293443) (lf 107763280150566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 118759604551736) (lf 2483200005)) (node (lf 270353) (lf 1008916280780783688) (lf 270353) (lf 270353)) (node (lf 129207314784459) (lf 918820093407363100) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860044872) (lf 7969885227341442498568) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 15944059559941) (lf 3473789) (lf 8560262135479863541828) (lf 15944059559941)) (node (lf 1062952877562298508) (lf 1135026963804553306) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 981902380672499858) (lf 117655261069358) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 8117477196528920117260) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 900827138058944536) (lf 127558113624156) (lf 85771907383428)) (node (lf 3825655833) (lf 109958679560208) (lf 3825655833) (lf 3825655833)) (node (lf 1117015867454570648) (lf 109958679658568) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 114852675792889672121417788) (lf 97867541135396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 10939433006) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943860034904130) (lf 9298059816646293913624) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709890961569) (lf 9150593986731289870426) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375377) (lf 101166478721066) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 7969876248729490063420) (lf 4764803079)) (node (lf 1351717) (lf 981896882039767116) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1134992876326748188) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 118756383326216) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 100066497421366) (lf 7969939304621831503942) (lf 5301739535)) (node (lf 102816619585683) (lf 819738698689216528) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 900819988549009462) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 127552744914956) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1116982327987077144) (lf 14429642899) (lf 14429642899)) (node (lf 67623924883483) (lf 1117010363385823248) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126020867820241050) (lf 1135017065582559304) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056879) (lf 107763145932836) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 136352529055790) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 1116976278525345816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 127554758180906) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 127555966140476) (lf 40133315338245)) (node (lf 15637733513) (lf 1117005970372755534) (lf 15637733513) (lf 15637733513)) (node (lf 990904631520952460) (lf 1008908577555300398) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788191944845590604) (lf 8117306059743079727116) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 107212852920336) (lf 8117540281008563880010) (lf 3422724115)) (node (lf 4094107669) (lf 981870486713761808) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348821) (lf 9298276005921082507318) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315186392) (lf 103364025614356) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 84628054252200188107210760) (lf 927831143905607708) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499771) (lf 8264843990133075312664) (lf 499771) (lf 499771)) (node (lf 53332555767837) (lf 8265123241897275113548) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056893) (lf 8707854084876131860516) (lf 1056893) (lf 1056893))) (node (node (lf 103914386137229) (lf 1008906383028650038) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 918820090991198236) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 6936741458422261956616) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 127555295051826) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 127555295051826) (lf 286725)) (node (lf 8117288054694580748428) (lf 1116999922186387510) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 1008892084880785436) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 93467615510536) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277828) (lf 3342697) (lf 115461338054716) (lf 9740205143287027277828)) (node (lf 1908921) (lf 119857706909780) (lf 1908921) (lf 1908921)) (node (lf 1695823) (lf 927851479636181038) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 91268860657676) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570453523) (lf 102265520603152) (lf 118761349382226) (lf 5570453523)) (node (lf 1387141674337452052) (lf 100059182383120) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 66526963769431) (lf 9298059835337991585850) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058409375531192) (lf 7969876226739257507860) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 101715094462601) (lf 107212853379100) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570860061) (lf 900803493190025240) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 9298167931624653324364) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056881) (lf 6936741474914936373286) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1335443) (lf 3195205) (lf 108863999754296) (lf 1335443)) (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 1044945627757707400) (lf 900805693018800156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 103363220307976) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3424633) (lf 8560199085085080240196) (lf 10403029131)) (node (lf 11476967565) (lf 117660831318102) (lf 11476967565) (lf 11476967565)) (node (lf 47834460741651) (lf 1008919572671741998) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200723048) (lf 7453367388276404027404) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1677893637) (lf 13087146000) (lf 8560262143176444936274) (lf 1677893637)) (node (lf 135802102669479) (lf 1008906378532012048) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 8043699260418551283784) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 8707854076080038838292) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822190145161576584) (lf 102265520603182) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 9297978751853001097240) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520860) (lf 1135026961187029076) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3383707) (lf 111061815083046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 115461069619256) (lf 11074084997)) (node (lf 15100813465) (lf 1117002671837872200) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478226456770) (lf 1008892084881096732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835899593) (lf 115457848393736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537246859) (lf 3408255) (lf 120959433146436) (lf 10537246859)) (node (lf 11142328842320922066958) (lf 1117015865977405536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933972369429) (lf 1117012562409111598) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896983) (lf 129751768203276) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 927848735823216664) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 981896874993221648) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694811) (lf 963880278936961096) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224653533) (lf 101166076067876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 119857706909742) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 8265060162915189489688) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589619360) (lf 9298276029010826690656) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375385) (lf 107763548586026) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 108864268189756) (lf 13355786375)) (node (lf 30239724199943) (lf 1117004868713644108) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124504285601153092) (lf 981884780365135918) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846250187) (lf 127552476479496) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 117660831105059) (lf 8707908146763358076998) (lf 13892706439)) (node (lf 1089973376620322978) (lf 83568521052176) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415315) (lf 8265060179407863906358) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259417176) (lf 7969732111551181389844) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1253401) (lf 89620667023388) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 1117015860944044048) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817037) (lf 9298086866831360507980) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 8117477209723059650596) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 878304194132918326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 9298122867041077215256) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 7748299118475156291592) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 103366038880306) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7969840217733447778360) (lf 77978150488493595035746308)) (node (lf 8117414157133615890572) (lf 900827140340645946) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745161) (lf 7379517370382741323804) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062977070777794724) (lf 97865662087176) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10268778629) (lf 3309933) (lf 120958896275516) (lf 10268778629)) (node (lf 32438747488267) (lf 123151745450051) (lf 32438747488267) (lf 32438747488267)) (node (lf 1504262753983447054) (lf 1008916274136809518) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7584211047) (lf 7231952416195958210572) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 112161125400592) (lf 1720402) (lf 14161191059)) (node (lf 31339772796967) (lf 113254932529168) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 9298086856935755857978) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 108861583835156) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349909) (lf 1008895937198424092) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389107741) (lf 963853888912736280) (lf 8389107741) (lf 8389107741)) (node (lf 123709890977997) (lf 1008919572671791182) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249018081) (lf 97867675353126) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3162439) (lf 108863999754296) (lf 872488965)) (node (lf 2214830105) (lf 1116999922454822970) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 9150485866255372320796) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 7748515291257270468616) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3539321) (lf 120959433146436) (lf 11476885643)) (node (lf 1941669) (lf 1135024766928781398) (lf 1941669) (lf 1941669)) (node (lf 102158438002440724053245970) (lf 119852807913518) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 8560172032700990390284) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 138551552344080) (lf 127557442535506) (lf 83418980732527781374738436)) (node (lf 1107986675685277846) (lf 981886979388424208) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136903762043033) (lf 9298077857433082495048) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 6936723459416915230756) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 109964249595950) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 9297996766251510611992) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 136347495825492) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 118758396592166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8707854095871248138296) (lf 11074183301)) (node (lf 319523) (lf 927853684363739212) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 8265105201110486532124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425608) (lf 129751499767816) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 3539327) (lf 8707773038774536716358) (lf 112710479093893)) (node (lf 7717969971) (lf 136352529055856) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076869) (lf 1135030259721961518) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 8117540246923703418892) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659591) (lf 981874339165716504) (lf 5838659591) (lf 5838659591)) (node (lf 136901614297241) (lf 119852807913488) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 981894677446475848) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910140) (lf 103365099356196) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1286173) (lf 123151745310766) (lf 1286173) (lf 1286173)) (node (lf 1026932878649893058) (lf 8265069170114444247064) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876647) (lf 6789032397843495747592) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 108863060230186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 111063291478076) (lf 13355901063)) (node (lf 12282290311) (lf 113262784577614) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 1135007169977434158) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613))) (node (node (lf 10035172900632860393480) (lf 10939662403) (lf 127556905664586) (lf 10035172900632860393480)) (node (lf 4094107699) (lf 83570400100368) (lf 4094107699) (lf 4094107699)) (node (lf 135804116066455) (lf 100063075008566) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445145505848) (lf 6936777493816350752788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846101) (lf 837759151358033948) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 702645107840745496) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 112157702914124) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 120957285662756) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 918841538581725238) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486173319) (lf 9298167903037351002136) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 6936714436824497684488) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 103366038880306) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7453367412465659838520) (lf 1335429)) (node (lf 221207) (lf 927848738104918074) (lf 221207) (lf 221207)) (node (lf 128107668906183) (lf 7379535384781250838556) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 7748461248061741924360) (lf 7986798631) (lf 7986798631))) (node (node (lf 900803497552822404) (lf 3441009) (lf 7969885260326791331908) (lf 900803497552822404)) (node (lf 12550758539) (lf 136350381572180) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 963882476215304238) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 7231970430594467725324) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 13086916624) (lf 1769560) (lf 14161240211)) (node (lf 65424633159703) (lf 123151745138704) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 1135009369000935482) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255266875) (lf 120956211920916) (lf 8255266875) (lf 8255266875))) (node (node (lf 119309428007061) (lf 1116978477548199964) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091037) (lf 1116976278525034520) (lf 16980091037) (lf 16980091037)) (node (lf 121510733389981) (lf 9150566958536455831630) (lf 121510733389981) (lf 121510733389981)) (node (lf 3195139) (lf 8707709970787567370278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 8707773031077955321912) (lf 1409392645)) (node (lf 2214797329) (lf 109964249694280) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 7896125283639350624284) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 8707745983091911983112) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3391869) (lf 8117513256112264724548) (lf 1155085)) (node (lf 12684927117) (lf 119859854573658) (lf 12684927117) (lf 12684927117)) (node (lf 133605092909203) (lf 138546787287086) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 8560181039900245147660) (lf 16846315699) (lf 16846315699))) (node (node (lf 702645114753925252) (lf 878301993096364056) (lf 127557845188696) (lf 702645114753925252)) (node (lf 466999) (lf 918844280247222288) (lf 466999) (lf 466999)) (node (lf 136903761928345) (lf 963880277192114248) (lf 136903761928345) (lf 136903761928345)) (node (lf 14020102025499227553884) (lf 93469494558756) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 113260637044782) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 8265042148516679974936) (lf 1728707) (lf 1728707)) (node (lf 1585337444088905760) (lf 9298167937122211463254) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3244301) (lf 6936777505910978658346) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7305793462074738245692) (lf 1105927)) (node (lf 1368227) (lf 112155823800387) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 9150593952646429409308) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255266891) (lf 8560235080896750436360) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973579) (lf 89620667195420) (lf 127556637229126) (lf 1140973579)) (node (lf 32439284424723) (lf 1135043458626453624) (lf 32439284424723) (lf 32439284424723)) (node (lf 12544200349672429731860) (lf 8264979114614571089974) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577880247) (lf 8707854071681992327180) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 89620399128600) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 138546787287056) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 9150593976835685220424) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060608667254972) (lf 8117450188125295378468) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51129237020685) (lf 136347495284771) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026932878448541828) (lf 981868287690965016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942115) (lf 7969624018563054534664) (lf 942115) (lf 942115)) (node (lf 3522845) (lf 1392682) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 111063291478076) (lf 13745036271623)) (node (lf 1515687) (lf 1008919579315667022) (lf 1515687) (lf 1515687)) (node (lf 121509793800333) (lf 102260219002926) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722662989) (lf 81373255860236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1224996691971768328) (lf 83567380201488) (lf 8117513259410799607882) (lf 1224996691971768328)) (node (lf 4094058517) (lf 837755296490422288) (lf 4094058517) (lf 4094058517)) (node (lf 1108004270018969750) (lf 1008906379606097974) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956185305) (lf 101165002326036) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054144109948558278664) (lf 918823944650850332) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1126003273486385306) (lf 702645110390882328) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718605853) (lf 8265105227498765598796) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 115459727441956) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 963870386754863158) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 819740897712652316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 7969732104954111623176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 8117477217419641045042) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 8117450199120411656248) (lf 1597575)) (node (lf 1319067) (lf 963877535123947578) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 837755300114546716) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 7305757404690416893960) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885902347) (lf 3539313) (lf 111063828348996) (lf 2885902347)) (node (lf 1400997) (lf 981902379597906006) (lf 1400997) (lf 1400997)) (node (lf 130855776862350) (lf 1117004865827602478) (lf 130855776862350) (lf 130855776862350)) (node (lf 70926084186217) (lf 8117414146134136815628) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46730922074131) (lf 119859854393360) (lf 129757942218856) (lf 46730922074131)) (node (lf 11437512781245968597014) (lf 900819985864507408) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332287234073) (lf 1135009369001164858) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599003) (lf 8117513229723985657876) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 1134996726765027356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175930450870328) (lf 819738700702728216) (lf 175930450870328) (lf 175930450870328)) (node (lf 139103322218653) (lf 117655261069396) (lf 139103322218653) (lf 139103322218653)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 120958627840056) (lf 4630683653)) (node (lf 6509830161) (lf 109962102440008) (lf 6509830161) (lf 6509830161)) (node (lf 120410282221707) (lf 9150503880653881835548) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282196226605860028488) (lf 8560181037701221892104) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42332338626565) (lf 3506557) (lf 8707836088069808390212) (lf 42332338626565)) (node (lf 25841409253391) (lf 1135026965952036954) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1117010363385823278) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 8707773006888699510796) (lf 8121147507) (lf 8121147507))) (node (node (lf 85772108734596) (lf 918817891967852568) (lf 129757136912476) (lf 85772108734596)) (node (lf 8120639543) (lf 1117002666804314128) (lf 8120639543) (lf 8120639543)) (node (lf 1117012018962432152) (lf 1117002666804412488) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050138345532) (lf 7969795170742057713700) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550643867) (lf 5637693486) (lf 12550643867) (lf 12550643867)) (node (lf 97926090784102505085681668) (lf 7600977376260437671960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652184) (lf 9298167939321234718810) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457297) (lf 101166478721066) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 8117450201319434911804) (lf 2617434119)) (node (lf 1315106069256880132) (lf 1008918477656555596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625468997) (lf 9298275991627431346204) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846266603) (lf 8560280116893024223240) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154239499) (lf 109964249595939) (lf 8560235114981610897478) (lf 3154239499)) (node (lf 133603213631667) (lf 837753097467133968) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104419557713788998) (lf 9150485880549023481910) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1116976278525206552) (lf 12282159239) (lf 12282159239)) (node (lf 11584825526706189451290) (lf 1135024762163740688) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1126020867820175514) (lf 9298276015816687157320) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007735) (lf 108862657576996) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 138546786975779) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 1134990677303263256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 6936804531906789441586) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 129754989428796) (lf 40133852274697)) (node (lf 1515685) (lf 1135020366734786638) (lf 1515685) (lf 1515685)) (node (lf 1062962225558880396) (lf 102262098051118) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127639757) (lf 8707601870102859120652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570207763) (lf 10939121680) (lf 8707836091368343273546) (lf 5570207763)) (node (lf 3825508373) (lf 1008892084880637968) (lf 3825508373) (lf 3825508373)) (node (lf 48934106603593) (lf 7527172404258653405242) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315186360) (lf 7969840197942238478356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84628054252200188107194376) (lf 927848736091652124) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 702645112269930520) (lf 4094124061) (lf 4094124061)) (node (lf 68725987057741) (lf 9150566957436944203852) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 120957285662756) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 1008913531129298998) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 927827290380156956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 7231889363602151653384) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 1458226) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 129754318340146) (lf 548869)) (node (lf 8117414157133615939732) (lf 1135007172595253302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 85769423536156) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 6789203534629336137736) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 3178861) (lf 8117540273311982485564) (lf 10268778631)) (node (lf 1908873) (lf 119859854393428) (lf 1908873) (lf 1908873)) (node (lf 61028197556295) (lf 109956800512046) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484301) (lf 93467883945996) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 107214866432016) (lf 120960372670546) (lf 10134659219)) (node (lf 1387139474911428628) (lf 102258474074128) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 53332287348761) (lf 918836584202731578) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 8117450179329202356244) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 963877533110681628) (lf 119307280507017) (lf 119307280507017)) (node (lf 499741) (lf 918817891967942680) (lf 499741) (lf 499741)) (node (lf 68725718556701) (lf 1117004865827897420) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056865) (lf 93469628776486) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7748524324844804292664) (lf 1597587)) (node (lf 1237135) (lf 102265521045562) (lf 1237135) (lf 1237135)) (node (lf 8560262138234951729288) (lf 8043681221830785957916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3449251) (lf 8707773037675025088580) (lf 13624254603)) (node (lf 15906201741) (lf 1117010366271782998) (lf 15906201741) (lf 15906201741)) (node (lf 63228026200147) (lf 1117005965339246638) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200706664) (lf 107761535320076) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 46730922074117) (lf 136350381572112) (lf 118761349382226) (lf 46730922074117)) (node (lf 135801968418983) (lf 1116992771199516688) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 8265060189303468556360) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846250171) (lf 120956211920916) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161560200) (lf 107214866432046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 565315) (lf 7527109335172172431384) (lf 565315) (lf 565315)) (node (lf 9298167940976811278492) (lf 123152819290196) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3178761) (lf 129753513033766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 8560262128882793775160) (lf 13221568645)) (node (lf 123156108116120) (lf 1135017065582231587) (lf 123156108116120) (lf 123156108116120)) (node (lf 8043708269824413548682) (lf 85769423847452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016101) (lf 118756383326216) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479093899) (lf 3441023) (lf 8707908145663846449220) (lf 112710479093899)) (node (lf 1466419) (lf 1135030262339436640) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1135026961187029038) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896951) (lf 1146892) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838675991) (lf 107212584943640) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1008918473160097808) (lf 8120639513) (lf 8120639513)) (node (lf 12765561280206010400794) (lf 9150548940839411433544) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141304224522429) (lf 103365099356196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 119859854393390) (lf 14698111115) (lf 14698111115)) (node (lf 112713432342661) (lf 918817894384107544) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1135043453861691504) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 8560172049193664806954) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 7969885255928744820796) (lf 11208351879)) (node (lf 56628540203047) (lf 1117004870861127756) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285601103884) (lf 1008906378532012078) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250155) (lf 129751499767816) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 119859854393379) (lf 115462277578826) (lf 113259295359110)) (node (lf 1089971177395601554) (lf 963853888912556048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748119) (lf 918834387058524214) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 90169885884436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 107212853067804) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 1135030259721961488) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 963882476215369804) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 111061680865316) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 900819991971561526) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 8265123213309972791320) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 8117233999950018412552) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 7969840214434912895026) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 8707709980683172020280) (lf 1106053)) (node (lf 270363) (lf 918836589504331834) (lf 270363) (lf 270363)) (node (lf 119310502125765) (lf 7527091322972686172188) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 7231952413996934955016) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370117) (lf 3342701) (lf 127555966140476) (lf 110511187370117)) (node (lf 58827831894059) (lf 123158389325908) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 109958679560238) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 101164465455116) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 112163272884240) (lf 120960775323736) (lf 12013723795)) (node (lf 31339772698647) (lf 5637521424) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 1008908577555513402) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307817394325) (lf 1008913529384468508) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685107357) (lf 981868287690653720) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218715) (lf 113257214541902) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304157634784) (lf 101166210285606) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 111063023042616) (lf 1409359877)) (node (lf 2214830097) (lf 1135009371618508858) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 9298059818845317169180) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 7969876220142187741192) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3187075) (lf 127556503011396) (lf 13624369291)) (node (lf 1548429) (lf 1008926174237950042) (lf 1548429) (lf 1548429)) (node (lf 102158438020455122562727954) (lf 123151745450030) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 8707745985290935238668) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 129756465823826) (lf 86321931657363)) (node (lf 1107986675685179542) (lf 1008908577555300368) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136904298930377) (lf 927851480038883400) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727732019293) (lf 91270471270436) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107144219) (lf 112161125400622) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 7527172385566955733016) (lf 1614019) (lf 1614019)) (node (lf 1585337444088905816) (lf 138546787516500) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3326217) (lf 127554489745446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 120958627840056) (lf 13221666949)) (node (lf 352291) (lf 927853686511222860) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 8265123215508996046876) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 1114120) (lf 8255283307) (lf 8255283307))) (node (node (lf 13758603405) (lf 10939293712) (lf 115462009143366) (lf 13758603405)) (node (lf 3959840787) (lf 138549404860528) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 136347495825454) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 8707836057283482812428) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 981891931351760920) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 123151745450000) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9150566955237920948296) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 7305793448880598712356) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 15944730714125) (lf 123158389325870) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 9150512885654113337368) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942183) (lf 7231754255613330292744) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 111062083518506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 7969903270327254335548) (lf 13356032135)) (node (lf 15503646887) (lf 963883583041880142) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629963) (lf 900822184887795758) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930667) (lf 81373255860236) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224988445433233416) (lf 136350381572163) (lf 129755928952906) (lf 1224988445433233416)) (node (lf 3825623077) (lf 1116976278524854288) (lf 3825623077) (lf 3825623077)) (node (lf 1108004270019068102) (lf 1116992771199762486) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872528070709319761976) (lf 97866467393556) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 48930482233353) (lf 878304192388087836) (lf 48930482233353) (lf 48930482233353)) (node (lf 846779546229620890) (lf 6715317487938654404632) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 51133398294557) (lf 1117004865827668044) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 127554355527716) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 927848737836482614) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489772093634) (lf 1116976278525575192) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925283) (lf 7231862342004387381256) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 107764085456946) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 107764488110136) (lf 1597573)) (node (lf 221199) (lf 102265520816186) (lf 221199) (lf 221199)) (node (lf 119310502125705) (lf 7527109337371195686940) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663))) (node (node (lf 1812045835) (lf 3457393) (lf 8560181070686570725444) (lf 1812045835)) (node (lf 15772115115) (lf 136352529055828) (lf 15772115115) (lf 15772115115)) (node (lf 130855776895174) (lf 981896874993221678) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040911055) (lf 7453331359479384997900) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 117658683621392) (lf 127558113624156) (lf 14161436819)) (node (lf 11437233557518980268054) (lf 7516569616) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48933972287513) (lf 9298122885732774887482) (lf 48933972287513) (lf 48933972287513)) (node (lf 8255135803) (lf 127553281785876) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307817394313) (lf 1116982328255512604) (lf 119307817394313) (lf 119307817394313)) (node (lf 138551150198940) (lf 1134990677302951960) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053766813) (lf 9150593980134220103758) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 103365233573926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 111063023042616) (lf 2483134469)) (node (lf 270361) (lf 963880284506996808) (lf 270361) (lf 270361)) (node (lf 129206509478091) (lf 8043699236229295472668) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282160193960349040712) (lf 107761266884616) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944059559947) (lf 3416479) (lf 115461874925636) (lf 15944059559947)) (node (lf 15906152589) (lf 1117012565295038554) (lf 15906152589) (lf 15906152589)) (node (lf 133605361344659) (lf 981902372551442478) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 111060070252556) (lf 16309182643) (lf 16309182643))) (node (node (lf 85772108734610) (lf 837759151089598488) (lf 129756868477016) (lf 85772108734610)) (node (lf 3825655833) (lf 109956800512016) (lf 3825655833) (lf 3825655833)) (node (lf 1117015867454570696) (lf 981894675970031688) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020102025499227553852) (lf 93469494558756) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85232590957988797898440714) (lf 113262784528430) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 900803495874592792) (lf 1613893) (lf 1613893)) (node (lf 1585337444088872992) (lf 1117010363386036310) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3293453) (lf 6936804527508742930474) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 7453367414664683094076) (lf 1543577607)) (node (lf 1400995) (lf 112163272949836) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 9298167905236374257692) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266859) (lf 115457848393736) (lf 8255266859) (lf 8255266859))) (node (node (lf 1140973575) (lf 13086605347) (lf 129755660517446) (lf 1140973575)) (node (lf 63225878437907) (lf 702645106632753168) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544200349672429617172) (lf 9297996782744185028662) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577781975) (lf 120955675049996) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 107212585173016) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 981902372551442448) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241098) (lf 9298167929425630068808) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056891) (lf 8560172045895129923620) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 136350381572142) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1008889885857841176) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 8117197971152999383048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 118758665027626) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 118759872987196) (lf 40133315338247)) (node (lf 1368201) (lf 113260637323342) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 963872580610506798) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 7231862344203410636812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 107212584452112) (lf 8707809069770579001418) (lf 1204243)) (node (lf 3422855189) (lf 918820090991050768) (lf 3422855189) (lf 3422855189)) (node (lf 1108003719927611542) (lf 9150593966940080570422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956054201) (lf 7969822183543728963604) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107210772) (lf 918820090991370268) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126002723126591642) (lf 7895909108658213191704) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555767885) (lf 9150548943038434689100) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 8117540260117842952228) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 981884785264377910) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 837755296490569756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 111062620389426) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 8560172056890246201400) (lf 1204363)) (node (lf 1319063) (lf 981886984287633466) (lf 1319063) (lf 1319063)) (node (lf 128107668906121) (lf 9150422815860589019164) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 103363220307976) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033385995) (lf 3252619) (lf 7748542345840383574084) (lf 5033385995)) (node (lf 1548459) (lf 1008923975214694486) (lf 1548459) (lf 1548459)) (node (lf 1071970524325265550) (lf 1135019264605519918) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577380161132323242088) (lf 8707709956493916209164) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946329107) (lf 123156241842192) (lf 1900648) (lf 1946329107)) (node (lf 101717107957927) (lf 100061195714576) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 9298276008120105762874) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 115458653700116) (lf 16980598971) (lf 16980598971))) (node (node (lf 7969714099905612644488) (lf 1135014318951071772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441222253529727008) (lf 8264961083723387158552) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 139103053652125) (lf 1117010363385823316) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326211) (lf 108862791794726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 127555697705016) (lf 4630814725)) (node (lf 794657) (lf 109958679560259) (lf 794657) (lf 794657)) (node (lf 129207314800843) (lf 9298077833243826683932) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 8707754990291166740488) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 3539325) (lf 118760409858116) (lf 42333143965709)) (node (lf 61026049810471) (lf 123156241973344) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 1135024762163740718) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 118756651761676) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 918823944382414872) (lf 129757942218856) (lf 1237015)) (node (lf 66524279136281) (lf 1135017065582231568) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454455960) (lf 1135017065582329928) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14020102025498287898684) (lf 97867541135396) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14698127515) (lf 13086916654) (lf 14698127515) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 918817892505059352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844512) (lf 1117012562409291866) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490065) (lf 8560136020396645777450) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 8560172059089269456956) (lf 4765048839)) (node (lf 1351813) (lf 1008918479804039244) (lf 1351813) (lf 1351813)) (node (lf 51132458639373) (lf 918834384642424878) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 8707854069482969071624) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239495) (lf 112163272884259) (lf 8560262136579375169606) (lf 3154239495)) (node (lf 133602945163411) (lf 900803493189845008) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104419557713788950) (lf 9298059833138968330294) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440295513) (lf 7231862348601457147924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429642887) (lf 1116999920173121560) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446281258) (lf 1008926169741606928) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1126020317460381850) (lf 927853679062138956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007727) (lf 8560181053094384680996) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 138549404860462) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 8265105198911463276568) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 6051198663690790535176) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 101167015591986) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 1540156) (lf 9739988966106397196292)) (node (lf 1351817) (lf 1135020368882270286) (lf 1351817) (lf 1351817)) (node (lf 1062970472097464460) (lf 1116994970222805038) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484331) (lf 90169349013516) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422740499) (lf 13086605328) (lf 118760812511306) (lf 3422740499)) (node (lf 4093943829) (lf 85769423388688) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882133) (lf 900822185693216826) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 103364025614356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84122774184073) (lf 85767544397852) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107771) (lf 9150287705672744402968) (lf 8389107771) (lf 8389107771)) (node (lf 53332555702301) (lf 9298140910026889052236) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 8707908128071660404772) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 100066497790006) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 85767544487964) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 7305676339897124077576) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 115460666966066) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p38660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3141014fab8dae0f9427a4ee99dd23eac2658f9ca4873bfc920d0850996418a25ec117097948fe2bd85851b0548f63c385b323860e8291dc1af0946151a91cc531246f091491ac78b0b8148ce10e822303390f5623483d4a46301441ea522f821a12fa311c6270c461dc2916c241033948ae624837d1a2548a61da810d0979489e38f8372a44b0ed425e52238c22016c31c80832443220c3d6c8650f5946ee35287fba3761fea90fc0d905851aa630a86a90626175c135800510f9487638f8374a1bf06f410450bb8eea1ce284ac5fb0c710ef61d383bc9dab093c04c82929d773aec85d840521293aee20583ff21bd3abe2908d429d571434283850b1aa939ae755817102d639aa755ce9102d239c2752cea51d5e3aac2298ed49d5f3a9475d84511d5d3af620585fb07813aee22b8ea59d7a3aec22e8ea4a4371fcc3d85219809a04ca90bc76b0eca1c0a90ac7770e71484e0ab84f2a32f0eac32c9197241d430e22c84552185483601c920ca4230874111819ea41f093c0508292a41b17fc1e1482990ca20a2905c21d044606923e1c82b10261f0a6edc45d08be376a43cc5e30bca1caa3fbc12b03bd1fb628885b28f7b08f43c1869101b20d4c433886d118622643eb87fb11821ef444b9209058603c407986a30d4a0a2c3098059013200b432985f905261fe43fb8865113e1e6c43c87ed001a175c13581490d8e086c3b181a90e0e0dd2904c69101b20b02903c7770e1a19dc2b8873b0d46481645a88b71125480e3bd839ea4031e0c2da4755819e03143aa8067005147fe3f987dea3fb477c3c48770a3f7028414851f99eb6180486541a7a24217fc85941a38346087c0d351f78e0a20928fac4fb0a0e2efa8f9c033077d0b7e014917505be0cb28f8d0ab08c23afa8f7c1bf0376111a8f6c81523d7230c3fd51e990d21f3e45b87cea3cf055c0d251e58f061a3c24691e38d4a47868dd883ea3bf1c6c38c85f4a3bb198434c51db9d8a42c48ea909c9d8b476c22a84531d89476e87784611d6d47667158e4d08a6390a8ebc21701e1475622d84531d4d474e053844aa3a3165c8e7c3950ea547367158e4d08c2374a8e5d1cb2162117c76251cb88ba118c75351c99d82446423090aca38f08fc8e091c58b6a470e40e886f90e221ba8e0c23f074546fe38b81b506c1083635b811705cd082e105821d041946862eb91a10cf546d630b805f07b946c612e88b181021ea63f0870591621ea2380c7050ece1c028d7c88b0fc546ae02481fd01a146962eb91a1910e22bc43a519f8ca219e28cdc6530cf1463612081a0904f0efc33d88271117227c445479d90521e748c5c7e504b9460636d8161065920d641a88af0fbd451e0c5817f04513cd635a872905d120e636d816109e520ce376882d8f9221c4455413d8e3a156a09bc13d002604da3fac6f10dea1dc23f8c3b30cd202c422447e9875e10641e947a18e4e0dc2003c109020e08a2000c001000e1e8401882ab235e0ebc01583d5006218247b847a18fe2001a3cbc63923621fa2003d18b005a0ab4762400181b201ec06d80d3006200bc3cb82ab1dc60aac000919b0062001c00187a1089e11b47b18651086220e43ce87f923563cd23d0c3af00561e8479a8755235620b479747a18056034400f9142879f0ebc1e740018fe20aac000475583ce07c40628229020e1e82000c0311ede468430383af005600048c647538ea61d943aa47f18556466a3d0c25501a200a40f381f1228d00163d087f08003001c00280010c2e09a41ed87ef0fd721944194797a31603648c0802d234a00b48da87eb0f2e1fd48d5919ea30300b48c051bd8ec61a9446091bb918622428dcc8af106946de1d783d4905b46148da47938f2620b28dac0050002184c13451b3905a46c6457887e907b226441e51af88ee3dc23f9c8af0fe546b600f813aa333194c8cc51ab800a000c3298290a353055c11451a78c220f6a8d2c2731d05468e23983d491031e5c44051a184f23cba417c797105d3cd61508f34a33f0a74743519d875e0f4a400c7eb116220028cdc03300623d428ccc8870cf5465e2189195a30e1fe28c9c835115e221a8c8c7770d49463e45887eaa31b3d7420883d2a31700c40168e78a313042c09d51878f3a20e28c2c7eb11621fd28c1c8af0fd146061408ec2a2ff227c3fb517d821a04ea8bdc0f522f321b48bbc8990f79057e0ad815f005145d60ae8159005145ce0a98151005145c638e916f837e156a3d2c0d901e51e8e348878301b208f42da886710da1e943d1885b0f7a225c2a580f108b61a8a8b6c0a9053545ae08582e697470d0c19a8341174545a6289851109f62f8a8b3c21f044608228b2cbc91b06141c6bb5163848205540d25161837606fc225505788c2415a8afd07f20860bb47fe515d84420894104515b898e411271dc3fd0816101c71d425d849609728acc2550bca0b74138514ba29645568aa8f4d05de3fb28abc765052a0dd28a6d14d22ab0bb417c8f3ea2a7296c8a8c4a314b1453e1da83b3075e418c83a9085211a11442a18a5aa29b3d141798fe2a2973f7c7a082f320154526033914780d608a28a2c7650392156a8a1c04902753c7626184cd1e3939a66e59143005a00c473451439b96377c01b8dc89b9700bc01a803b1b9544c68a18ecf08be44c28a1c46108ba3b328a0c23f073d) (ReplayFast.packedGroup 6 0x4d8606d80f0a6bf21942a5535d8cee4caa9adc07308494d6616d8028a6af06e40dd8028a6ab05140bd484190ba21029a9c8910d454d460de921ca69f16dc9a6d28102f94d2e1eb848c8f4706d438b87a2a6931d9c3b58750a68f0a6c15d53458da61dc29a1c42f26831a4c245533f8e460dcc99ec6b10ee14cee34982c0a67318e499bc8810fc14cd640e886f0b6d461e8c387d8a66700e406153318cce0a6a997c72706e94cb638e858f0ea14cae06c869121854b5e1c592d6a6530364078532787164be2992c20d06e54c8e1dc909ca6431dec1d0873b263f227c40b531d826204bc014531b8a4e479a96ac78b25a94c6603e80f28f67030c31c88810f654c5e0df92c6a62b08fc9595313847e0de4959529fa53e1a8a988c23d00fa1474987c5b7250205ea986c42d09154c2e02583cea613085c9735307a2f216da982c22703394c0e38b842f0a954c0612285c0a5ff0e7c3e4817aa5fb45d419752fb81c2123297cc2310b024aca97bc7290abd4bd60918176a5e706ac0ef52f18d92053c27052ef885a4ac634792b0a5db036c24684050d494bae06c92e6a5d3012406852e787424ae407852e58d224af4971d2a30d451f3642d87cc8fab1f5445f52e1836a152a96fc221044e067a96ec155065d475e8eb81e0a5b718241e652d9828e05ea96bc77b07414b56121859d0b854b4e121859b0b854b460df855ca59f1a3c24552cd8c520fd2965c1af0aea1c342a552c9902622f2963c4350ab94b168d7867aa58710e405952c1886a4afe0e487290ab91a9e09181de8d431a9c3ad86a0a57b08c495dc78507414ae63df881ca56f1e1c1d052b590de1ffa959c787238a0e82958c0db09154abe15882af09054ab68bb80f2a557225c35252a983c247a42da52a78e3a1572952c68f07b21232951c81f11394a8612285310b894a7e94d85b68f931f2440e5257835e1c3492b529d8b6a4a6e437889aa5331f0407952978d260b0a94ac0f30f821a92949c70d0a914a4622a8f50a51f089c0d2528d913e21a2945d28724bf45e40795223877e483641487d8a3f7120c23e84350b4947ce0a38176a39721d443351c98f3e219a8d8c06100c608a28d3c79b0fb145ee8bd9286a32f086c43d50c381e21a8c3e0c7c111393af61ef84f4919b12441fb48cb81b603ca464c1170d6e0ba2463c00f003604ea462c89f0e7d1d560248754904f0e9c41347a38aca1e8a461c6c124bd1aa612686a8916f101491148b5806246c23f6c77f0fd922be8e591c8914f116c861489988c24832438c0331d792196050919687ab0ecc1ea4861874e47ca410c65923f51e961d491a68527093c1494291849e0a42218c23b0f490f761d483dc84d709341354269849a09a21d5c3ab08610b6612882d8877f0e9c1df43bb874e0eea1e1c3a7078512b61d684ac87b70ea41ed44ab875a12aa3ebc8210fad207e410881e8f8320843e0421b90e2086a3e9c8710fa521164388844902721c443047bf90e21efa3e4c8710f910036409800c8fcf204c3f347b990261ee23d7c8130f5d1e6e432879a8f6f21943db48979132225a421c89910851ff644c87fc909b229c4264803914e200a42ac8a710a9227e45b88b490bb22dc42e484b916e212a406c8b7101921d646188748f3f230c3cf485b9186216a428c8c310a120fe461883e9017230c4054805918620120dbc89f036d20de44f88368f6b227c3da47dd915e1f723c8c8af0f21212645788488ec723243b148c1919a1d8a43ec8c50ec521ee465876290ef231c3b1487591821d8a2ebc8770bad1f7643a85d68fb721f42eb47d990f6175a10dc7db04351f5e3ee821a8f971f6410d479f8fae086a0dbc7cb036d00363cf800c8f371e6c00647998f3200323cac79500191e463c8800ca513013c8db4433875610ca257c3ad095d3c762678f1ca3470ebc8d1526f847e49ba1e9c3af07a548c61d79230a45f0ed49175287847a48028e0c7872381483e32c920ea3df0ecc8f751d38766474a79ac2591e6946d61d491b48fd3181c3f451718b2e45c21e8c3af07a10f361d783cc889b0ecc22644478766111a222c3b3088945ae12c916a89730ed425c427184aa09c28b6c25722d90b8e12c82e285cf096417344bb876a12ea1fac3b107e90bae12c82ea85cb096417242e984b20ba214dc25705350fde1d883f687e70ec41f943ef87620fba1f8c3b107e111261d9844888970ecc22544bf876a12fa8b0c3b322c149d61d89274a4e70d3493952658a564992106c25904194a160ff8136a50705dc940c86b0f8f229c3e3527f842e076a93ec1e90451215e43888569013229c404527b837a080a93cc6270c3e1bf28d1c609234549de1228531034949d6037862907ed0f061d383c0a4e71b44938c155065949be3c385b2a2af07148ab526d8f0e144c2bd8123249a47a4931526b86fa499a934c71d0b2e1d3a25ec3b50979499e2bd923ca4cb055c7d5526384620df4930c1ad03bd497e3bf92590946216c42e88c3116e219c42987ed0422137a92ec77f0a2215ec926925b846621cc0ef87d590421f5291ec23f247949660da871724af128c2a452558e3e0dc21e9c04707a5494e28c851109fe2f7a928c1550651493e43588a5914e2292926c2330af616ca925cf0b217e131485b52499e4e4314265912aa48f1d9c3b5874a897b1adc25e52458376)) (q (ReplayFast.packedGroup 6 0x12b68c78794863f0c7c72744ab85ee0bfc7068e2505d20d4c1b291ff1c090c7e2ee85db0bee17647b980fd0056004c008800f0496097417e87df0fca46e442487ad05ee0bfc2e7800900b2016c18f83f307ea121426c84ad0956174c2a0844b0f4a0eae22d83aa863f40b47f9831f1f451e9681b8ff71f4a0c7e18f82e68b9f21248c187930056004c008800f075a1e4404c809b0f4a0b9c174830b296610147e683f509b212b425585cf0a8209ac2258fa5063e40da7e6cfcd06ca41aaa59cd21017202023d2c011001e3fdc22584490a82121425584d907ea3fcc20287a4a8d719dc69d508f849600ac00982f705fe0bf4a599005211e414418f82e91f5e0d9402c8fdb28d609728ffc65304ba47fc76a54b385ee0b9c80254b188c20efa9f5c6db27d552be01b80311b9d071614a81c506dd52b68c787e0a957148462a54a98f0e16d2a53c8ad0dd1529696b879f1029528e1189364895f041425754a18c0600fc12e44af8d5a12baa4fd46f10f552760b58082915b207c456549b8f021ba4456881f074520ae3c083a2800b00144155499a30609a21e1c79d0785525e2f285dd0c99519e0209466a35f004c00f80d08cf346bc33c54958cf2524ea3d888e90b31f5c42c93f6a9231b8c31c548f8c2218daa24d449291b1fe43db944aa91717ac14d4825806620ac41287af1102020c19f90948f9720243e554898bc61a22a43c147220220b64168176a90b153425c548380b6020aa35c09928d551060b29440a903003c00d81388ce319c43ee40c181320302a3fc79d077d51f62f18270a8f71f9c12e54798cd202c414d5325a64a18e29f1c6530fb945968b28d7527c62f0232cc659075551de00991b6a2cb13648b285050a1a2f12a3ac5e3089151ce13c8428a8e31e1c2b291c68f531ea412e546f81c2086aa36c82f0f2951ae3cd87e4a8d318a40378270a8cf0254a32c01901a1518e9b181dea8c305c4041545f8c0e4a22a2ec09b0fca1edc061545b80ca0fd2a2cc0a10cb210caa2bc37d0716345223bc477236d515620c94538c0e0f32a28c65f0d11513e02383d08fd3013c3f4544d82d222daa25c099018551261aa94478ca63b52a22c7b50fc5510e0fe9142a8831b741a8543f880a1844a1ec05b07b950ee2719228a873138c20a94378c3a0fd2a1ac10d027150ce20d83d2883b107430383d2a8631a4435153f78a1a4fdaa17c389240550b63878874a74b088411293a4a8570dfc0a786c905920cd418d92032853201440a54278f0a4b9e11d92e6a84b207c4605423896a13daa10c4a3085e15ac87a533d8d6a4cf218cc6c305920ce418c473b8e1e1ceaa0fc6910d495076316938d084d4d060709340a837055c0cf53ad847a036c9d685b6877b0164019808323ee0ef2a0cc62d0849505e0e487290ab54a363bc928ca82b1e3437f54138f1a5002a08c24526d31e2c9b4540fa5720e8aa06c1ad28171c3c1b0540987224872a03c6d9066150163bc85670b69500e21790eaa803090c2e053ff8f0e4ff29b0c23d26c14ff611e85b6a7f71b240a7831ca7f316040f053f7828e1b0426f53f59012203a9f9c80d10f94fc63f387da9b73147c2838db88fa3225c3e853ef8aea15bc6d553ed867e0514361831ca7cf44fc37190529d5f143428c8d9a9d573aac5f58bb50a122f7a755ceab1d5e36ca9efd3df17b6143c5dc53e5a7ca4f9a738c51d0a362dfa0ebc1d703b239c29f2c51d27c94fae0b084f6a61f08e498753e9847205ea9f3d3e71a8e147c5d953e78a0a141c5dc53e58a36140c5f151018d821ba20dcc1b90405428e75288a72146118488053e38a3e4592088c115022208a287ed0fd1d9e115485e5131a26242e29f0c51d0a2634f29efc51b0a222ec29eec57d0afe15dc6254ce3828a051c67153db8e1a15b490a53d9846e0e243bd8341073d4f5e0de8228a7ab16442e153d3837a0dd29e8c53123394f3e0df843b0ab94d5603e9354a79b15e4289923ca587038c9615393829e4e4a9e5d39f22954f260278138a78f203440b535187264d4295bc23f256d489e0de9226a78b0cd459353c3832a064c14453c1847648243c291eb102a0e8a9dfc1af0ade1fda9aec22f0eee02fc9ae535390ea4d4a8ebc22f0f7e1f4c8eb53bda2f203c28a2c765228947262838147239216da9d9d3b303860b8a9ddc05904d54ee603e817aa76708349d982e4a76f048411681dea76b1c3439d53b38d6a156a9d8c76b1e6a0cb29d7c043012905660ac8328a75b122c9d5c84310d94ea6067838f21bd4e9e19486d505d14e960678202a7470b248df53a185920d829cfc10b05c54e760b084f4a737055c27a528d8b664a3439c539981b603646535397876a0ecc2ac5395843203ca9c9c6c9063510f621e81c70ab94e4604a938f803604ca9c5c43527154e3603980f2a7171d943b4855d044a126a9c4c7d310214e1e0ca8136a70b1f340f0538382ae3af29c0c1af0a914c9644085d6a30f12342458611230e10ca8a2c1c9264a45129bfc1b106c11ee63dc882aa6fb0a4c02c937b8f361fe2979c11f25e54de64408824a6ef1c9c14b8374a6eb010c8d88028a6e74a342d95371808e0f3a9b7c7c710320e8a963c71d258d4d36119851302464d34926536d82aa06829b5c1bf0b2208229acc29526b14da62cc85c2a6cf21744345365874207849b1c7d31039) (q (ReplayFast.packedGroup 6 0x3dac7a884091be5396672c8bef1b5a144c6e051f783920dda042d1f7010939de22e8e7690671b0c4199354a8531e0411b9428ab4b56941cf55919be656447a855a5915a1bb272cce5917d214445ec4e598a3e14646d34e3b8d86530a717ce591c7638ba0dbc1b70f31568e03684eb07e956861b382e8a7bf4f849ef559f914a1ba2acec1290611566e3ba86e8ab331b0c0a29196ab2f1dfc11c851f0b6d1fe63d687f8ab2b114c43051b58e1a21d28c2d18504d11fae3f787eb2369564e22d848aab1308fcac4557d802255f29cdc527273556461ff8f5ca8534fb4a14839eab1f00bc6f7558da50616daac5c12902ed55fe3888432915355fc4545099880a102c84c526fa4de470c8a055898f0e4cd48a0408180660204ac3d1f710c1561692785b6ab07229444a558190da55fe44b869e9d2f0d0c8084e959d2e114c74a4e9f88aa3a7aabec019012955ee03283f28c6f18dc1df557991421ba23aac2550ea901fe018807ea90f1434a43534f84724d3a8e4c23923910b7e2f882de904f17fc413556f8da655baaa7c23b2a9d54a62b19528a9871dd4a6153f984664fe29aac23526a94b963c292e4a5d708ec97548c38a0a230aaa0c1132a89494e1199540a2d3494c8b453bd847a4ef29f7c56927dd4f8628f93e0a68703849a15303836a4c0a994c23b26514ace11e92b2a4af15bc92b523b8ade48eaaaac6032af105760ae9554a97b0554a5e54af807e52baa11c6d3284550361c2940ca7ab090c9ea53cf8b2a4f3a96bc23125ad4dae121936aa58f164c963531b848a4c6a98bc595262d22661d3889890e30e9c4384821849e20828a0c787228155e601f83beaaef18443098f9eaaeb06f41bb55078bf6541aab9c0990ca60a42ab8c1ff027555be2f985f102be00a41f384f4aadb001c09d556b8872038c24c55698086064c09c539d8db64e72ab3c6190c361dc2a61c51129855596361831aa75716d49d5848caac7090c2df556185fa37e2aafc5e70bbe1932aacc7212ab1557603683f0aab7088c10f8204aab306fc25885950ab5555e0348228aaab09b4197555381b61222aa8cf3d1aae36ac28b8bec9e7b3cf469f851317753cf6287851d17b93bc679e8ef105e63b9279ec2ff05ea3cf2aa7c39b23da487aaa3c13904091ea6aa787a92a8e101485747a98f5238aaaa7d54f0f52389aaa7d547212555361fe8f5caa9743641fe911e9fe73c6c17b8ffc9e1f3fcc17b8f0eaa93401417b8f28aa8f102c1ff90d48f53392c1fe8e3880ff1ea403f5545a67a0ba2aa1c23702ed55062b485b2929725244a585f4aa7f08c411d823715ad54962829524aa7b2a9c2838ac2aa772dfc0948c48a2d345a45f591690a0236caa9cc2c9060954de33480b10b3e165c22552ed8d1e036c40e881b0f7e211444b92ed01e554d634a85f4aa67163421a938b0b860874110855d0eda126a9dec0d9277a4a1a8e3c787238d54c606d868f091954be0578555089554b63b4876d0e9554ae3c486faaa5313ec92c93670b61549e11981deaa4b1dfc8805523897651de2ee9476a463182c91855219a6a141c69c54c7a98e3112a8fc5dd00264672a8ec0930a6d52ce01894b2aa375404442551981260692a8bc03100b254563d48082aa27012409c479d8f3a0f02a5ac4c708a252d28bdc23d22f54f8e12785f927c554461a0950f82ee54363e4839ea6f316046d05095a6f24252a85c01f026554260858132aa0f102c4305505832204e2412c40b1049540e3618874aa0317f4a3d54f3a9e6030aa7fc23f0f0e0e8c8e1926e8f731ee41df5307a60e03caa7ec3d708494a6e94d86a2a9f700dc12e54f982160ba2a7bc6e529eb229443b44778096182423b4eaf8a3e3abaa79c1cd026d53c623994ef8c124a22a76c013097553ae1bb8396a9d302c4334844c878700fc1e154e7821604e299dc0e12675539611987c3a9b616d2096c7c30259538e3da87aaa9c31e14347823b29bf4aac1d154dd8f064a1ca6dd29b0d4953663da8798a7e71c5c9f993a2a9af1e141ce52aba556206aa6ac23f0f0e1c342b38389285e534e98f8738a9a31ea404254cf82164862a66c10d0975532e32f8444a99301941f853658f161674a0053098b1202fc117877707164c249b254c79896159c62154c58e5207241ba52cd80de4b32a61c57929831fb4a5fd24f0dd152f61a4832e8c6f4de431b54bb80be09a2406c80d06c152e630e83f2a3171edc8c554b78e3a155aa5ac5431ad152ce2fe825ca907197c224508f977e147c6b5506b8cd2112a1e4c0471c9d0c7e025804700a2013c30483cb0792181c18f8e4f1d8e3dcc890802b1e361314835824b01fa17dc2ec83ad04ba1f7c3f287e10f261eb4440908f29661844202805b0b9e520c1ee87910dba059426c809b0a7a43faa59c02b04ba1f7c8dc800f21e20eac86c848507e5423e01585f704ba1f7c3c984c50992176c2ec8011001e112c224848507b6446c88a90d90aaa0fd424884eb04520bf482181992236445486c90430aaa154c1fa8491091e13ac27482290ee216ec37b853ea0d703f42ee85f7075a3e0476d908f1cc93fde2d081bf0b553f362d085ab1f4b06fc2af4e058a7e1b3c29c431fa23e0c7c78d47a58c26016413443ab813619441d543db8c22101402d83da8ba7184c9dd431f863e3b1a2e7c611080a18e218fc31f2241) (ReplayFast.packedGroup 6 0x5b4633b873aad9f087c2e04fab9f5617d2b66c3df09ed5b2e2c892d0ad93036c06c8ca4ad8f010406847d5871a1f520f2c12103c95b162b5963c95eb0dfc1c58af4ad871dd411d8343285e22b488056c18a4e0682b0bd6172b355afe17f8f1aad7b196c34456bb847e16dab5cc57b2b9d5ade0de838f06e55ad634285f4ad67227c39a51c58f0e47129c1c52b27055ac608b84bead5f163c3a556ad87fe408ab55c34106862bbab54d0b32d4f43641ff8e4e98d70cd463553c586864f12ae0d5c10b895a960208094ad470e241c38b02ad43090c2e255a584620e1cad253e182ca4f7c9f085210a3234e265ec50719795a7e28f850d19715a7600a802101a15a6e1f18070a8cb003ca32569987063052b4bc21f065d5a5607082c4a08f0cf449a5029a052411c1fe901aad270cec50253738b024dcaae8c10f2ba159e60569678ad2314fc81d568f8f020e7ab46cffd05e63dcab45c10d02695a2674d906f2d0b115482d5683828a0c5a6dbcdb72d0a5a0c5f456878cee44f2b42c51f0a1a36c2b41c50517c15a062718424aa7718841fb53e5a7ca54eaad2c7812b49434672390d1080a4442b3fcd59068e2edab3ed67d080e103470d567da0be10247114e21a112416c2058e20acf714642868d34ab5b2ec45d984ff17712f8e5f1850b0a42145c6cf4be3ab5a2f6c27e8be2acf3198c14d56779c8e42ac1ff90d0aceb15a42bd8d36ace7391c855840b222159c631083eeacdb1764b3655f18f0208dca4353e5abe204ac5ed4eaba7ca3aaa16fc15d05bd30861bd838707123082b37c1472a1d33761a18cdca96b1e043c28d58a20b43a48559105296a443a644c51b0a0a32220f2c3872c924d8c0f255358c0a54d2b36c5db0d3133c63618cf0acd72b24b34c3891d2d599e11883872c924d8c0ed5665870e0e2462e5663870e0dec60f5661870e0e2460550e18eda1da43114e5d8c6a397487083ff2181029605280a30451597e007801101cd5976089836705c53aee03483f289c31b041ec8ebb09c1596e16493928c47188c13854bf8a2252fab2cc50517a5595e0958b7aa7c34f846d485171aa9593e19f964eacab0d1cb2a5643ac861f12b2ac5192c75594e0d7821a9a331c3468c47d58e1a15d40d787d4aca30ed4a0b8abca7f3087c19651e98b0247a49fc564f8eea593ab13c5192c4d593e1168519024620b297ac22d25e9567e361959eac6315ecb18564d870e4efab25c845103959261188387073d573e1a195ceac8f08c41c592032c8b22b4acd5643835e1e7ab20c5e50bd61a62b1fc2370f021464a1785830712529c40b875d113e42eab1ed3030e2e58baad9c22d2b660e7ab1dc123046e0e2c2c392032b67206440e87c70fa656ca3eac1df0faa42ea416c1450d8620b2b1cc21f09e5529e1a394a727b1582e2c3960aac6f1b04a1648a98efa19dc45486e6ac6b0f7c277563384aa09641955631845a16cc43588690f8e1f3cad9d5b302ed58be42e887caa6b186432648b1806222c4a5950738d2e54d2830d28102e93a7e8398e9f20c158b61a0950eac5704ac05f8e74a7374e6cabd931aac53412480d84611d21543e11b950eac4f04a441655d7866a575aa87c121070e543ab12c0490269588e1da83b109dd4a0e32587029ebf144c11c812325064932377cf5f07fe3d5a375c6ef0eb21baab10c1bf097d587e0df8204ac3b039c11454bf8efe15dca5f561b8b2615728e2c23f070e4712b0cc12b09a9585e3ae90baac2b0e4c3a6561388c63aa2b08d2250abd583e88890ab07fa4342420d30310824d0ab06c70d035e582e39c87d503bd0d7e387835ea9fb01cca7e5373a6e61ceaaf9c8a5113e57cab04c8090635581e3ba93d907122312b02d03f204a0ff480b54bfa97e16ba233c5830772119ab01c12302f958060df85950ab957fe2cb92d0a9b35364061482d905a1ba2afec77f0b6d3f4600f801b01cd3f167e8840b1f8957ee0b08330abf3053c26f55f7824204a4623525ba4b616d28f4d1e90b655526aa48f80abeb3fcc7b94835906a37e2af9c7370eba1ba26e9cdd31d86102c75354bb8fd652eaaf8c165024254eaaf7c7790af216caaf6c4a309bd57aeaf58d590a2e36b2af5c5210a3234eaaa6d54d1edd57a6291939caa8f007c0dd9546aa97552c859554daa9a3d42af3c22306611e560a295648e0b1c143ca51c58afe4712af2c787238b47148a055e38f92550aaf0c6c109c1577e91792129147227c45155dd8f0616daaedc7830b5d3c3e7878f60abb349d421255d7870e562275dc219091938be75d8e2e9e9f102c2028f4eabab37cc7a8840b1edd574e2838d9ca9a300c4a6852ff8ef64bfaa86c23702420e1ca868178aba3044c11448c5918a205aae7c38724dd57360e481c1097d572e0b0832ea93352643ef55c980360252ae3c6ab0fb9439628e93fc9cc7398c86383ff21c957161c98750a8ff00fca3f55c387fe435aa5dc6172975570610f84f4ab7f087c2e255bda02e384c1ff9024ab77100c86a55a182265682adcc2310716480a8c5c85d102d030601b918b018156de37c860cab6b04840b948359bd20bdc70641e3906a10ca0bec1e3041e07920bcc17d042205e292ec12b24b956ce10a81deab630b1c18255af82523bca6dbcdc117de141c6db55ad8a1214545e952ff846e4bfaad5c475079d56a62c9874aab4f)))) (q (q (ReplayFast.packedGroup 6 0x8d49dc47c98f925beabbbc63f2eed5df63b585292a555dee3c193fcab0b1dfc1a19584aef30a1c38057778c8a477abbac7890e955dce3be93fd10d621b445288970dca5dc63b086a4aedf0d1c8e0576d8042112abb5c6cf09e95da61c594a2896f12dc2af550d86825432bb3c78d0a5e16f2bb2c60723395d8e32f844cace30fbcb3897618c4a1dc26c8c3891b215d7e9088204acd311fc23d94458c124672896c60b2339138628484e09d2f14c42df4e258f1a14cc2e04dbf898e44b2591c2751645365611d8dd881d7090c2cd80eb0b7d347e34895ac9a1b0d248b140eb8b362d84067859b0486073422793a901d60de46864d1784760e82075c20b032a457412185c30ed21d9c298852701d6457c24e939f259a52f2686cec720fe0a7c15882a91faa44847b980372bfe5114a2540eb8a62149c29984f926d6082c0ca819301d6347c74b8d9106f6347468b84e11a1936461bd8d049a3f347c5b58d5d1b32371c1bd8b6384765d82075d669071203ac6a7975f1a7903ae6c8975f1d4238946ca8dbf16c603acbb0c7852ec136466d68b531b221ddc11d9761a5da0e82bafc56d21191fee34882c30ff656b2baec6910d461fec16155ad8efa56b244dc56d094644aa270c68f0efa18d4352889511362154270575b8ece4b4abacd40f01e1228e4518736aeaf05540ce5659acb23c5abaac287050a0672270c84509c15d4e30e864cacf718d43764f299e524322a87c59b2ac5473e27e8a96a14f560c3524fe58ada49225b0c39516bf1a1c3a94b57809e0f3a403c3890ef6534c9ec42118cca1112107c211041e201a5a6c819102a202440590a706352cb63be967a964709dc0ce4afb8e3a2c8c57d8fe516c62d843c2871f165a0dec1a1839d103a21bc5ab8b4d0b3a08fc5af4b578e3a2c8c8e78afa969b2d342ce8b5e96471c747f28b6316c21e1438f8b2d0e0e1dac1be92bd035a20544058361058e0d0c1648b232a1e2ba44068b5702c24604ba8c2750661543e1a492709fcb1c7448d891d2ea25d4c38e8b610f0a1c7438f8b2d0e321d943b586fd0df60d3c1a584f915d22c8c172837b05920514a878afb072a3f92ba9c71d123624743b2876b06661bf4ba8c6470c82477a99ac781047e470428d9334969b15843f68b4cae9f21143ff574d848a5d2e29997498f1a1712971c78525c60e72a72c78329c95bbe30484730d11596678083fd1e1954f61d8953c98b70dfc62d48c38ac6230a7bfc6031efd411e33690468f2b0cfc3ca52fb8d264beaaffc60129f5572e38e95fea8471b6cae553cf82b6508a913c725279d351e1c99226895700dc2554d43ae92350c6aa84fb1a8d54f631085f4a2d341047478461202d43ee85c8ecd08aa43ea830c23920c13abe22f8e8e953f45a475796ef1b5125464a8953d12b52546b2c89510a1a2a7ab2cc51f0a0a252a757ceaf2cb1350eba485111a855d2669c8d3d0a0a34d2ba3caa5156a128c5495745a1aa424c20090aea1ab0fec20390d4ae873afc87484552155186630c8698ae830f7c9ce573fa496133c2618f1eaba7574c6d3573d82f65cee3e4839aae73114475b57378ae615fc6d0573598ea0df45ff4f29a25a132c794571fae3e3b9ab99d109219e101472257318a2a14246ce529b8f064a6caed55d3aba62f64b97c4fb17c1574e28995d2a53b1e0c94e86a2ae5b5cb4b7d55818f0656042da567da7d614eaad9c1232b653886b3e8e209bb35cb495d4dd19ba20ff46ec572da5465bda32cc0a10cb1395e2638e5680bf017c8d3572b89863dd2b94c6f908495c9e2fe913e9eff17fc2fd8f7eae4b17f43008603218d5c8e7b884531ec55c8681184cb208937a66f48e370996395ab8fc4cb1ee95c7628485151505350e27f8d42ae3714fc29b815709ed5c666a1850117691f0e3c187c2ae2f405c709840b207d5c566908d2b0a22349a7e2cfc51c013d0e70f907b08164162772cee502d23d0ab89c48f23b95c468b981a490c3130c72b408590c200cc042570fa19644dc261912ead631adcb58570d80763782823c5ff23f13e7e02d80591f3d2f8e5f19046a5571e1495592bcae1714ac8f357098ad235a2b83c51118655c1619f882cae035c046c15703846e0d1cb7d5701978a14646b556ff9866144c5b956d78f025b5c1d156fd822212eab3dd5dd0c6a536aad6c6350d49411ead6967b1a7a14046a34c5da08e31729f0c1af0ad2549a9efd3df27c22ed45eb851517d55bee3c283a299e31b0467856f98c0651fa823c347208d5bde3c286a2adeb4cd48e04eb587fe3ad294fc783253d5bce11f96f18f0e16dc8e192b6addf367c2838bdaaddb4a8c95d5659acb22f5ab75cc290a3e2dc2b74c3b1075e109ab73c3b1075e108ab72d6e506fe0e2c60d56e59a360df462b56e38e1a06bc2ba8548ad270dec68f4c5dad26257a60fcc5d06fe0e2c60f4c5d98ba0df468f48c587122314b2456e188aa40ba9c4c381237e4e249df56df900654e2b6ec57d0b695b6e7d285a0ab0b1414ac29524a553088c11380b322e5201e4039564a51b198c14d9679015208a2853c21506c1428e11e92a89d4b14442bc928c914f3a9485188a708c6117c85356d9adae4f62954c0bf0afe4aa2462c58911895b5e45686eaacdf1484b3756d591924faab69c05f04d559be03e81788d4f161c353480d8a1a59ba403c80d100d) (q (ReplayFast.packedGroup 6 0x619e17c908ab0cb57dc0958b7cb0c71d9435c5861a0f2617e82c845f1d3134763688c5b8f121c0a60ecc5b183a0e2c68e4c5b86fa316ac2ec1fd2ac55c96229902e9eff1e34b504db18a2636c2221c0e308853d5eb928f7f1eb217e47ab479d807e1e72c2dd08b1dfe133c8315859b0423b4288ed11d1d85615e36784f2896b09142e243e587620f940ad84f3096a17d231bc5fb0c2618dac2ac78b0b3216f2c15c0c52a155146084982a8887110c24d446f88de5142c29c8c923010c7e1e7831f079961460ab86cf0a5a13cac27c2330ad216d2afec23d2bf957ee36d95faa12b102c84a9506b09b1534b58548da91a511a9fac38305924e8c9fa9392a923184ca48546180b25182254c05b075a1e4c3c884a9287d129602d8611075a00b42fc824f0132194c2eb87d9105e1e6c252943eb09719942a9844aaf1f1abc25f56538aaa07ac2d14feda46257d2779cef305ee0bfc7f64ef39dfe0bcc77955198a6a0f42219c0db04625beca70881d2ca610ca8c9c24502aa0d24a8c448b8da25e3a219c81b112e207442287bf0f0a08ecbca868f01b617e424580f10ca202dc33d9193086561262bd91c6b08f4ae4077567b8d821424b3d47cb828a1f2c3ca532b845e02fc99551bb8d2246ec90457c786fa4af2bdec33b2e595b56b6a9180a927524cc05488f8cf65f1c447530d88ea4a2242fc81d108a1a3c06d930d01b6207440d87bf112e03c4bca80b50cda11fa421c5dd0d11084e2178717036a4c0c2a5885f0426210c245435d835a0d72276c4ed07ed49f600381390276060c93e40f580865ef2077c0ef042603d2bb8c77d1032206c45288972ee21bb2c22c1450fad212e2d984d7109621a2a51c77b035e15d4a51584381b6509a9b3c565085e152e2da93670a9561063ae8360ada31ddcb68420f8706083ac1fc6d10e0560f628e85b6b0771a44a6dc78329b65dea2a7c54f097160e6b908ef8b06360c47635837ad624faa4a1c41b26e124fe4a1893f005160d61a18341179160ce25193f6a6df08dc9b75291889e0ebcc0e91da9ec74a447b1566dacda5af2c18d0b308c2448288ed0af08c24472c17c65f089560b632086470be960ae3b58372905b31745338a6b13da250c11b877510595b8674796e1202d60a612b82530575609e23d9763090560962ff85fb227d608e2fd8f809ee311847b8582189863b2ac0fd81f304235dc2808bc8b04313fc28c8bc0b03f2efc6b3850d1add60762f685df0d11606e2f185db0c9960661a183890609605e368832cb02b1db41b95813a6ae080a256c53107a3024c0d1405180a2182c1e84269895a09a2c08d4470fe61f7caff4035806a074c06146798c0219e4aff580f800e010cab6813903d6451ac06c23704762baabd0c51f0efe5e82c05c6530cf557ce6198d710b0235aaa4cc24f01321e42896c0512259017e126805ea8ff1dec1a19203103257cc40b51858c1251422e6c603081251fa2e4c5cd0b92171c8c282908b9b0974a4c87df0b9a1fcc14853378bfa52cc99b85cea933526412e420f8e1e0b2419c86c3169a480c19c82c9041d5b7eb6f880ea3875dec8e196fab01306fc1218591040d590e2b6925882eb01f40ba53818ade4e023e6c56f277e1f3492c485390ba214a0bbd64302ed601e0678482b00b1644ab157e58f16163c2de41c7838e5f92be0c0412f81600e0ab98018482067abffd7ed0e6d5ff6049842aaff74604b588838aff30a0c21557f78e724c7cb4757f585425312b23c33d2c8d5fbe0e492f7097a5fbabf9c39725ee505c21a85aaafe30724bf7c72906e55fb645f881f074107961a081e4afd7161c9314ebd8d9e14a475e57898ed21d9cbc4546b9a7e51ac69057e98ed2125abf3c3df27061dbc24b57e5838600a2bf1c2250922157a419c33f106558e6ba486cf2c715f869b1839eaedb5db42fa57df817e528abeec49709321dbc11384f6afb708942af57d98e3a157a97bc1c925ed5f5e39087250be95f56027919cafa7148c69257d1802a009409a550b8022542abe7c78d0b795f361c59320af971e2c2de57c98d9e1bea75dc4911d755f1e3f395feaf8b019420b97c38086064c04a57b980825ee2be0c0a700515efe00d9224af7b04340144fab875e0f147d557bb8f2650fabdcc0a701a15ede3f9809d052606c43c84b618b3e2d82bdac01b04da0b8a219c651086520963098059104620948c193baaf6714b4bb555e5847e5792bd8d479093541ae3688770906714844194fc7816241aa6f8c06f1be13f0e12285be9e9f1b3c37e4df7a29209c26f7cfc31f8e10146fe46ef9bde3d3c3774df18c520fca6f7cdf71bde0ff46f84f0faa92100478757af8dae13d2bd6d33d05c91abe35986af0ee14e261649388af5708b41178ae0af5308ecbc057a7a3a61c9c3348374af4b1c342b68734a52f038494b57a387164f82b7ac7872de95e8640e886f27f95e7e302864caf3b1f3c40b839aadeb08fcb7a579b8d9a1b2c2fa47c18f0a10c43e0941eaf330e8c10c88190f8e4ee2bcbc23b06764dbc9aa56b58e9a19fcb5a57958d1e1a8abc3c23b2f0d5e4e368834d28294a5611d80db0f0a1a3c94a57918d821434376578f869a4b72bc6c561238d5e2e367978987be3af4113849caf0f503c079578585960c6abc1c81923815e06360949aabc3051c28695e0aeff148c1ef8428a773) (ReplayFast.packedGroup 6 0x4eda879c64b0841430e50e92f71539428611881af03bd4226386877b0e7142061d883b531593aa6c2c8ea8a0cf1b441955031a3065b4a0c2c54304fe06127fcc1bd06dd209e83383fd211106160c29031075e0ec4b07479db18a62fc2cc91528787180c1e14185830a209c7fc879d221e625484085650aee2a1a840d8952102248448e93650ae224b2840d89521024d9c85094010ece1e34b118a9715325b0c54150a1959215c45585081b12a4d941ca8ab10ad662323cecff9104e07f47b58eb91ff2209c1008561030a0ebc3ce905a9ff306141d783b32e85209e0c2844f004e008c00b813b31b2261406888269d730bfc7914827875e0ecc75c8827089e0ed41c38ff90e920e5c97b85a89ff30ebc1d996889d7343f47fc90a108b63aa2413d0fb1d72428422c8ea8830b3dac84081850a86009c00b882714ae5414c6c4185a1023dac861839506f2150c0398027002e061409c98d91532251c413989106664bfa0c2c0eb0a860ec41da882703220614c6c84f115322a3c541838f122a286411e96c328562a5c1a689f2a1873dac01380170276636451a89852186251c0498542a1870ebc09096f91e09209e2f88027075e0ecc82582ef200243fc85f82e92aaa0d4c1b28823104e3f5a840d08b1ed60be417f8543004e005c7919505209541be22790498046005c0685031850e150a7fcc4531ff1406e018860129291e761d783b3076a3d248379081210e180cb4281fd0f3a132c77e4eb988a2117c75c4ff988c23ae2413c7f3241d150e1d783b12cee150a412c8252a0d150e2a188269d230d0cbd44827875e42fa2a1d6e7104e3de4b7385431d223fe417782f72be2412a748d6e707620ed44138e911cb6150c9f58a370be2009c1748353317a180c1d983b52df209743ce87e50946290448589ad105243cc3c2823b01b21a44aca84552185150e2f8802705ce3fe417b8f2313d20b24c5e82f3004e005c1d983b5211643fc89385432ae244ca806c78d26013a46019803f1be9209e1d7827d04e60aa415582ad1482242c4d6878501b24034748901b104e00b4bc3500d86820cd41a1893b13d2122c5224827875e0ecc8249629206240343288389104d57c619983b1076a4fac1a58349146e2914af8893ab1bf1a444d958dd8d22276ab42d6851d353a761128e9cab0f561c04158db8ed61d9437f56d38c2e5b4ac6cc3af076a42fcc6bcf230996449ac6ac6fd31a71dac3a658d194124fac55648418aca2102c67c593296d63363438478afb30ecc1da97d8ae7f13e4b9f58cb81b2632611e80f0b18f166c067847ab17f055cc5f58c58b1e52dac61c5391c0a13dac60c23d25395ba632596e8b17f0ec41da852709e124e64a792f7127162f61d983b5141a4bdc51c58bb87620ed40a28147317327f49f58aa0b16f4fac4f658b592064fac48c55978efe565c2d788f70a36141448598a5123162cec598ac50f062b32c59c77d0efe2b02c58c45321d525ae4b593eb130d52de1d983b5296d62bec5785870b022a3ac57c9850af2263a6f0c9851bc225c2c56c15709e162ae29498a98d9e588ac53c59131292cb628d8b2cb14b0ec41da98a382ae14ac2784e25848a3892c50c52f30a9627e36785252c4562762ca9894b137088c10f8206b13306443805897876a143c28b851509fa254c56298511541394e93985389bcb033c2404de1925e0fe400e83af002e23ec04a807d1bca378471884cb1bcd378626484c71bc138b612285c29bcb0ebc1da8de51ca613447165895837e4e5a9b3c5830ad62af215bc985056e2a3cc4692d531260ebc1d9847b30393a761d883b30d161a3c24f8a6c856f0adc1128915311a624c0df8a87037a286438b81a91d3a4d9c54c5893875e0ecc24088a714ad4d9e3368787047a0ec41d9868714ae2a4c2b2936714da127c345929c9d3b0dfc74e588d856e06fc54381bd1432624c5478915137e2a4c3d1988cb1270adc05a81bd14322454c4992d515322a4c1bf9426b12703644df588f8a3e141cc478a970d9e2a0ac48c3b1076a05140a3914eb11f13e4283962315053a761d783b30ace3a7482e907108aa11ec52b514f93e64fac54142b7856e2a641c49397004e005cc478a8f0486081c09c80eb229d623e15b8a99272e2a1c2b3908cb11b033c52b42b78ea60adc38f988f27a50ade2f8988d0ea62a5c01383b1076a286417498910482081c10482b7229606540c0936509e22a3c5418505069227cc1649000b12362343a98a97004e005c4a38139068a082c10382b70456090cc3b8915151e5e84b47588da72e2a1c2f88027002e62344f982e71a8e286438b82c93122251c09c8337040e090c547837b22824f1e9e391beb1230b241da824130a23894541833506f62a3c3648b4d228162363c485f1004e6234174871f27a61d44c47c2a7004e005c86f820b048204e2c46c027002e49cc09c8207043e622e1a59816b1131acc25c5887a6162d5c102536d869a4db2c42c6772539620e12093d6ac3f0904b0f588186fe3a92c3fd0431ee60be483f587d9eb6408c17e8f0ab0f7004c00881ef039561e6c2888c924e561de7798ee705ea3cfa3a2c7450e821dc2c3ac38f24f561ce19798718c4a1b6ca2d586f9e36132c886473b86fe1ceac36c5650afe15dc621586b8f1214e4381465b8cb619743b8561d814a5872c34c6030f39))) (q (ReplayFast.packedGroup 6 0x226c78e8ac89137257c27c84db126a3c1c8068a8f1136263c0138017296e2ac42b78a449e3b13e426d89351e0e40344af8a8f1136009c00b98af148b04ec5224f07926a136c27c8fc312be57c4c74495fb1d213ec282895f152d0ae61d783b308f20ae423d495fb1d2140c27d893509f2257a781d609101d291626d83af076a3c7478384c52169226e27c889b126a136ca09988f09f2136ca098a4509f213ec27e96e91475291627c84db28262a3c281895fadd228d244dc93509b613e44af9899113629147e18a8e95531a3c6ec4a45875e0ed4b9f489bb132291426d9895076a2aa427f8ac5157248e444d8ad49553073454782b7247203ac0fd981d3125257e554893509b613e41d783b5312e2a0cb8e8aa1146e48e407598e5155924d626d84f90be2177c2f685e72e8624d44a58aa112be504cc78495f926a261c2f685e70bbe17c44a584db004e0ebc00b83b5150604d40918f1d1e0e130478144dbaa0a257cb42959909b655544afc4db2a0a5a1427c91cf12be5ba4af8495fa39e13e4b74895ea39f136ca82988d2d09257ea8298992d09169e19a942e89b75414b429385148a473c9c29257089e5414b4285a709f2008c1d7801707620ecc1da80d103fa4d944af981d2e7e2a4c54c867709b610bcbf48a6ca39f4e1492b844f2a0a5a142d38023002e0344c538ab909fe2a1a522d1cf148a13fc51a51cf8a12473a92bd257270b5414b149684a4af5414b4285a7016a1584b1198a914ce43342c6859915722b5454b81af0462495c1c59384b1535414b4285a7016a13fc824858d0b32261454c8a8729470e2ca515623aa0a5a140e6859b219a13fc52b508187620ed4278821f2c461d9c1d785c5210210841438422a10363ac27c9081315263bc49d5685ad0a639c541974331c62a82c73d8f3155a63d4550859931cd63d6b429742b1e75a14c799743154163ce4c3838b0ef617b42f385df0be25a144a582370b4e158401180171506048cb068a9d0b1a0342c78caa90a322a0ac73c5a709f2008c00b936501a15a16b4285a709f2008c00b98f131ce4d942cc80d0b1cf169c05a8023002e639c556898701a20e2c2c694a3153963c6ba69684a08b408c2619044ad0b13e4b428aa9311f5ba4c4750f38482080c11181a08b4f169c879589989f6141454b589795061444554588f9506625c51b57438b5a17c42ef85ed0bce6234541851312954a463458496a1e743cc9485629ae9a24d2948c4f9151e4a4455098a921022b1428c8952a5232a3c948988caa330d3ca8c529189fe2b14c4b8a3b09f20ebc1da973f0c964a4287bc77b2f0d169e2d384fb21e6158487b55f1ae862b12aaad5551475566628184fb1469565655892f7144956063c286a4aaab625c54752ff8d22273a948c3af0762626421350f389f2169c49a96e721e5443e06c89b2a1fb0914b1450f38b4e24d487984fd0a125d3454b50f3946a13fcba68a4494f70ecc9484935926a29ec49d84fd128d29ee280850b146924d649a95f109f243ca4afd5f1126b13fc28689468b4f13e4c7498a9210243f42d3893525fe433249ac93512be55544a9495f8a32623a49acac52b2a257a2d3c3b109f2588c3b783b3076a13c4113849f04461dac2af89350d764204c548561039a29ec88798eb0b4e5604c599599158a2ae456a8acd31ba1c3443d886f309d566611683b10766127c28f8ab114ea2b0456481af0d1e1c34acc80e1139d63be51d851f148956061d783b10766254c4a2893b0466108423e862d0cda255c3479580b1db1d9c2e24a7b89f24204013801d0046005c53d8599127e63c452b4a7b89f24204c548a7b12a655544af4a7b94f6623ec478a8ea1fb63a422790fd31da13e41d883b509e2088c1d996230ed6157c84098a931dd43f627c90fd31d163c627c83b1076a13c411183b32c461dac2af8a7b0b5163be2d08a7b12a614444af58ed89f242044a398ed0a3e2a3ac76c4f931522a5ac75c4f9315263ac28e8521158963ae27c90813152254c28d895eb1c713e49b28aad0b3629641d783b5154a6074c7158e9950613e42f885df0bda179cc74894b0a32145c55490f3146d63a6c748aa1150613e4b738a370a2a5d3455457e9afd24a82c74ca8309f217c42ef85ed0bce144c288850f12962aa451b96e981265ba2b73c0932dcd41d622a9074b1cf2a0c55684f9075e0ed455485111542166cc72caa5303a2964c71c6772e1d63864c7859f14bd6236c468a8f0a0e251ac46c4fb0a02254a87bca8f0a0628d427c823f152648044369177075e0ec44df89150d220364a0e94dca19b266c2cd8a6689b70ec41d983b521ee136c866574389fe2a3ab42caa10a222a0ab14c78b0b8957c64af8501152d56fe0698498a8c7518c68b50f3875e0ec48795505aa0a13e4c5483b1076a13c4b11908112be087c3b395950b8a2b12acac513311d541627c90812a0a147caaac511128d541688784f92102254c28c8a8ea5ff13e4b11876721024bfca4ac027003a008c00b892f0b3624fa97fc51914ae4b4c4c2510f89f243f6b11876707620ed4736d5bf09e128163488a78926b13e41d883b5210262a49f58935140a14644f94a7b876213e41da84f1044e0eccb11876f093e088c3b5855f210262a401380170a32144c55c8a7b158a4d942cc81351336299c4948123017e10bc73650fb835e) (q (ReplayFast.packedGroup 6 0x23961d783b1076a18d472e8e33098e3952420c3af07661a1c6f2479d846e5bea109c84104261e2c011801707620ecc96a87d70f3a170c110824501a2126447f88e5130a25f42b5940291cb15cc4729623122923961be857307b6136c2f885df0bda179c47388e5129650844a248e58f02239247fc3db0f02136c013801d0046005c52b8979127e15bc1be88e5868e56ca3cec2130fae1e74531879d04264b544c9879d0ac2210447283da91cf0df411883db0f0206d41d883b527d662fc62e839f103a1f4c40981df2606048c4a248e586fa1e040da97df12491e762b082130fae4b5442083db07620ecc3be879d0cea2394345868f092e29b233ac3db07620ed433a48e594ae1c5c01183af002e21ec43a881311224b844df80d123aa50c23cec3db0efa158410987d725aa210438b83b107660ed43ce897913f2239443d963d102625f492c97dd130d23961d883b30d161a3c24b897c90fb1df41d883b531be21ec36086c3316e29623cec3db0efa158410987d725aa21040da871700460ebc00b83b304620df4068879d23b61d2443e881d257521f61be83af076a21f23cec2310ac2009c00e8023002e243c68b9463103a048c409893f0f3a4e0243ec7d32482498a42ec68f2c79210610983db150e2ad43be92d513161f5c52d8585035a24741be97de8faf0ebc1d98599319912962b1856514ad084e1ed83b107660ed4c59821315262b0455a88c3154a12944e986932fba29e2252c3b1076a230c55293eb14021b0c38b856310ea219c3f6823d1249084e109844f31661cb41ed84db074a12944738ab11252271c48e8691047a5decc1d8867253e18bc319854b90ea1c4c38a91a0894b62cc1ed83b1076a1c5c2529365151e4bfc43a887b1122204c2a587d713fa4fac55084a310811f5ec5992ff07b64d9443d885710ea22443e28a8f09b61e8c55087d710ba62944a9833f028a4bd242ed8b307b64e1451d4841a7021f5e22798e114ea0ebc1d984790cda5e523d1c4a32bf1152e1d783b107660ed434397dd08f22a842b09258894b62cc252854a8ceb1b04361914e8a971c5c1ed89151186158c8e786c3094e21d44339596894f1a4447f44a5836a1c5c1ed84db047a5dec43384a50d8254a425344a589b65dec43383db07620ed42528a8327d627cc36184a790ea1a444df44a589b65dec433885b047a113c39685630a96152425384a511ca19d436188750d22270a33ac4db2ef621b444b8867074a16c443a86a329ba1afc32886332341129626d977b10e6219c11e83b1076a12942d888750d7613dc09f87d701b229122d8c6911489129626d977b10ce1b0c43a868f0d220ec41d983b52fba26da109d8b307b60ec41da821314ae297c53198df14b6243c46185630e2e4a1c33a8a5884270f6c1d883b3076a084c2d884a515262b0455a88c32fba2a92252c2130b6262cc1ed84db094a1c5c3d19365151e273c97f89210ec621f42b580d922ee225c42e86a32b5a4b8492c845b14762a840c280f10a5608d44a947a38e2e62cc1ed84db07620ecc2b285af10de1e8c948887a8f471b043618a450f46473a252c3db09b60ebc1d883b3076a2a1c55889c7125224742bb85af01b260ec348823d277a219c436929d23d621d48bb845b08c20b0438980f32122129484f4213b166136c1d788410d1e084c5438ab1138e24742bb823d275a4ef494e80b523a921065608ab51082274a49ac68f0d26274a494c3b1076a1b0436189348ceb4fac433950313d9084e33a8565042519d61ed93652d8a2a3a2d8d8b307b6136c5368a7514f229c446185630e2e27bc2d786c310de21ec34889b687b7276c49483db219a2b144cd8a67152e15dc26d823d0b6221b444b878728622b321edc929159a433456298dd1336299c54b857713b6537433a878309b608f42d8886d22ee0ebc1d883b3277a0364230845b01e64eb484883db0b9f46cc2e7499ba19a2b1454b83af07662b34c59899b1572158c516886d112e276c49493bd2d0a50c256ac3a50f7928b68668ac5159a136cbbd8928933728b4c4e899a945b433456298cf15aa0ed41d992f7145a62cc26d83af04660e140d6937323d25a1633680b508f958261da8f12a19b008c00b90cd14ce582456a92d5133624a406880bf1d8d582639690cd303a299c56692578cee4482866d609089e43342c68ab90b322b543868561075e0ecc494822f24ae11f433697cca4af582422790cd0b1a2ae40d7859915aa495c2b080b52ed158261d783b32c1258a623c82b308f5582654b8023002e299cb0498c525aa2ae44cd80d1125215acb11c0bf1d8150861d983b5284158265338acd152e2b54c0e95f18b065a1a9f0c12127c1563611c958cab0b08fcac255998efe494aacac0950a85259e06c8966aaab08b411a88fa9e0f0ec41da86c11e0d54961c48343228154161d983b510ea50b43869594a9ef051caa1549f847a497a9c2d36509b64bfc31a94f6a6cb0ec41da86c10d8662e2930c263252d495e3bb8775159924e61d983b5127129be1c2926093df0ec41da89ef27d629ba8e7c3b1076a62d2840c3b1076a051c0a298d09e3b1dfc26d83b1076a1ba4a928f078d866342522c3b1076a268c9f589c293f30ec41da86c10d8625aa4afc693293d24d654e93eb13f1226eb59886889b713e484084f909b624d4783900d12be) (ReplayFast.packedGroup 6 0xa8c90e821d26a219b41aa83db0ad6128c2d888d38f16170a2d8c3b1076a16c497f8aa1131e4fac11889fd067a5cb22d8c4db29fe4a6c19e85b09187215c22783af0766229c011801705424d440684857a96e084c1d783b31442215c45382af0ea521f61d783b3076a43d485a84532251215e1aa856b042617c401383b1076a0ac415982ad10f6128c42b8a1d27d60baa43dc3af07660ed487a90b508aa3b2242bc3550ad6084c1d984a3143a215c7fa907105e63d9242bc3b107660ed421797dd14291f163e28ab090a70ec41da8a1d27d62792416c3db06f249723e2c343297d155e3b5874e86ab0f6c549877d06aa2a641098a190aae26fc1c981cd056e167454784db0ac216bc4718ad51229155e1aa8a99076a0ecc1098a1925ee2a1c22783af130a15cc1c88557151e168c11987c52092229a3e2ca930cda0a8c94e8e9d2811155e1aa8a990f1626141098a190e3e0ed41d992f7150e009c00b83b10e9a0a8c1599409044a1264536842f20da3adc0e9813b1e210d561da83b30426286497b8a870cea0f6c3ba835515261c344df869126a50d5633b8a928427084c1aa83af21660ecc878844f0bbe17b4229868922410d561ed87c50e1e0ec41da835510ae629c43d8a5714b6155c9f58a592c86204c43e8a628aaf21ec52b87c506aa215cc538a5b0426155c1ed84db075e0ed44f686c310a62964c5f88c31fca046c41648c389b6629c52d89ed0d86214c52c98bf0eea1c3ca4a833f2b36228443a98df14c50ae615c82b690f70d5442e88578f8a155c4c2821306a6009c1d78017076a04ec1c1892e86ab0d542ab83db0f8a263c48e898486ab24d4c4a8857126a62543e283db09b6230c1aa8a870ace21ec4694355b12a1f142f88353004e008c2f683af07660ed42bc924910f60bac14d90031fb20d5484681fb08f5230ec4a87c507b60ec41da8a5714b6230c52c93eb041e27b249ac93507b61f1452b891d14bd24d62b083db0f8a136c2ca887b126a2a3c469c8d313e524d62ca83db0f8a247442b492d926a28144db491d8e1e08fcc4048d386fe0cf493748578f8a0f6c42b887b0e1e27f456093650eea136c97f938510ee28ec45298a52b360cfc4a9485790f61f141ed84db11a6215c5509365156227f4429c7a310a6590a42bc85711a70f6c3e287750e1e234a43dc3db0f8a1dd4387887b11a719d454788bf89b626fc48a8a932ef61a448e5487b87620ed49f583db0f8a1dd438788bf15424d945589643102621ec97f8ac0917f0ec41da93eb10af215c3e2870f07b60e0c752823d1231215e3e283db0706230c3878ea5047a24723e2c55704260f6c1d883b51532267c3e293eb155a215c535885d1592230cc4e8abc90bb0ebc1d998c690af084c1d883b50f8a4fac5568557133e234c1ed8f0715320ecc4738857157a49644098ad10efa217443d929114fd215e1098a990aae267c47388d307b63c1c26d98a710ae2b2453f877f117d239e2b0989526cd21763be885c8f8b084c2ab899f11a60f6c78384db0f8a629cc4a8ac90ac21dfc42b8a7f117f16bc43388750d26278242bc2130aae267c1d983b51f4a1db41d884968f8b084c5048557133e2a641ed88e715922af44e388d31e0e278445f88750f8a234c78384db10f6215c3d18aad030a62fc29189631496420419f93b91259239e1098abd0aae267c46983db1e0e2a643bf85631336239c433499b8efe136c2d748d387660ed438387171f4a2af22abc3db0426234c2ab8ac90466136c3bf8a99133616cc4338873103e276c38383b3076a1c5c55e855f0446087443487cf07620df4936914124c60cf44b18333023628240d0923327d654724edc77f1e0e239e43a89e1117f1a44568455787b6084c45f88d30aae239c4e3c77d15a1155e1d983b50e0e1c5c55e858d0aad239e1ed8213117e234c54c899b1e0e0ec41d983b5138e29fca9989e115a25f7455e869111ce2ab24e3c21311a62b4410988d3125a0f6c10988d31e0e1a3c43d8845035a08bc06d91972102258cc5f8aad254a292c4e1c5312dcd266e1d983b50ac215bc2bd8abd13362b22469c1cd07660ed44698561315e15d42c38a8713374e5c2ab821d12d71d942e148d3870a0f6c3ba870f09b6234c33a8739117222941a186e892cf0ec41d984970d16465a469c213070a07341a983af076a234c497c3972485234e38783db0eea0e1439c88bd0fa6046c93148bf842622fc38788d314d522fe10988bf11ff23fc2c48585153123fe535858714ad22fe10983db11a629ac3ba83850e7222fc40f92d691a7234c1098a7a91a707348244213842652dc2b097d903520ed48b898cf318a0f6c26d88ff131e25e44c288fb0efe08f42d9887312ce24bc4c988d307b60ebc1fc83b92abe18d4857492f87620ed48e4984512d5234e47f83b5042645c44b888fb12ce63144c7823d09b60f6c3bf94b70ac216cc436917710ce633c4bc88d32fb206a41d2892f314a261c3cf80f301e2015c05c80bd02961c16382808291ff084cc6798c509b623fc4cd926b14bd266e10998c53166084ca5b85612fb206a4c62823106fa266c08d925b28c624824cdc8ff0046084cc678017076a45c406898c507b60d0c8e2962b124123fe10997d90352633cc6283db151e295c48a877f06fa428a473d62f24b120ce1ed8915152627cc3be86351065))))) (q (q (q (ReplayFast.packedGroup 6 0x629452c84790d82243c11e87ed10d6215442685b109be25e42d180d1042a052c0a690b51d9200e405b8799105a1ed4841803509a916c61aa821314220ae41c983db0d8205dc52f88e7094a1dfc52b84db076a213445290850dd20bec26a43d982ee0ae41aa821307b6136c1d283d90b62284446f8a5f121e0e4cafe89b30f7a298a2d8c2b9090f167c42043d987b205dc26d82b9042625bc38f835512f20ec41da81850d0e5c6c1c887670e990f661ec817706aa084c1d883b3076a121c5088a5711ce4bdc2b785a30b62055c27b876711ce06bc15c83550426284438f817714be295c416874e8b6305dc26d83b50a6e11e4891448782ee136c24385370309121e15c83af07661a1c23e83b1076a0f640ab84f70ed61d9c15c82af0e990f660bb84db003a005c29f959482ef0ae41aa8027003a008c00b83d9317e05dc3eb893e82ef0ec41da83d905721e2c0bb85231cd905de1d883b507b24fac15c835507b6136c24385990b3a295c47389ed121e55544bc8145067e443c0918176890f0ae41aa84870fae28ca243c3d9317e007400b8095090e0ec41da93eb057263141ed80272abe20cc42b85b1026a19d40918859156a24942b7807d1bcd21661d783b10c6a39742638f0890af084c1ed8a2910ae241a243c2b90fae121a42bc07d11c919d60138017026a37822d8c71f0f160e4c2ce874e890f0f64c5f82b925aa16c21ecc2b906aa0ec41da87d725aa296423c8487149e16c44e183d9146516c61aa897914ae009c00e8023002e24fc09a81232c11121e15c87d711ce0d5496a8979035e11e452c83db004e0074011801707620ecc24c8a63121e034c11784871466270c49f814710b1121e1ed83b507f218d4aaf910888f30d5452b915111cd0ae623c83b50766084c51892f7157a0ae42438aad094616c4564887d076221ec1ecc3d9219d121e23c8487133e16c456482b9004e005cc5f8963026a048c78d44878b6211e4564835510ba29aa23cc2b9042611e442b8587123a121c473847910ae0ae42c3885d1315121e38682b90ada0e2433a447988f20ae41ed87750b6221f410983b107660ed4512936525ee2ac4bd290d91166541424390f088f30ecc1d788570ac219b415c856d08f2239a48ec3b3076a4bdcc53896e90af0e2448e892f0cea1c3447382b9004e0ebc00b83b512bd19d649782b907b6247442b887d1252121c3ba8355004e0ebc00b83b1076a1ce445988750d8619d49f589ed12bf446c859910d0b36132c09a8f1a925f247449498bf12be1c34497495f90fa084c49a83d910f524d61d983b5218524be48e83db10ae21f449484870eea1ce44598875317e0ae41aa83db004e005c3608a5901d604ec4fc812b1e3524a61d890d8923b0f6c3ba85b110fa084c1d983b5144a4d9497b8ab10e1a1ce445995050d26273a2d8c4db07b60ae42d885790b5e2456439881f2a4916c61ed84db05720ed41d9821314624bdc55e85630b5e21ac4528f1d07620cf450493eb0b622ab247fc6353075239e1aa821307660ed450892f714b5230e26d8184917f128c26f8215252521f643e82b904260f6c26d83af07660ed445f90b3221a445426384cb22363c6c461877511ce285453a92f70b5e29c42d2886903fa227c23e866d2f49239e45f83db09b60ebc1d883b3076a126424b97dd044a1a2c3b6853b0abe06542d2974703fa07fc23e866d253659aa461c3b107660ed45188a7f25ee5f7455e84a3155922fe15c835504260ecc1da8a1114d6297c97b85790b42446a43ec87d07f2177c1d785e707621934aa5487d85720d541ed83b107660ed443d97dd1186293c121859b11cd21ee15c8213076a19d44e1887b221919d615c8355004e0ebc00b83b52166443426584c71e36446c09a887d0b36454a15cc35504260f6c1d983b514ae19d450c8a9925ee1dd4543870d117e26fc5498a8f0d2246f431a8a3511fe26142cd82b891ff0ed41d9821314324bdc54381af0e1a0f6c3ba86751386251cc48822d11fe29b44af89be91ff08b4c4883b107661264069896691cf0d541098a4f2752285243ec35504260ecc1da887c91870ec41d983b509b25f74c5f89ef14fe25f4b27894490fb165497b8a1090f728dc25198bc8b5f1dfc2d74857876643c23e2c6c3067a1ba22d8c4a322190d561aa821307b60ecc1da85b114524bdc55a87c531662b0442b97470ad6136c1d783b107660ed4bee8a79085e42742d7924f07620ed49f58a010d86136c1dc8a41314a255c19f86e890af0ed488647c5876a0ecc10985b114524bdc3e2974722191f162d888570f8a29e242bc5b1076a0ecc1098a2925ee2ad41aa84db085e215cba390ff085e0ebc1d985232646290242bc3b50766439a3e2c3b107660ed4bee45b18b620ebc1d98ec721e2115485945b1842616c43e280b50ac2113c011801701a20a842ce9351144a241c9de89a68f8b113cc0e92570b62113c10983b107660ed451892f70b522af453d82010f8a29fc24b876d05424f4a3e2c3b3085e43c22d8c355089e0ebc1d985b1303a229c3e2968705420abc1d883b506aa1f1443e8213146259442518aad27d617c40138857037a0b9c1b7485787660ebc83788a68f8b113c47f858311ce267a2d8c35510ae230c15882b30f8a15ac2d8887a8f8b1c7ca5b835507b624a43a7878b0f8916c642b88c30562) (q (ReplayFast.packedGroup 6 0xe9426d85fb09462ac44a787830a8d17ee1d783b52152441c2688f128b630ed451b8a39146628d4251856b220d15261d983af2c51151e0a385438252563226fc33f0f060e9426d930f269e04a4c4844a7880a404a1aac2830f510cfe2538165003a005c19f809506aa249403e84dc894f230c01189570a66129c560435594820cfe26d8185004614bc56080230a6a0d5419f83a509b60ecc5008aa51526255c0a7878729fe3d7c2bc856313262b44ae58ab489bb136c2a183a500460ebc1d887a90df2384a253c3a509b65bd21edc577238d0cfe011834b067d0eee1d283b120490cfe1ed895707620ed49f58aa5028e08dc01186d1074a136c00e8017124a0cfc039809502f6084c3e3978315810cfe1ed895707620ed49f58aa5028e0e9401183af07762b043c39311067e29021ddc3db12ae230c1d883b527d60e940118027075e005c2978a4115260eec03e97471c1e629c26581351de911e670883fd1c2d10861ff840b20550f6e1ed842101262902210c3db0046122c1a683b1074a136c1d7842104f640a2210c3a5075e0ed40c9983915250f6e0119273069a0ec41da93eb09b617c401383b30a8614d452083bb2e8e4bdc17443bb874a0ebc1d883b5204e40641ff8e14874b008c26d83af07620eec0c283db0a660e94560823f13a624949ff886d2de245dc2188073066a11e450043a589b61e14210823f2bba21b444b84a7125a0e9435244a78842136c1dd823f2bba21b444b91772de21e141ed8023075e0ec41d983a50d4a1a2c34884a7093e034c0798073066a268c23cc48b04e609e423c43a5874a0eec31684db084208fcb7883af076209dc139847985f21bba1d2c02307b6122c26d8421047e5bc41bc95dd074a0cd44d1890311b21ef41bd89e4884311e426d818500460f6c29992ff151e0ed4c288aa10f0a273c490941f112a2244210885523d62ac490f8263091627f4243c6c90f4511e61dd83af076218b43d484db030a008c1ed853304ee122c19a89fc8843227440f8893113e136c0c2802307b614cc56083b3076a4bdc51297c7131e6254ae585610b2a2b2452f837f2da10f6e1dd83f9003a005c04a83bb075e0ec4b5443d98b3240321ddc34107b224ec01188c30a6628ec51a84db121608f4b7883b530a228dc1dd838914950eee26d890b047a5bc41bc87870b6e0ed41ed8a39317a45c41dd43db921608f446e83a52a5228344d687bd14810f6601183d90a6a5ba21ecc0230c960ebc1d8842506820f644a98073068223dc4ab82c5847a136c1d883b30f065dec43682c522ee2514adf80f287b3008c32583af076214bc21043bba4d625c21aad8ab00450cfe325842482ef1a440bb42c581b64c1a15cc40b1f950ade8bc843084271e34297928282ef098c161414d835e529201ac6d1065d008e1ed8023068e0ed41d9821325ee0b14011803504720f6c3bf817709b60adc4c289f9029a530215bc213058a0ae41aa8393067e295c2cf82b6867f084c15c8d47004605940bb84db0be2009c00b83b1076a04e4173967d31b1084e011803504720f6c15c83550426136c50c8a110776633c51085630fda21ac3e3958b00460d1c1ed42c587b600d43bf802305720d5410984db058a2864508924d319e21ac510885507763d7c19f983310a50eee0118213028a051c42942c5876a0ecc97b83db00460d1c16283db00460d1c01a84db150e15a4a7f42c587b600d43bf802302ca05dc26d83af07620ed4926886b114a3d7c9a6813f00e6150c29f853b09ee1aeca0c86ec806b05dc4908023046a62ec1ed9365151e1e041a3962680470ae401184870572008cc678177006a053454389850ad22a3a0a6c14d0ac615ec4c5414d931e15bc55840358572008cc6783d902ee0f6c01a814d07760b140bb892107b6136c23c83332f5111e61ed8027075e005c1da813b068660e21ddc4db0efe1fb4926823d11f505360bb83db09b62a1c4c29599151d00d60bb83db09b600d44c295cf151d00d61dd803509460f6c0bb82b90046633c558877f0d8221ac45284db0dca18b4109893907b20ebc1d8814c87770f641098479314a24d41dd8a8288f305dc1ec82c50be2009c2ef85ed0bce005c1d883b508f10eee1ec98a51232261c0d7812b02ee0f64162823d10d21f3c01182b9075e0ecc0ee80b50d0e11f201ac3d902ee17c401385df0bda179c00b83b1076a00d416283bb08f3252c09a93eb11ee08f44a384db08f20ccc8e1895688f30ebc1da8c5d30710eee1ec803510d662944c38a83109a136cb0c42c592a66294550403590ce216c43588a5109a215415c8023319e0f641fc817706aa0f6c26d83a50d82137401a8a8f11d2263c558923b270219543ab87110dca135426986110bf600f4911403587b61b0401a821312720f6c3bf886b114a0f6426d83af07621b94316814d812610920a5c0332b0d00d6433885b09b621ac42a83db0d82137c10a85490e22151c32a877f09ba22941ec83f906aa0e943728611006a238c0a585fb241a0eea0a5c3af076a42da01ac4db07b61b0443588a50efe215426e86e50c22219c42d84df042a1524388875f0a8e195410c91eb109a0d541d284d509a600f42fd83bf10461f74126824f058a235a011c3d902ee0d5410983db09b6009c00e8023074a0ebc00b83b3076a284452b88df14be239c49f92f7094a) (ReplayFast.packedGroup 6 0x954afd881504ae06a41b7880b12c627fc51388ed12cb0dfc4a549639036225c40e87bf0fae094c12b96f7126a4ca24afc80b0d221c3c1b0942d051e1cdc33986a892af0964129914a92a720548f5881d01b208ec90f831504352546121859b129d24c61b0893106c5253e3c685c292971f5c12c82530492095412b82c91f6a3ce47c58fe906c238241478265296600c4bdb87de928f096412a834b20cd251640e8845268124fe01c944a9277096412a825706e20dbc3b595e6927319b415d49358cda02d415d4931851e1aa2497d69d0575178612c82552bf617cc2f085ef0bd249448338950925b055cbd949298a222a421acc6a500e618b4144431386ae0c461ac83110626465a492c37925cd24862bb8912923b15e448949198a2257ba487c23b0749242e06d9786920f3cec7a082f11dc5240e98a857b152123f6482837d11f123ee98a8579152123de12c82572ae923a647b8aaf11d2263247bc8f71312158c4c048f78ad215ec54248e98ade2a2a0c2c23b0f0a0612473c23b2df52396afd853c91c7166c8ae48df88360a2246ec52f2825236612196cb0b2225aa217c70f0ae210bc97048c3918625ec4ce867711af08ec55448c3817e610c9848a7c90fb0dfc68b4853a44a45ba3ebc7d710a6259443e92d5139521f643e91c70fae214c4b2839516c226bc4dd85770ad6272c4e2878b24d1214e429812b1375214e1c3823113a21e1443e839f1032200c3eb885d134a214c182485d84b2095c1c8925490a70e1c11889d10f0a21f41cf881d0fa61f5c12c825524c60b242b089a110ba272c3c588530ed60cc409f821f02aa170449884f92c59217612c82552bf627042b08387046227443c2887d073e20643e387d70afe19544d789310d0e0554923833090a70e1c11889d10f0a21f41cf881d0fa6498c42985610fae1e2c158874a90a715843eb87530d0e26bc42c8573139627143c5871d0e9d1f5e4e889df10a62594118838b10ba207440d87d3112e235c4e283b3134a0e5c46c87d71186272a46cc11b1065235e118885d102e227c43dc38b10f5230e1c582310f0a06b493181db0b1215d405a89af138a60a4a99866d2f2a26d2429c85310fb09541a08343066a24c44eb848b1341214e4ef89d110a60abc43e8817113e277c42d89a506fe274447e88d71396230c95948d78e1e0dfc3c28025002a090c4dd93db0e6e48544e286770ac206fc4d7820501d604e2461c579137521f64ef885b134a0dfca6b89d090a7216c4d2837f29ae214c42d89a50e1e0dfc3c28817113e1cda43dc575211121761c4825904aa480c9ec8333066a24c492889a090b7096412b838f1ff121662bf931490af1a1c067982890a7094c12b866d0cee0aec06789ae9083610418d483384b2094c416cef31e990ece0e483b28faf0e2c2c0823314de5e8ca9389a5138a06a41d947a38f025e1a39fc2390a2616da39ec73f0eae1cf215bc2b727fd1c4616d83768df3138c96646758d1e0e9232ac50729ed185e0fe80a725d117ee6ab8c290aea352a2f8d2cd30e24b722f6c393040d179e30985fd0c710f063b787690df504b601e80fd025a0f022efd24b2e7e635a2d8c77b29a60e722afc2af040d1296b3b83d9894a0f641fd8e388a93034497480412835150e1c48c3e89bf16048e344dd853e0dda26dd10d0d5a3ff202fc61700bd129671583d98806102484943bb899a130485b43b58ade161c2bd8dbc8767096412b872906ed0ec62af85590e3a16aa07ac017044e038c07281a501ea06821d7c389070e312a1d2c78529bd0cfe3028688858b0b1470d840520bd0b161ff83fd1c45061697696fa804f01f4bc34023846e1f24aa1401d8a660f6200bc2c507f2136c0c283a5004e0ebc1da802309ba55a419f8f1b002e066cb904017803a005c04a433f858a136c0c2802309ba0cfc1d289470336410a19fc2c507f2136c0c2801d002e0594011809509b9008e1d28023075e0ec403987a90df25ab41dd42c589b606140118027002e150c25284df076614d409c82c5067e151c541433f858a005c26d81850046150c25284df076614d401381390a5e051c19f8a8f0a8f04a478d433f858a136c2528561067e151c94095da858b136c0c280230a86129426f83b30a6a14bc19f83af0762254c2a4842500e60b122a3c4db030a150c25284df07660e941d783b127d215249ad43b38be2009c1da83b325ee0ba42a08561067e0e9401184db146e62f42a38a3b2bb621ac404965b1ca627a22a3c33f0046009c00b8533318a163409c893b146a292cc0e8a33025219dc79544df8a86136c0c28023004e005c1da84df0a5e14cc51b8a39146a04e42a3893a89bf150c26d81850046009c00b83b509be2a845588a3b0a6a2a3c09c89530a8f04a42518f1289bf150c26d8185067e008c1d783b10a8e14d42a4842500e6137c162c2c511ed152632580228a8f28dc51c8a350a72128c1d28023076a0d3c81c44a58a86151c252454389b6061419f83a500460ec41da93eb0a52627cc2889e9146a28ec49d81450f06150a2a3c3b5076652dcc4a92f7072e308483f44a589b6061401185f1004e177c2f685e7002e15242d8852f0a6a04e42528aa11506252c54e856302523c52252c017004e136c0c280230a6a04e429783a5075e0ec42a38a8f128e2a1c25284df207a01ccb944547867e))) (q (ReplayFast.packedGroup 6 0x7600e825904ae040492a88fc803b0e1c080807f0f1600740ec80fa803b096412a801d2bf61f5c1c3822f01b2040403f878b04ae49540d781e10d221e1495d8819103a2054452821b027e0ca419883330d761b4443a87171456286c0a3967b126e4a8450541e18fae036412c825503c2345c1cd87810666419c56541e184b20954afd8aa3103a086c09f814706520d244aa401d870e096412b810124aa00740f081d9144e27fc56587170f020cf43618d1705922d32147c963257507861c3822f00fe0374080878b01f72acc38e858f0e9d00761c3810104b2095c92a8025002a007433680fb144e27fc548813b059204ac77640fba5ca1f5a00ec07f020203ec0f0801d156507861c381d9845e037606e92ba803b07640d6822f003a27fc9c48a9083b3040403f80fb04b2095c92a8a27143e06bc00e40fb8f164cb206ec8010fad007611783870fae4aec40e801d01b2086c07d80dc803b01fc080825304ae007449740dd8fae1a441178387257620548f5921f01b20b0440f878504b2095c08092550e5a094c124893712662344147895304ce0c444608f391fd60374389830e81f701fc12b810104a605140a389f50a4a0aecc2a969c81bb1f5c1298257089e4cacb4e893880ff01fc12c82570202495406e80df86f625b206ec38700ff078416a807f12d21e1c08087d704a6095c42c89eb0d0e0aec05a92eb120101fe16a823f03b2096412b810124aa01fc4b683570fae037415e878704b2095c080925504a621645078687057602d4973890481bb096412b810124aa1f5c95b8859057e2074507821701b2037c06e87d301f50d5e12c8257020249543eb8691144d01fe12c825500fe0b247c542bfa56e47b4161407f83b21f5c146828f05aa08fc080872d04b2094c12482bf057a099c1ab8f390f0e4adc40a807f0f3206b41ad844f0d0e235443a8feb0d8e0c3e30091a080ff4adc40e825904a63ce43eb8265047e0404124821b028a05241878fdd119e19b434382b31d120a1414180371fd238242fe94b300fe1f7c3ff88e10f21233e12c82531e723fac3008257057602d43c382831c124b9c03f43578fae0af415f83570f0e0c4216ac98d05aa1f5c48f8abf01b2509a2f0c02f0e090b56080825304ae02d415d868714ba02fc48f41e18bc2247c2f0898d03c2297412c82570202495451181d90fae095405f969d1d020afc55f89632f8d078612c82550462095c0809255144606b43eb82530d0e0aec05a891f01b2078440e8d1707361e04199906715850786080825904aa1f4c10d81e1027e0b522f0c25904ae040492a82530bc206a43cc8687057602d495b881d0f7e233c4b688f9036a4d844c492c712f5233e0d4825904ae040492a81ad035e241450f9361258e284a3ccc25904ae040492a8799141e06b44ba47998f0e085c3cc92e7262a02fc23189568fff1e1c97380bf12ad1e663cc81ad11f11e6612c82570202495448240fb84aa094c79682591f160404396824904ae113c34382bb1f2a02d4329860103b6233c33d80fb0076222c3cc45e182021ffc33686871296251c12c82552bf6255c91e88590bc20d248b24957847e255c3eb494b82021ffc343866d0fae08fc4a589578fb226424a5c7d70afe4b9453047ff8202094c12b82bb016a1ffc49ac5610ea51ffe3ff92b311f11ffe11981e10f9e205c95b47d98d22376216ac3310ac24d220ecc1d905aa26343eb891f157e48248f697c685ab07643eb825304ae08fc16a88f91322036434892090ffe47ac3df889101e224d4b7b42d582021f5c12c825504ae0df40d68f851f6a4adc40a91eb10160d8c3af87170e2a1c4c16080d901be0374467891b05aa21647db890d061a1a1c2c9890126920caa0ecc25904ae040492a87d712da288c119890501b2289c34892090ffe258c43787bf256e4a1c0ec80f085ab095c1298f3304b23ed412a8f8504920a141418fbf1bf6184c2fe80310fb2175c3cd918f05aa4eea49dc81d073504063eb895706660404567892b0d221e1411d894a8203255c0808231047608dc47c88f310b60d241a789051202083c49341018ef6255c199825904ae0e8c08087070ebe1c3c1b88a2712c62412080c77b12ae0ccc1d1881502020d241a783891276259c4b29503124d259e3eb825504ae3f0415f8f9692cb20543bd89632a062b2a49dc8150ef61f5c49d89ff10031a444b141018ef6255c19983a3102a1f5c080893b10021a44199894b92c60e8a400c955100227fa49dc7d704b2095449189010d2257ec49d8947122e2414b1b892682031dec4ab83330746040440e896712ca23cc4678815101620743e98957050a0a0c1c4894b120a0ecc42d891b11f225ae2ba93b692cb0e8c4b187d701b20e8c40e896512a9259e3eb86911246255406c8965828a086a080c8151016255c14282830fae096412b81a906de04043488a27124623b44aa837f1002252c4ff480184b20954afd894715462b2c28696c28203096412b81a906de085c40b889f102a47ac3bd8957050a0a0c3eb82c3058221d430a896512ce1b2436086c50712040416c83571c124eeca56896a85b3278c4a38a2a820309641298ded1e724eec400835702020b624b5c77b006209741c486010e6d259e48b89631545259640a825904ae06a41b7880b04aa57ec4b388cf120a2594480496784b2) (q (ReplayFast.packedGroup 6 0x247c47494e4910f23e44a389010632248c129825505121c0403984f9003a0de419a878529ae543440e88f310de14cc929891e8633248c00e837906660a0ca6b8819103a205c40488a50fa6227c18c8927128e0d3c48088f3110e24141d9885d071e246c49588f9111306bc4b5488791e6096401280150592244c3e5c1392b5d0c663c283330fae00743e5834912021b0c443892b07222414164831904ca096412986e71e7e383431a88b0910f0074107890507660e3c48d887b11f11f2e36e801d04b2095447983512bf6245c360850d0d4e1c5c50588f88cf757ec1a845ef886a11fa188c0d913c501fe33b972c804300741bc87d700421a4403f8783118617bc06c823d1b2a509c98a96f3256e0afc231881d102a206c3df91eb112e10c4904894b005a016432985f90c26103433d8887111a22243f991830f5a1edc44094470ba6020ca258639035a0c443e545ef918624ac488807f0fae0084348801d06f24c5495b823f1bb2207440a881b108a47ac44b93412676252c22b85f90bde23e42b4945923724662461c07f003a0de4461891d26291ece3398691047a272c06c8783103a205443787bf23d65dec2da80f301e24824161872f005a103404c86130f6621d2461c7d700421a4403f823d139603643c1801d06f24c9c6ca9427262a5bcc95b82bf0ce61cbc40e8815103621d43df91eb112e18542189209129600b420680990f671b7c3d9407f8fae0084348801d06f2092403f890d01b228344618a7311d62b1c3c28d95284e08ec68b8b630cee19bc40e88150f7e21148f58431256254c490482c3139e00b402c809b11b2030c508821a918728343eb890d01b2008403f8691003a0de4470897b11861e146ca94270476345c5b18975103a20543df884523d610c4958953124120b0c42f89cf005a23642c6948d043606d44c448e1941a0084486807f003a0e3c50488e10fae0364348801d06f229f453487851b2a509c68b845b128923863bb87d701b21a4400e837904923654a138d170cee19cc337881d102a283c52688e10f7e21148f5880b0e1e10c49589209058621d401680590136030c4988a11af6e1ec2506c07f003a2844506839512f5284600e8395131928363eb890d01b2008403f8691003a0de42f787851b2a509c68b866d016a207442292b1085a116c4ba859908fd243603f8021003a23e4488891f121a282e1ca892a921b1ddc3eb86911416207440d8845112e4d04b7b842d0cda19dc486859b019e11fa505c01d06f2096412a839d27b20ccc19a88f324a22402481c50d0d820d14acd48fb8c725104041407f839a01fa46cc145028e18ea217c3b310ba2aea010c021085e264455f85ef159e00741bc88fa8bdf0e5400e442f80422afc00e837912050086010807f80fe096412995f4804317bc010801d072a2824224838f124629dc5308a27159e21f440e881311b210bc5594a0984b20094129801501d604e4afa4a05930a067a322c06d2aad18fe322863f0be9280605f91d693fb1ddc1a18737263e535a4fcc1c90e52505c25e8372921f0d0c48745ed837a17b24fac217043221024f9c2412466080a4f7c2e9229527b6b6f93a293d3039401449e5843205ea4f1c23d251513be277939d0da60b9a4f0c22100c2479a4efc71d0e991a4e349969493b71ddc33b93b493af1dbc3b486fc93a704a41a08501028e578c1cd49d189f65bca4e7c0f301e2016c016809b0106538c06149cb8afa62124e3c23500fa4a64ad647eb872a082a31ec04f286918ee3f596d28b8f18f42e3863a805f00bca4e49c58c425d824e1c3432c8a50ba00bc0173059270600b97c0937f005cb5a49bb802e5db24dbc0172fad071e00b81c6936b005cc0949b3802e4d5a4d7c0172eed26b600b979a934f005c97e49a5802e5c424d1c0172551268600b9358933f005c839499b802e4c724c9c01726e91d5600b8754931f005c8fe498b802e477a4c3c01722e9261600b917282bf005c0af4029802e00a22fac0170be925f61228e9692f30e2cadc931f0e79210640c88151012202c420496d803a21741ca896c92e3009400a813892df0e3c099413d827a0e5a4b3c5790e71259609d81a292c708dcb9e40dd81ba11f24abc23b074521f63bd887c8e771dec39d494b8d22560249cc37930ed24de11c983c92671df4b3d492f847e470a0a4c1492f092486294978a8d4f1e0435342df8be60b7a388c1c10e2123f63c396ba89db1894276454f8d66153a46ac5312325234638e961a919f180cc1148c5847e6032460c5252c71215e2359184896f14ccbc941c3838612da221c695088512ae2fe84aa90671dec462480d8466496a400c5752c191ffe19c959e8d4f0d1c406422d845a1a9a0f2c23703c91e661a195a485bf1b5416f47178ef6529a1abc3452c7d0c3e1a2959c85ab1614b9b41e181ca5a6a0ecc2312c99040619d942881bb120c2ca844c803b078416a801d121a076448f89212629007600e810101ba0b5453092d503c22afc98a85771521037611d81e101b90b5600e885702010a3e8f5921e83c30dec12c8257020249543eb8905144e08ec34889632df60d0c19a82d883b3007496a810081f70d1c28f96f481bf1a441d2401d803a23e406f87d713221a4411d828e81bf096412b810124aa007406f407f804a005409d401d803a009400a813b1065) (ReplayFast.packedGroup 6 0x1aa446d8a0706b227ac2f789f7036a086c02e895e8d530c5416486a88bdf16542f746a984b23ff2217c01d06f20e543c489692746262438e85cb0e9626044ba858f07b6263216cc2cd003a0de4a6b8815101620743e9816f04760d4c15882d3039a0b641cb8789085e27ac2e589f7277e27c2217c1ad003a0de416493a306c21c1c3a585610fee294c2c98a84862b0074158807b059a05bc1bc8315072225b43c482d929ae283c2178a1f0b971c74ad4442f903a1f4c117801d06f24efc50b43158fae1a4403d82d3059a05bc06c801d06f2096412b8315140e28bc11d878529ae216c217881d102a26740d78953043621d40a2814f0e0e25845558377069e14b4bbc920a862b1f5c166816f003a0de43bb8315072e535c0e6881b112e172c1acc7770cee50c218ac07b05a60b340b78021090a096412b83b310b60d6418a81a906ee1c1c3bb87d70d2200741bc85f3004a535c40a88750d921aa44c48a9b264e2abc25f88c08d531ddc3eb8691003a0de40d792070b971f5c9e0869101b200741bc92eb1b2a5e1c016948c86b300741bc87d713ee25a4a6b93c105b22074432881325950c5642d83b300f60b340b787d70d2200741bc94d712a600741bc94d7102a207411d87770fae1a4406c821b10ea05140a7870d153625344c486cf0a5a0d3c9939415155d01ee16982cd001605bc00e83790fae2b2c501869100f60c5451583b3156e21743c294d715a620544a991b4862b01ec169800b14062b2c166816f00420b243eb8691003a0de415882af0f0a535caa788151082202c18a93a3285a2adc5698395132e0b6453284350b2611fa16cc785003a0de43eb80bf25d501ee3eb800b15961a441698a0311de0b340b780d9004200741bc821503520d643c294d72782553c40c88151036099c40488970b962a9c16c8a2b059206b418d89970d761b1c1ca938315a6290ca0f92eb1b2a5e1c9f1867700f617463d8944a8b97096412b86c910ea596c383837714550d665018351101e28ac16cc3b310b62adc0d7899685a70b3400587d702de03640108485003a0de412c82552bf6251c1698acb154e1a4411d878529ae4f0440e881505b2086c1ad88750d7652f44ad89d315290b6612a82592bf6251c553813f028e0ca41a4895a85a70c2c00e83790fae251c16c8acb0766216c42e94d727822adc4cb8ad3103a15d40d7935d0e1a204c9af42cd8016096412a8333059a419c928834112b50b3616687d70d220ccc0b7801d06f2094c12a823b0f0a4aec40e881b0f7e225c1ac8430859b0cd44ff42498d9e1bfa005c3430fae05bc06c8021003a410c141828505620abc40888530d221df40058e4f049244d435295830d5109263be87d70d220964124825504ae18cc31a862f05a61b7c7eb8ed1226e40047d680590599002e3eb869101b200741bc954f0f46243c2e885cb0016094c31a88871ee51aa63be87d70d2203643fd86a90dce18cc3178e4f05a71d8c02c82d28ec71f5c12c82530492095412b8f891f1a3cc47d882c30ca652cc3fe87df2b8e1d8a169c25904a6092412b88871e7e39fc7c18f37059b00b404c865305a6174c16582cd234d0b4e3f7918f0f360b4c2eb4887a96600c43ef87e50fc2460c3d688810ba60c2c47d46a984b2094c12a82570dbe3f6c89f8e65200a3e043548fae8ff71df43eb80d904b2094c12b86350ff63f6c89f8e65200a3e0435486e690a71f5c06c801d06f223b43c08d171032229442988870dce223451e840d0f4522364468aa309fe2a42446d77f12522afa443c25904aa1b0c36089ff2bf62a8a429c25904a6095412b8fd71cb644dc8008fad1ef21ba4354c6010ca601643544811803a0de412c825509f220443c08d172f52206455188a52bf61f144ff481189f21f5c348877d1022429c37548118c6a20443be84f90dba00741bc825904aa08eca6b892f2f5220643e388a50dd21f1435d885306a257ec1988949027e562a429c34913ce14c44fd48118efa13e400e837904b20954a6b97a910322a0445295fb0f8a27c219bc1472a210c6612b8fbc82df096412a831902de249c19b89012bf60cac92889170d7623cc2868345110e238219bc3371236248c0b789270efa1f5c348801d06f20ce436193f3120a00741bc885b10ba23e4495870d0aea16c219bc16f124e0c6412c825507662414408831902de249c1d9890510a613e412c825511e60cdc1a2890111c20cac35d8887803a0e5438b892a90a7096412a885311e60cdc1a289012bf6245c286904a90a7096412a8811a4a2240419c82bc82df0c640128015128e24040b783b3120a0cdc40898db0e020a1c0d1813b034600742f98025048207fc8f38852866f0b2412c88f3066e3f8a408c01d06f222320b7c319003a0de448d888702de2044446c5330a5a247c48989d1122d20464798319110e251c480885b120a0cdc407c259057b0b247f1416f928e240400e83790fae096412b98db0e0223dc3258287120a242416493a3036a203c4088855101222344798337028a5a0c7038fb31fc20af40b7821a911b09048f38913122e13f424348879236251c48083191246221c31682871186238444698db11b1238647c8025002a23cc09981211df1236600e837904b2095c90581a306ee046c4f689049187251c4808025002a0cdc4798965111b23e43eb86910a66)))) (q (q (ReplayFast.packedGroup 6 0xdf46824ac9815a0a6a562c5ad27ba2b12561c57715852b1e2d68d43120b143c28d8904958b57cc561c5790af630fa44dc779113616d2560ce49215a102c88b4a95952a140c28e8bc0952b2a545d74abf8d9e316a36bc6d70ee12af611b8abb871251fa55cd5d105c52ade1b482e4956b02bc2234a71837e1dc40de8a70956741f474c846120b12ac63c0839c955f0f142124aad938a299a555c04f2cd1274e11b89d295531dec39b931f27b1071e0e385588167088c059898683830dd40e089e306e12a9e2c08c24954b5bcc6b54aa38fce35ec6b5856f18711f9ec3687e695433d8c73c4a9d9d5e40f24b6c0492ad917ee2fd896d2cea30ba2b1c56318a12a6e036815707ed2a668478d6e952f3d747b584031be52a562838d229527016c02c8f9080bf0ea402f4a919d2a116c82b49df8b46277c2d54a8fa01e3a2c23090089517349c6968c230b022a1e98a8d26950b5ebc1384a83adea349a4fdc9fb1e35091e36c927082db05b41234723809e51121f2d56f07ca4f3a31fc7270e4618fa540cb912d3e332a53fc12902562db253ec603208e3e0a525c3770e46292a53dc76f0ed21bfa53cc7230e4e005a53bc72306ed19ae3b5866a8cb33f6c32c91028cd719ac36c4a75821e278a539c72923ed29c632d872a94db10e424d4a6babee61945ec4a69b0a620e2533c64507e9299600f80e694c71b0cb234a61809a45f41d84a3d8e8628f252fc76b06d20cb252ec52b3005296652c8dd108163ad252dc3f51c5d29667518ead080a373a129c20d04a5295e26889288daf4d1436b85f4930326047bc4a4f8816101484d4a4d96aa2d4c58f820f1651292e39385f4948b4f9c89b416d9cd637240b68dd4948714e43c48f4e9483132c76541118222489251ec7470ee1091e7358dcc83f307e42dd8246947709041024a3997b20cec6764a37a09e13448114a35938a0fca36cc6d90daa17d2332c6650ee128ce28c959a9463418449b43fd9d663a9c1fe8ec2945f14640948178945b1a3c9f94a2b8de61bdc3b84a298152039a513c24104052896512905f08024152512c3fb080e41a21ffce63213238d41fe8e3e857337bc1ff82b91bfd0ffe1fe83ff1c05285e0c1818f04510b161628a1720a9288e3f891da94431b4437e43b18762168a50fc229130e37da50ec7890e99286e3b587650df928660fb81ed0451285e834840b1c3928568328e1f07fe4162509c9ad131d28463918372832f061c0cb8228941f26cc1144a0d821600a2505ca0b025204ac56b4a0b95ca048457c4a0993161d2a503c9852319280e58e833d167927fe0e3855a93f70bf47b949f7806a0cbc30d864c93e31ccc89049ed8ca219e20f1c65103c527ae05780ab228d279e1b3836b0575278e99e82e6933b092c126824f1e5e0a747c3499785e63ffa4c8c50b1b692636332844c931326dc2ae49819e460bdc800497b92ea0bf41778eee92eb3bd417b8fde92db16042b38c2692b70704014418b809205fc0c580a512b603440f391b092d702bc225446f8c0a11ba4b4d7452c1d259628e96f492c30884982472582aa08a221fc43f0e4a5f6c24f495f8a2604a41a08787070e58c24adc00b014a01244cd80d08b831e2c2c785c092ab1e2c2cc85c092a7161c85d494d848a055cb604949a4a2508c25e4947803e04e24a2c1e7045124c6279921302b604e2495c6cf0a5a1bfa494cf271e3e131c7854927815a08a2491c231068256d248fc34f0345247622484470cca156a48dc6cf0a521c0a0b8c91b123a05c40b58edc923b37ac0b68dde92373b946fa491784620df4bf09262922708c41c3979d03b12446120955b0341243632283f292131e3429297c8920b140c6cf47e18fc22204a474901ae3223ee27d8513176523e632185f491ef033c2d048f383fe4e1a477c4612df123b6261840930d123ae085957091d3003c9c748e1866a2b6a46dc0430126542246cc0430275230e30e83f6917f40c43ef488d808604ca26ec4dd072d21966ab885b17752176b4c8c2e90b7141c28e8d48805f01640174853a78e0e6a419c0570e0920462848d9a866f08dc19b47fd847e141436089c28ff71fec3fe8d7a901f47d45e085131acd1ff66c2856d1ad51fee3fd85790ac635fa3fdcd710ace35a23f3c7e70af65c223f3cc370ac630ca3e5c51124991ece25f87190e9d1d8e3c5871f13891aee17483308d530f3c1e6800f0bb20fca2f7c59b2825173e2c387388b8f033c10544ef868a5b62217c8bd102622e442a88be8767143c28b8bc4863319f434189ac862b0d0c169c677106507963bd8589017e0792166c2cd1716147c65942cd8a22144c5ca42bd8b9e50fa129c4ef02b613c20b7c20d25ed01ee40d88970eee1a4499394310f661a9202ec70706ed00961fa87a8804315f498a400b82de017418a8991045e0b4c4ff807b059a002c0108485003a0de412c839b103220744018813004a0c6415e8a27076621745598acf29464b2c05f8864804b264400e837904b20094129801505060a141a789550266048441a954900fa171c44287e729660c2218ac2d300ba27fc03d82cd003a09640128015071e289c164880f069e25543e58a9085b34fc4aff405d8f0a0c541a9801d0fae0abc158869100f60b4c166816f01b200841bc823b29ae4f04aa7881d102a205c40d880b113e225c16c842f072e) (q (ReplayFast.packedGroup 6 0x42161c38c44a1071c7cbd650819ada24bc5a0507d841206ec4cd5071a0e25ac2839c20b21be53e253ad16b14ea067a408c8111a8541c6a6288c8a007400c846506fa98a4eca4cbc2f3132e131c7f8506dadf24162834c4c71ee9418605f80eea0bf239c05f9846a0af0b94b2097ac9f0b3e14624504b9086412c2d450039efa0bcc8015055a116400680082f31ef125ae3b5876f0dad197e32f896aa09b57441734811920a2042825d4c505d1412669c8d21238a3092777c44f305e168c22c4e35a0fe5afc7b94a8b9dde2a2a6edd2b5252d07de0fb81ed2c39091e2ec85e30bca53e41234dcf9bb638d42318dcea01f403c4f94e7583fe491a677c343066a33ba520ce7514823ac2823c22515594116a658458a06b0d0c695503386863552818cc0d067a30b2817d2272ab217d2815c34316c9129e99f8e8b094d40a60548a16a04f0914bab501f93161d32679c33519e524363228229121a038c014501d8c8a08a4054802899ef0cd41a18cf6a033261403850158db24b72809cd21166a34ac7018d22a01f032c062898524593cbe2bd94fe924f02a449344a7a67e3cba066c0cd018e261223cc10b2a890d9e1b383288843129c21084788997442c2658f18a01b38642049022a00b5bcc5cf4fff8036039cae84f398d9a3ce27fad22530713fae1f083e90a713fa63bd97fe8ccf0db43334ef9afe21682718d05920da114c83e4e0f88c238c25dcc343177128de51b8ef8894f407c2538e0e9fcf02ac2254fe592ae4ae499440b3844e02ca7f1c0ab045131461a08c509fc34f4ca62821089cb1394b6d4fb58b5622ba628c34317d522864508fb508ba3142450d021209a114481a46e591421b927efcbed0a362fca7eecbe517da14145f94fcb977a4bec5c34a9995325c04289851117913f068d796249f7f52b42e94fb7819603144d34fb5a03a115c80a4fb3814a03427d8d04520952ece6198bbf1ade341c0908bb29f2b1abc25c4f919c1a0bbc6fc4c1998325b942888c1e9d170a5c2fa490192023a2a6eacdd5202d3e3622d902e9f170ba441646678cce1caa7c2c50d18813dc6027956c9e3f3c7c8254f658af64c52713c40d1c4d3d8e2bd92b29ebf08849474f4f8c3a299a7a4c691057d3cfe36c832e89db0cac27683289e731b3c1fa4f378aa621e2799c56124793cbe99785f49e5b013cbb24db59b8a14346da4f2789fa2f5a791d79523c254c2790c691253d3c7ec338f78959f57441744a95959e2a5254eca9d202d3c764cf84969e2331141be8d0e9e1f5bec1d18f098f0237022b1c3b50af2158a685c37b0712342a567c3f9159d3c1e1c48daa9de30e5c77285a49d2f505c74b4eef9a5a0e2c6114eed87120e1c6174ec39d860fd2772ca73053e5fc276ecd3f0716309260cd45718313b06b6497869aff5c7c7ad44599afe3b0422c4ecd8cb60cfa16ac2d518893b2e348868f17f93b26095812916e5111633089bb07c2111249cc2f31fe120b649c882c8a870e1c2a14ec390f22712760c45f2e713ade1f084370be9381e1118e069d6b26dc2ad466b8ede19aa759d8370a753abe17496412a893a9eae8802894af001c09c4929a492295c4944ea58f1a60fa6d8cdb12ba53a8e2fe933904b9111633084449d3b352c9f54e998cc2112a74bd16f072d39e67a88f711cf1397672e8f6a9d2b1e2437e46659762048461246618cc21992748c4b330ad3a2ea908bb09d1304840bc4e81ada64362736cf2f2df23e6a735d0f108aa3b1a22ccea708b24272731d0b32df23dca2f3d51b0bcd2a5654a8d269cbb5be48554e538932125c1108227251938fe2ec94889c731d7c9904df59a762ec46438df519b1388e3c4874e83a73b340e98f20986f165c10542eb86d6522c1754acf952a2b3c5e243b3876630dc28e8d6a9b6336c4b978be89b6314046d84e1d8af615e46174e1b8ed61d9437d4e179f8e5fc4a3c4e15893a1dbc3b686b9133d312e2639126983330641bf8c4a9c23267c24e4e098db2269a421c5eb10852086410919528b1381e10f82028d77055435d4e0389fe3a422e7c38d0b9d10be2b6842e825b132c09649678ef2259a07ac22101e90536118814c9beb08dc6fa49b5803a26d26f7c2371bdd30862bf8c20945f0d145174ab78c02602a4edc57113b51f163c087c4935f26bcbbe47cb8d6a2ada390c04b2b5510fe34a843e8c2f1dfc3e5447188e2185a276c06d09d9070e39081c29bff153423485db0896007c2ee84be9bf7024404585d5801600a2134c22f28c509361268268895317542544df58d225ef26f7c4ff2f011f361c087cc9bdb0904baf49a184b226826f3c58318ad37965628c211889378617f8ef89447113c5114dd5ae4a41026e8c241248a281a4fdc9fb208537360d693b69af70e246bd48fb8a1e23ea6e4c32d2c66261a6cfc01d1336289a6bfd0eb1d8211548564a578992295c85b4d7b870e315a6a5c6b72b9a2322674c7752fed269eb1989a697b70d0c1a08bda97730d045dc4cdd866a337262ecc5b068633a4aeb8c3c98b70d0c6c14b9f86820cd45cf4b99866a0d045cc4c5188a640ca61bc3b3177d309e2828d6a902320446d44c218b0a16246d54bb38f02245a5a6d36302f92c7e7788efd1e920bdc7f34ad59b560dfc6874ad39e1e2602568c7750dcd2b3e2858d74959b2dec61485171889057e0af84f29597) (ReplayFast.packedGroup 6 0x539a17ac2f51e3519ee33d853a800b00142e94203844a08841014f4b8156520a715c9470272261c0858330959759cc5658407081a38aa565d0af0812392a42ec85d07162b2a794cd5b071630aa765c68f0d223b2c1c58ca8975b0dec1c48bac9e1741ec70f8f47266e4192750c7810ef21e0c6e349e981c627a260ac37b1829395e88f90b30816393a6d9ce3529f2123a476c3871845155e3b3855691cb23941a847418a2a13f46d9444585060ac415182ad088a1d0414288ed2ce51d06222828305620a8c1568275050a1d04476ce5711d939ae776905c91db42cc7278f7311da443272bd071091d390e2a79047155a1544b7e4df58b563fdc5504dd3a20e3fe2222c2b1055a0a8c222848f1c6a441c9c34bb38d32067a261d8590986115487c4aa1832a289a538c1c305c51ece0c082288e8b41d4750448fad1a41fa222c445091e0a0c15882a3050a1d1413a834b069224e45f196728e8b1114247828305460ab4158827506960d2449c8be30e8344d47d68e5b217e3de43098059119e221a34cc1f503d608a2222c34b088916761c48d2c888b123c22283490a79111636d84450e8216e432d85270a4a16ec0b0848f050a0c2c2b0828305460ab415882b30cda09d4afd907109ee1a641f583e90b3a1ecc0298e690e8a26d47a195d5075e41a412e94ad15411ece2dd801d270e251c085859b0b2207acc17890d0d12210c01585f729f20d4c68a95d51f8a09743ef87f32306483c3d98e29214a174c7cc459d85621d0415684450b3a42a234cc5b90cb616ec2b0866d1ba61a6473487451e865754834825d0fbe460c55083af0b36080c4218a70954337a479485d31dd11d166fa8d3f1762581c69e4741891e0d2c1a4853e8d331d043a289c50d31123e24786b2927357ec466d0711071123e1a583f9088a0a0c15682b1056609d41428349084a390c29185bb0b7239ac72b848f0b3606e4c3a92d510863e2a247c3f9088a0ac415182ad05660ccc4168323091e0ebc466844f20b923368258e3f20ba006cae888cd1271123e32d82ad056220b42b0801d05661a1434387410e8a2714a9e8699091e0b745d98aa1127261a417f8f0a9cd70a0c15182ad056239ac84f8df49cd7111415682b31caf4e1c2cd8591128e60bc68a49478022251a721c4250a7657ec0b083df1ba638d26facee91e5237a46bf861300b241a44434dd3a70e07d408581eb0272597c1144d15a1663dcc73596f88c37186c3a2499795f20df45944939954261a482c47b3a1da102c721444585060a8c158866d050a111472b89390f660d2c1a78e1b27a6388c2158df5189638823d9ce57088a558c3d9893905660ac472b915d22ce082c222828505060ab44cb8241025e0d24c41820905c6374c6258d149ba71a1c33f916108b2374c69049978f6624e4222828505060ccc4cb4e57888a0a1414182a3055a0ac43d989391cae0d2c1a78e1b026e388c1d7882d1c4241bc7a54e5792721ecc222828505060a8c15682b11cae1a14343867f1c6a0ccc09b818d246a00748248f872ce641c484c88109caf0ebc7108e569f0f41246e9d68d1c4124e622282b105460eec83882b1055a24e48014d159c423efa4cbd3df2ce634e469d892f166d1ece22286b3850a5fe2222c28504ea0a0c15182ad05620acc19990b50416065422286b306961bdc37991070f66090c2e147b385620a8c7fc82b322ce0ab429c899720061ecc27b8dd31896617c68a4dd389f20ac4159868724d2442c8408feb20891ece105810d0f66138c62587a91ba5265e29c8ff920063e1c8369001132e3d0a7c3d003041604343d984e30f5236446e9d85f20b91ace105819522ba07341a8853f0a7a0c2c121936b2bf6437c00396b120e604e401592d51086113c3598c4b1a2b3d0c82e46b3a00241a412e87e50f6e3e1c7e2944b1ba5111615882b3216a082c27c828504ea0a0c15182ad06660fe468a834b0dee1bcc29785290d66441c7fc842520da440c15882b30d0a1a1c3a7926921021c642228458a0db400488d899730be41b2885c01d0d0a262c3a75107a73e45ac79ac6b527a51ace105801d021a1ecca669229037e17942ee88430d66262498b91dd1e6934561fc820b032a45748b381cd06660d441858d150a46090c9b596fd21be001c09c802b25aa170c3b3833120e6210c2278f872207312c7dfd05930d23d1a7c3d00120d20974b7c87df0fca460c3db911b1d62346c6df944b1cdb174c7c34d1586160fe410584f90a7657ec0859071027234549f5801100560f7cc13976308b242047369001223641a412e8d1b1f7e36fa72bcd3f184a395c2c4905ca1eb0ac4866c2ad1c6943163c58e2ca187138c7ca50b5855a0ac4854d3871c69427e838882ca1231c74c444f4b9dba3d2a834c8cf0bfa432282ed06d1e9940067be90691eb53d2e72b8d3f184a15d469b4f358d5e48a272bcf4b30d241726dfcdbf21910eee1dd90909a37395c71b4d159e6a45ba625c38906f634521ddc3bb189642fa49cc2b1213e0ab480084cd12723d6a551c38906f6346a16ac7e705aa2a8a853cd7106fe341a84fd08b099a418a842d08506f64d44687509982ae13cc4b5c76712d5424e41c8a9e8f6749a43d95091a2664314261912a989f2a8c2b58585189d29c6b368a708ab306fc2ac508f98ae15b46275081a10235aa6f2cde52be5))) (q (ReplayFast.packedGroup 6 0x194402f51b18d9e54aa273c53b2d0214fa088c4e70221199e99e86670ee109ae309826aa347266c0d047b383d21eca679ccf719de14446794ef99a8e3be28ccc7690eda1d32260c4c1221946368c68f78a32f5be471b4a638a2a298a8cac2252cf25ec2447c601111d464e38f918f8f161d328c6d72b1eb546164e283f4a2eb471c69c4c15870e30527a8d7231ea1459630091648e8f1d1c3c74eef8b463bbc4574f4ba2d23d2cb7051738e3e28727f8c2ed1fe145c6c1b9180a00f338419e8d6e9e57336419e8d3c85ef401c7c182f71e5529f653e91f89f2709540378028904b416483d8e1f1f262094805497b92f60b9a89cd6f31aad431ea11848b0a6d3a7674e9180901b15ec40650c192d613da76cd825219217e48654e0d9bf20bcc7064ed3959650dc2524cf9866a0d0c67c4e2982ae06826fecdfd241e38a24bdd64113c5241e4bd8906956b155455a4e9f95223a7a756d0c11d5a3b6422e8ed2a1834304863845f227143062318461218104f6a0b813c9c833904868516fa59a0a228b2cf8122b717f42fc8f829c833904add8e649c8310042068e40a2a718d4bb85151881a0f228a7c2292ba202b28a0c295130944de3e3885525b253f4af04253a73a094a899d05522d60702895cdab0ae23682099c1e9026544a6158808ea07b40f48ad9016a2470e246664d198e1e346288bc23b281e03b24adc36f038a256a887c12f0ea9440ec1591aaa1f3230c2114dbf9b7e44ea509c67f1425434e827908d05f23df21f0c3e11c21423e32587009c93434c7248f6d266e445a6dec5650afa36922b5c5770ad6160c6de4fe185f2408a57acaf522293a469e58db285d71fc47f040ad815a0baa6f7c3471bdd056e0ad8e90941b096450643e58bba0f92518c51d1461287e12a8a1e93fb0e244fe49bf803a26fa554c3891551158ea638563211d43d6369922ea19b0a24a34842887c70f8c53649899312177491450b59b66539c8a550a99b6645ac8a5507d819e58921f1c3e321513d3613f8f4ca08f0264a25921b052118ae137862a9fef26cc1044fe3848626d27d2c38920213d3614084248cbf197c7f1982e9dff0d24bab4ee7a9f245ac0aa98829d7309dc13c95d89beb13e49054de19e8a5be48114db39b6624e47a682fb1dcd36ce8088de11e89023e0388d1a8113023c04480289a370ab4c3f4cf389f633ca60cd22b189236a442c8d6e960744548218af58dc6447a555c0bf265124e617e82f91dfd238e68d8e60919b02cc19446b984f2508a32dc78b25411826026956c8b8f23348c044738c8609bc144446b884a51a414441c1a1163ae47bc40718016111430482b30562070435c82430cb611ac23988e32a1e171c8b38209009e50ccb3489b3081e09d403848578a5e3dfa35cc2b1055a1ae471a46d995ea2ccc1be8b028d73111436c847308d61ae41598aaa8db31ae496d84448d73070415682b1088a196c239897d026e38d2340c75f25c5196e22282ad056218249448e34864b088482341c1888a182415882ad038246740278e3483830ac41568e350382111415682b1009e3e1c24741c1856243342228325078e070415182b10cb6042c09d8139069a441a32dc4450c12070400583250d0226b423982a3055a0ac4159865b1ff20a1483e8e1b0d7236ca32dc1c1069e04da192c1c1088a440c3048843251246dc009832506960b9a0e0c1c121e913961f08697092d0c9615882ad1059070622281c1078e1a0400586090cb6065422286090016070434083c70cb6064419282b1056613943b7876d050a41f4214953d216a1ae2272c4450c12002c0e08681078e196c0c0818d064a440c3c782ad05620acc272915d31060824aa0848e8cb70d4413a86d889cb0a8c158813b021604241b79115183241fa0e0d1030f1e0a8c15682b1088a1824b5e8689108643e40e0882d221e0b920e0c65d0f42443c0e04325a2061e3c222885705620acc23996ef0cba0c942d58df50a76139432d4325a206111423996ef10861e3c42b865d29e211cc15182b10566468c2d58ff70b42004c5138fa506a2489432d83251271443e191865aa217144427f8d74a2070ac4866868721f353bc22250ed8936126434b83f489933c6c88684c922352626a6681bf131142d60858139027606341a493a905c541f6027863d021a06440c68195233a04ec214820920fa06fc1f394cc8db31b647154a258da624c2413ca25104e416a0f9c1f303d246c2857c04303220252834c0132b91233e83488cf1eb542a64f4849c82bf542cb45815e94db00a44f48a6ca0df08842e25049a092082a7c2cf011e2e102c6f14cbd9f0a2dd2540ca81197a41bc5ca4cbd95025a7c65e416f82de0b92729d4791ca5429603480e6a13f3acc33d5019a03200a2840c75f253941d683a8b64846708cc2db4fa180b63e827d6d1351f5a174c72d507d803a41f46f6507596ce2c941078b2ea0e734241078d84a0df141428f8b8c8dd31dfc3744a65918e55b4532813aa0db14c4213504b8486166c9d447458e8a418a564c2430412437c56444c3ad12130c8315049827204241045045806600f46ef4cd799ae0df46094fc58d3223a2613cd6f184e359a7dfc0c5019600a2627c0c5019609044cd8a048fcf4b3441c946885ab1f9c62782d49f330dec63a4989a45253342f289889f17138c25e4f87832a) (q (ReplayFast.packedGroup 6 0x3761a78131025e03340de824101ba071412c914701460e3c8ae425984b203348b1838f1ba5096612081bd019a04bc0988295038b002c4c989a481bb04c409780cd037a090400581ff038a03746e998db06e608341738a250e0229ec15389e907c64f5c7a7815304b2127a153c1ff1ba604c4120800b015245049eb40a99ebe02a47f741c5826204bc06681bd0482002c24591630e4a45244f48a2904f6485c9e940dd83fe04c409780cd0482002c15389e927ae26140e281ff05ce441c53d85e50bba1ac405880dc854f002c0ff82eb054e0b9c8838a7b0bca177435880dd931e0372153cf7f1df1037610682e706da1ac4a0a8fcc819b06f400585330a5a033406e812f0262285c4f482a703fe3be417584bd25ee16843c493512052019c245897a854f002c06e812f037a285c09889e904820e3c86f875509160b84153876d2c8245ac1b942e18eca0a841ba42a7871e278c1508ff881bb03342968533037a09041c79875040e3be425e80dd05d64bdc2d0871f26a20a9c50e40dd801609041c7924530ea032c4c298830a5a06f410380cd0a663be425e853513d20b8406e83252fea1682192c1bd0f12165c38f97a7064903763b4876d0d2e124c4df8fcc819b090400580dd234a4f5c0669874a34b03741c793a481bb14d40de82410016064c0c18195025e04c450b89e9234a07f49249029124e019c14b82a301ba44b47968288a493002c1c7819527a629e450d51a584824ea2192c325092d04ce08481329d4f194c8d2919a84b309640588ea6a47700dc2f3496f821625bc9cf4f8d9f1a3a3a8bfc5df1a79416e3b3832313c53ece3c2833d0d86509447345458bf218bc2a24f93925e2bda60bc38706f6305a00bc01714353c1605a828b05752d360918b4c9d67088411381a08cd7063c0c18fb2816702cc335832e9b93184c443c5fd00b2221a3f0c5fd296610143f047b58bfa101402d9086870b02648bf87b51116511c06183853015350e46495fa9a3b5be47a04c37822e410a58fc4f92ff62a7a349c9472489045e68d9235072a045c5d1878931a90a961a18341172907de7db9167065d045e68d916d072a4b5408b86930a7e14ec8c081610db6508c0ae8a5b0b3e165cc1a8eb307be07dc51182a494b70e5468d87528d2748d42e3c78914410a9613982ba822f48d468e839525aa31445ed811727be2a7c28885132e82171ca11939d179e2e54145826307ae1a4cba792fa822f045c41c8a5b1b922f6c8b6923531ae04e4a73815904de09dca4082a494b745b491a8395001e032c12f8a5b0086024413b8e07177261cc4b44a5b851209bc152c42b14b62ee208bcd1b22da0e5408b80110196097c15d82a5163e5ac42cb8d43090660d258fcd4723020a6c2f59228854b097c065916d072a014c61b8e0704ee5ac419441179a360e54a1a82a5163e232408b9071097a0a54a118f9327390a9615291d1097212ec00f82de854b0e542e39181054a30dcb584dc99b9245b41ca905b04be3c127a9d2b5241137268b68d1b072a3722782c2f91ea5372682d8f05128e539c9068dc89e0b0bec7824d1ba2da11141ca8d1aa2db44a41ca875316c248ec94485db009e2d5c0f581f52462492415d9235003a493c11380a922da351c0858a0d203a264c03384291f0e0a22927c3950ea62d8491d92890bb22d5c0f5923124920aeca9b9199246a126c926924f02fe285c54d8428a49f48ec1ca924d020e4f22926c6990ea548ee1ca8b612475492eb58882ca4932d8491883950ea607f4920c3951c6948f600e87890c82191c80f523ba46238d291ac39505020a14c3f522b85020aea911c5ff0f71487646280f0a4370d048e3520f918a0e8a906c76731a5480e3c086e6a3fb1c7cae251f989d22ab25a1cb411686274c57051f786f6341a8f0c74b23c247a28fad75106a147a650d874aa3c31c6c38c80169d5300dca2e94fa9d373a6c75451df808606828eecf450dc63e028ead2250775470e1069417276541be8e1906e959f2b3c174801f1fdd152e8a988e68a8b1a6c2a5435b90da086495641b7828e142c9dc417b846e143436083472935040e1a3877d0d82143434880d9046a051cb8193c11032207440a87c710aa086c43a817b27ee02742a2810306b601d403c81b6a39f1584bb34ef78a023bda837c52307be5e24837849c80ff1a3c03f51cb846a01f42908781068e5e64bc348778d821c3425193f710aa21da8e4d72d103a1efc422959301e1470e1ef87690ede148cae051bdaf425dba8b7d4ff1aa543e687c842a87670ecc69051318ca60a4a3dcc0390f724cca85ec34112c542c6b76894aa15f252c95192b6a15b08fc11b8bc4a13b0d045e24d439a8644c222bd0b1213a115c856445d88ba62c2767d43722dd350e6a196132179350e22f845d1d9d24162c8940090231dc419197ac8e8320446a189050e81421e0189514a05304c40978257005226cc8144ffb83fe558a036c4eb00d93fbe03080e69c7b019485743fb88120fec71e4efd9a7634bc46b8b369d3760847584a4f91c6293c6df41dd845e02fc0ee4e0badd630b20ebc76730c507567058ffb08163fba0e9c1d503ae074a0eacefd1d36075484351b5877242ca841c7892332420c50e4be797ce244c5eb46218c425c4a8d9ce4f223e101486c416398563534a518d5a80db01b40b1405f8136) (ReplayFast.packedGroup 6 0x214e1a08335173918ae1c08dcc89931804962825c87e72cdcbd48d3c866350fc786401f8b321e2c00f85bd0a460cc484886870e950cc696a8331282204dc2cc84c8803f0cc400f919d00264b54a0885990f160fcc34385cb2a5a5e3a1f9c13709910cc6a0886870b321e2c3a9874b07e61f2c315833131422f6c1a882a912ea3d12341c6011e8918ae96a813687e70fcc2cc878b003e002c504861f248e170c10f8285065d0fce2cc878b003e002c504952d248e0cc42de840f0c550cc696a8331026e30945d881211e350cc600f800b0b321e2c1fc8331233a004c343874b2a5a282438f954526d2087c1379406866316643c586870e962d7c3e582a925aa046609b95f4803f16643c585dd0d06182c3a5871f1d06046434185990ea61e2c3a5801f1d061c7c1bc92470b960f1496a83f306660d2c13a834906620b1c46484c92a7e1c7c383885307362054405898d1a26472c5d4498da37e0d840d68c4290a71c7c57d8853165123966588ca1030a2c3a198c33111ca5b3a1f9ce830c1627ea1e5c2771b49007e74186830b321e2c3a5871f0ea60de4a9692470b96182c1e583c50c0e17742ec800b25aa0abc2de8e2d0b8611fca9f821d043e088408c83f31212007c5dc82c71192132469b885319fd0fce29e834b1435046617295f4803f007c24e90c307d60464536401f931a006400f83f32f1e13da516ccd91a7a34bc69b8d3b19fe1b0c3c08a2c9d074b54a0881369b4b52f404a4bdf82423bea1e9d4c928b6178c1e9952f0922065a537ce8308c23e9a52cc90114b2145c2858d9a94b33c9c5ef456392524ebc72b43b58ac64fbc1da93791b490ffe02d814a85731bbc52c82b914de0ffa268c4d11e351abeb2086ae9d5f3abc00f8ffea2fb1804a495141846a4c624e3c68f138d449600891aca233010c8c4511384761a3c06d91c911cd4446a4080e714ad41ce0ca8aca99cb360c8398ce4a20b0d1cb4750ef866a2e6a507c241141d3b260e681211d922efa2e8d4990ba137460058dd0899f133c78d50e9848226d286dc7670ed61dbc1ba847888bb51a441c9274804b0fe4012445188ba43bc2289118a157181c8db4c13870e0e246095095809e0124241436784460d9a3e4c2350f924ee27bcc391232539c68ee8f78893f184c24f4e0b806210342f3493fafaa1774a1d4899a6de550a3e8ce0b1ce252ac5bd46e98d861ba2301c603007209743f28829113211843f1888b0f6e1f7c3f980c10fa224fa537c653111d1f461178461233655cca23893f3016161c3bb8a6f0fa2507a842c7852c91367e83493c8954309045508d9f0c8a10a282dc6130499407e05b807500194076118882a9c2f11a470b4ff7a432533c083981685871a441614fef82420e1c1844feb866a0b241804fcd86961f2c5154f3fa48e54aa224c0ab13d21122787c5972d613c1e13f81a28a93055c05285489d7f542c06843e58bd60f920f1c60103c5198e33186188d53103c3544dbd8aee36f2715c78b1d7d25163b7905a822f0ccc08b41138b5a2312056c113015907c60f8894492e34704787415fafa2057a430d0851e0d17ce4b88e2a89971184265425784ae4072253c01d094d0f962f983e48bd3218472d42478bd2091a77cc01d203d2d7e2cc8b5e9d7f1c74b574e518e1a33a258ec335163938f600e82411fed2a561a787009317113c0a54923809e45f247cc64911f120ee8ac85f504de0b9a0e3c257282e51e40e346d78d06262c36b469789e613c431283f289cb08dc1c3973b12450fb6049980087a713942ec83d3010220ec34b849707da187427284450e025f0c4fd483b81021a5c24b83ed0c3a1394141883b152a5a9241dc697092e1874040828310762a564fd81930e0120ee27285d90d2e125c141883b289e476c30e808107d218948348e3d152a139434b849707d21874312986b093617947f59225242e5f8c7e691049c7b1e3437e4d198f0a1dec6c4483b8bb20f4c23e408181021a5c24d8227092e0fa430e862909ca1214141883b0c520ac42f185d90bd23cfc673c5e5215120ee2f185d90bd23cfc2f2883b055e42a241dc3d30a6e1d0488890e91ed642ac75f9113007220ec1d549939b0e0cf467340818bb2139434b849707da126c07182270442089431485e90bca178c0408e3d275e264c79f81931336042c85485c521fa18de3b284dc81030a0c4fd403380b200cc2ff95070816184c41186370102052c84a91830d3a08d4b8285d283c7116c04d95ff03c6194422d8ea90aea223a627c283129920eea80883a94e3101445a4a19881a52449109460814f029c00580412f72313c4c28a18916b016c018908704ba22d499b87e1046a1f7c3be94872f750bbe1778ffc82df16ac2d28469041a05bc97b8a708c9b016ca36943e8c37436c72884052249181630295350c9a186c71f4c4fad4a519c030806314312a16112916121d928968d5804903fa19acc1547a18f4229cc0ff85a892f751a4542488386822bc2149c1fd0ea5000e43f88830fe61eb4149800301051e5ea3e829a893f1e5c2e942d78e260b5c9bf43e38a2e58ea1b6c26f20290c96120974a85c3002c62741b99ae235a46838ce127ea359a044c2410016289c0dc80892421037668c85b0819b090406e80cd069e0684153c24100160e3cc3a92450196261212cd80102a609040058c4f30e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11562c8856125aa34fc69a8b371a6e08ec38684551a7a3434795898c88ab2cdc11d92d51a7e033425b8cff28563362175c2eb03460d3c175861b048216442be92d501d6449c18f85df22fe34fc69a96c3166d0bae30d92d501d60904005812f026207f40ff8b570d2e06045d989e9069e404c85f8ed1211611546c882eb21fd1a5e8b1974d0ca9186e07582410c3607ac5ab86971e9e2b2a34bc0eb0c362d5c252461b848216442be80eb2422186c32d98008c370f34a29831f0bb2299c30d465b82a63b4a32accdd207518ae120800b030204bc09881eb0d3227a42e4c64507e115f6a6692df2df9141e27a98ad21ea600a256c15700160904c008bb3025e04c40f5806913d2243434b85e5245d03d62c8800b0482055c8f3894d025e04c4c0789e113d21a5c91785e50da64e6a015c0f517160d0401541b384324502015cb0f01ea2e2c11a84ad0afa0e6c40c881d102e1f1c3df8813113e00ac3c68507190e01f40db8cab0a4a232c0778ca10b92324c05f8bff25aa24140d98cb48b9312b429285ef30aa54cc5ff88c1196a32b425096e28a0f12b40158b0f01ea2e2c11a857d0736205c44f881d239e03d45c5850717fe12b429787d3161e280464997cf0b1a43ec6564507895a14bc3c692d512a2241465a8c93036732b44ed8cb0805703d45c58b0f195e259464382350afa0e6c40e87d3095a1f5c894865518ea18ac2838cab005632d43c48395135e5e343a8402b81ea2e2c5878965190e141c6559129046a15f41cd88151016207442288191012200c3e380211926033c959870f161e03d45c582350ac2159c656865b027e087c11381612ab6318408d8a5705923fac0b9802b06c20d7c18b807503661722283c0f5171615f428396f28cb7489c2568b0f0fae14a4aac976b1d7a3eac1eb8ca1090210b4aa9462b98ea03d45c584ad17fe04dc09093e10c563bec6568561072e1c74bba4655995e03d45c5857d0caa2ffc09b81211df60e4426f8cb48cab03d45c58b0f195e25946439129046a15f41cd881d108a20643e384ad071e239465a80211926033c32d80f5171612b4587820b22ce046c32a8cab0a525dac75e8cb107ae54c465048e58f1247f432dc561256515f625683791f320e1c1c48bff196a346c8b943ebaa62538446583d70c5a01cc21440f5895a0d3c65880f5195e5d3425640f5961e196c63080f5066a24ba07ac57d190e12b43eb84f90a0632ac4969851066a23948e383eb01ea25ac5ff8387264e21642b48cb5192632b43c486870b9525ae0ab8241141e477c8f3465b895a12dc65784ad0da215f4643865b17fe03347cc98792de6140c655465b895a0e1c99396f3196a13e43c486fe8afb12b42a2c53509c30d3c84744ad996213846598b0f225212b42a28b8b0cb632bc4dc8ca1138e24bc8e3896b0a0a15846498cab0afa4e0c65a8395269125ae27089b9194212b40678b0f1962196c6578545171644a465987d7125e471c28285611956120c23f9383078a10dc4b549b9961e32c432d8caf095a15145c5824109c232cc049834311ce444c49791c71032324c27c85611006033c68693a91bda318463a811b1f3254e232dc4ad25aa32d46588545171603ac649867709c214c46599805195a1c344fe4545996213846598b0f02ca0d1c4dc8caf137a324c889865b194214342a249bd895a2c3c658816519660d1c4dc8caf09c2543c29189bc8cb732cc6588347161e05944dc8caf095a4b5465a823b0cee2aea256ccb1161e271c25681650cb632bc4dcc2cd125d196e5ff89c7095a26e465a8cb1161e239c40e8819225208ec32d862d14da324c57d8f7913fd2bee5878a010ae638ac6564a6d89c232cc00f985509f2148c89b8caa937332c458788e7102e227c11d8cb30efa13849939309195e324c4dc885f194241bc4dec17b195526e6587930919264c9c657858d10f632b232dccb1161e239c40c88a519661df427094e12f2232842a2d06f195512b65c58cb1161e271c473881b112e205c44f8815101620744378bff09c244a4659877d137226f4256834918c21b0c1c38a6d196a196c6579287309e47142b08cad15f631d40d682c906c21d7c48785452ded2bee1c8871f228a1d42536ccb109c22c3c9939309195e324c43d897d0b1a32b2256cb0f11ce20743e98bff14da2bec65a932726120e2c6578c93095a25f42c6811b0ac242846564afb812644a457d8f79195d2bee58788e7103a2114437892f250e613c27c85610afe32b490592bf19264b1c5944a6d81262c3c473881d108a21bc5ff8c752e6a2bec65a8a6d195e24bc943984f10b213e42b08cad1926482c96392a716534bbc6504a6d895a29b491c4afba64e32bc256897d14db046c2b08916938f0d0c65944e199662c3c64387351942036c2708b8b138e32c2270c4e11966321c657851b1411138639a8c8709c232ca4c6c38919d1224e32294b889c332845878cb111ca18d42708333252a32ac039931a8e6b321c6598b0f131a13e4290851b0a122e2c6578cab048a32c43be86350b7e12d487e85610ece32d490984a114da324c33b93090d422ffc4498591113e32b4386873494db166ca998bff195a4b5c8c596e294130d0cb7a498d931a32c24ffcc752e6a0dfc96a8cb4931b2c3c6438cb30686152a4bacbd702423112014c029096627fa307c60f0639) (ReplayFast.packedGroup 6 0x404a040c0550a6203ac120852703da299c2ec83cd1e9e0bac2228ed9033602042dc92cd1c86029c0b281111bd23ba413e8d7f1cae545a088d2d500aa14c405380810a4e09040f68a6701d617641e682eb1e36111419985910b7204440f7849103ce476c100827d1ea20bfc71842eb80aa149c298808103de089c07580a7245a0ad613f83d283df015429882410a4e07b404085b925aa16443228ec3014e0a9cc4141ed814e088c12080550a6202042dc852725aa16440de8ec300ca0674075800f079e04448ca81ed03de1114108c27d057504462e483ef2ce206f443c408180aa14c429380eb0482020410886a9310e0f3c1e68225037606fc00785db089643b2040c0a700aa14c4293853301d60904088818700ca516ca6485e3150a08a4102820709220ad40404211814e015429380eb04820ccc0c48211040a587c22482252dfa24a40f3421180aa0ccc12085c30ed21d9c3b985270a624b34053853325aa03ac05a82110036191403481bd037e5bf4175849b22c217ac35d8929149a3f9439a42eb80aa08440348527048219140df96fd037a03ac00d83330b861d9c3b98531259a029c29992d507de179435d8929064a079a108c0550a62149c07583f107ea178c5428241014e157a0f3c5310a4e14cc25641118482170c3b280a700aa14c429380eb033a258491981532b46556caae85e30bca43b4088855b23a5029e02a853125aa03ac120818316ae029c0f581e7037a07a40df84491a1641fa053c0eb00aa14c45ab8131025e06540c985270a664b54120800b142e27a4053859103fe07f42e4821108aa266c81480ab27a60bac8ed84c30c0a1ea2261cd910e8911562e480192292111c22a91db2d52404a22ac60508870ab4144421180aa065405381fd025e04c40058a1713d203ac2988b5725aa14cc293819303fe09043b585910422110c22a84c30546374c96e86050f5209cc68a44c3a3b6101a22ac72b1086525c8ed87a92025110e2f1865d0e4e299c8ed82eb9a16285480940a784820154293853105d6178c533800b01d604bc0988a17014e14cc5ab81950326060c2e1981b0eca1ea42ad901308861126457865f08b1110e155910f05110bae00580eb00aa149c0978131142e14cc2988b57032a064c120844905d6170c3b3840708b207ec155910f1f6e42a2203d01307f7395c7a796a885d703ac02a8531025e04c450b82410a4e1794533800b0892177407580550a622d5c0ca81930a4e14cc96a82410b861a24a4b87670f52404c8ed88a1221e3edc66e40a7a45226242f5844880ab029c04982eb03460a1405388d501d60bac049824100aa0e3c96f8ab91fda10aa1f6c28508510bae175805487c339847be87b521c50c960158a4d12ae207440d8845112e0c941ac8d8f2686368a192cdaf2226364a082c8e72c9654c202ac0a700aa024c12f81d7020a4a820ebc2410016491450241058ed2015412f8261014e024c46a80eb0482002c09782ab25124dac13e920b1ebe06948f381c502a615f48ab82e321f2126c0eb844307c226ea02fc02d2891015602a985d00bd022611d975880bf002c02a80cb018a26141f680a680ab029c1208055248a022202ac0eb014e44a415d824102623f0c0f5809300aa46dca2f85d9064a017c203892680bf029c075824102623f0c0f5809300aa517c0058aa11349015602a80a701d644a415d936b1f8e3a7c1fc905c80ab029c07592d522520aec7e181eb01264dac7e3805500be0a548ed8d0a80bf04c40538241001626944cd82850c8a41b202ac241014e03ac89482bb1f8607ac09891b70bb20c94097936b0bba12fc2fb945f1f8e04c409780a722520fe4120800b02ca2354144916b0302249c12b899b00aa3ff41fd82f31bf23dd47b38e7f1ec23cc401686ad020a017a1fdcf83210e399a192c8d51bed0bae0ff8fc2837348c421540f59d3e4172053c2eb05060fec2c8845505d64b540758241001603d40538225044e018407181a1145204c40fe81ff133653344f583250372130c7d885df0a12342c1dc861b273e3fc230dc00b04ee0f2c86d88cc8a134f4c2848dd28bbf364466e93d30a131dac1e544c3a5aa5a848ab8c4a837353240dc968909862a4474f90591c7e5e7c86a8efc8373404c1438826814f0fec17585090a0e029c10080411ba1029e17583fb0a12141c12081a10446289c07a80a7299205542c896fd054e115417581b9093b0a1c4b441b986f20fec2c88455064a177c51640a784820bac1fd85090a0e06840aa859101ea5bf422a92d501d63dfcb5090ed0ed2029c24e945b1c7e177c1538cef22d206e2284c00b001e00640a98699140d141e005813102fe283a071c2410016089c03080e323450236005808d010e283a256cd671a4235bc6b68b410a12152a22ac2eb01d64dc2203c18105110b86120800b05c20314065864503ce28121ecc3d91c5d0bae17583fb848216fa175c59105d6055c256850687b30f6420383fa87b30f6420184011c650f66713909685d7115417580eb0c362d5c32d862b07b1196e075861b16ae1154120865b0349186e22a82eb048216442be80eb300248440a98ed3079e0f34a29831f0bb2299c8a890dd0806395222ad74d08aa0bac2c8856125aa343466e861b09fe352459c8d4104760e24728461b9a9e2cf46ae838904761dec1cf931f2111)) (q (ReplayFast.packedGroup 6 0x154653c87f483db07b43d481e7079e0f346ff855100261774b0848479cde3c042308f18906f11f48ed809e9063141c874482fa2d23a3c7dd9041202e026491147c18c023aa21b6c00b0bb2178c1b647bba70e20b23adc75b08ae38623adcdeb2ac2377a399c12902562dc2376c51b27f918560a395ec87df002c39342cb8af22efa0c2d23f1add027e1658185186a027c1f78c390a0a3e4c61d43ef8596027c3c083ef16e62bdc11d83a3103222940c28c35187624cc61188d50126303c30a84ff186518560c28c350596027c3c083ef16e62bdc11d83a31032229461d8933184614c442a86c10dda4bc42ebc62d0a3f0f5c21443ef813e061461a8def18650b2e1a1809e830b027c0c283470f762dca0c2c09f0596308c0c293351871061604f818516e60b2c61191cb15ed0b2e04f8af7059630e43ad8b73068e147c30a42cb8eb654fc04f878116e60d1c1d1881b112e20744228af720de30c406d84d912e625dc61d82cb0d1e5e5496794e12a620224328862f0c660f5ca1f809b2bd220c44178c0f106e175cabf8fb2813f027c38196ff07de0d3c61e470395ee0fbc199809f0c2b24bc61d43ef87de0c5c5b9809f09f70d04b7a43ef813e5bfc18bcc3b013e30f44b9897715ee0c5c368848b04c62fec34880d9057e487c1bc8c1723d61ef444885432ef6252c3c484f90c5a1c0a18bcc0f066a30f461d809f0b5a1ccc61a8af7125e13ec61942cb95ee30ec3c2890b1861027e61d8c3d18721e14ba68b7312e625dc57b87c11846211c199834b0f3a303c40c881d103605144048845112e027c9c9831b062e30d430a86c720de30c4a7092b12a625e544858651297617e41f7409f987a30e4ba68b731876211c199879d103a211440c87c70696303c0a28af70f82308c11b897312ee0b2c4968c33025214040b98c3500f241bc61880db29c24ac4a98821b013e1932496c3332e9a2dcc01181291865211e61e8c3b15ee1f04611864b0a5e5d345b9878d12363a9461a8c0f06762dcc619813702523bda3e0c8470f825d345b98785069624b23e0c7c117f524b660797970a2e30ca3e0d74d16e601f43c280d90f825e1c316833b1d4a303a423d74d16e613e42928c35028e0d043e447bb8f760d0c61e475b8eb61eec61e475b86861e0457b823b07462074437818518725c1c9fe41858686061498d807318762bdc3ad88471861061661d8af706660614423d06f1846152c28a8c32830b2bdc61d833311ce207442287bf048a149c11d81571862036ca98875b29c206141eb807318465074c568923033d1eee61d974d0e6730e43998873103e2bdc3c28d17182e0de44b989770f7a2fea399c15715ee14b449683d718721ccc6188ebd0f76308a399c23b0f0a036c34795311e4647949d588470c5a207c4738d1706661ccc55f8c3e8f7723f42878c328eb708ec06d890b11961e8c3ad87bb187a20fc9a5892c9253309c8858d7709f6360a48ec4bd284608320cbc053032e04da474c8e9275d018e89482ba80c3064c03080631f8924368f7891c91cb53546b848cd8ed61b3c8c24095802200644f5809491431dc44db8e9881a301240688fc083e3062c0f89466806300c4b86445785fa3c6a228c45108ad01ae033806a8e4b0914392488188c20f0a43cd0b92df23dda0cbca17032e014a421c34316fd132601884c8904f13e484947d789f25d049ef4751a2f25dea3a2cf852baa0bfc7a14735801e006400d81c529011cae0089546814f0904102955b044a029a393c78923c11aeeaad8241033e0814112808c8d5b1c7cb0a46a99cea483234bc41b16ad197603193ae8cb704c4507462b82aa283a149c1fb0525186e3028d571852161c69c46059c3a2a9c69f45ff9b223fe477645df8696278a2bec24504865a2a0f8c1f1275d157e29681368ab7231c02a94808a1316440df8243040903460688181031a02920f8c06300c207c2261c66b1d7d12b6207893e88ab14943c68248880f00e42ff94b087e700dc8ff43ef8bae1a444178881287a18e48f192fa87a744a414b82ba840729bc7cd41ef8a3a140c5e9406b80d609b48a7412d85c651dc1724111aa4612e2075c535211d029e046923281030fcc69a405581020aac02a812d014e066c4fd408180aa04b40758943010214c4293853303de04440758055025a061c4a180a7011a080c175c2b1306107be143812d80aa14cc298812d0a4e029c12080eb28a607bc1429233080d07be0f780550a6214cc09680eb25aa606c19f8201a8a660c20f7c12d014e09040f782232ea907be07581ef00aa14c4299812d3036474c96a80a7048214cc29885271dfe606c19f9453050a101c6ea8cdd236a33ba0f7c0a703dd04b6053812d03df1644c0482af2c3d04b604080a700aa14c429380eb02ca07bc175812d097a0804192c2af055620b2100c0550a4e03ac298808103da059429981ef04020bae053844505620acc4f9412d85d6059412080eb25aa01542938531014e02040f781ed00163b6419280cb018a2614096946b1bd235fca8b8b231dd104b605380eb00aa149c298808103da05940f781cd02590c9615582ea825b3b6478d912f025a432a175c16501d6015429985270a6202040f781ed040360c480941ef80a20f3c18f801309763dcc72291090f6a433a0f6c7a903ce53b41e741e78f520c7cb994111aa96) (q (ReplayFast.packedGroup 6 0x264a07ac3f904f2150c07a87670f1652f467b90070a1e317207ad4970a861c7cab389be804b0bac1998043009e097c00782890c4609bc55380f5030a235498d80252069061655382eb306903d655382eb306a2a9c15c83330086097c14482eb009e012400a8013001e04c407a86670b5628b415d8185052e3b94306883a8ccf03d40988aa705720ccc021825f05120bac0278667225206144fc852b085506160988c170309199e81a87a91e862b2c37c9417182d03d61758aa702620ae4021804f0b460b5407a8ac1206903d609885a304be013c02483f92252018c7e387530a8603d2331c3431939189e00a8013001e17d441d8a1085730ae417586270cc660d462d8131158a16ac88d46638562013c024866702623ed2313c2b10c46010c12f82eb009e003c33186268ccf4a144574663809e0124c184627866660d446a931b1d9e1ea481a42b9853e0ac41bc862305d60ccc021804f0092097c007872d07220e5409b818511aa4c6c7679831057240d20c2c04f0092061431386630cce16141a18c188cc7046c57b8663103a1f4c333817d24c602fc597466786863152331c3a125763c22313c1850c4e15dc98a4627830a306498a85611d5a1b8cb794185813e189c1a181848c4f4c5462d46238666010c12f828905d6003c13890e10bca189c311916b19de2e8c67b81310cc60de43338a3d0d123d9404f46898aee28a2333cba3026233dc6778ac30b5628a2331c00f06661bd2311c3330086097c144800f04e2189ca3490e105d6013c02480110c461e5c33185e30086013c024801105622e8c333906d1c561cb451e8cdd0896229c15c466794de2e8a311c2710bca178c2ec94690666188c3448663053e45ac1c78a7319de2e8c917844b0b524c6c83688a7149e404a311c78b0e3e188a331c5e522d64552175c3330086097c007866305d60a2413887270cce1e3493c4727801e010c12f82890abe09c2381c6dd1e15199e00786630666010c12f82eb051209c43a686670bca51a427c916b0e060de414f872714de4012393c6dd071e29cc1da8e488e07003c37ac04304be0a2467382708ccf003c021825f051209c42f285e30bb20124008855f0d1216842d581ff22d63b949a3455f8d9a3a52175c33304be0bac158987e85d7013c024825f05d6192c333874d0de21bd432386410cc60ccc021804f002a00444d6855f0e4e1c0c54588a10c425aa22afc64b0dea010c027800f0ac2277c1bc855f150e27dea1b96a8935b04c454247038c8e190427c86dd06660054393911b1a32046c00a87fb15ee4afc4db92d1182e1c0a333c74d0a661bc437a8663009e01240088137150a045c9ea8ecd1d32476a331c74d0666012412f8011001e1b444d682790c8e192c37a89f72846122c833821f044e14e42e19285026e045c9ea8ecd1d320aec87686630ccd2b2614f8ac8935b1b4419986fd0f121e344d64af7846208fc11d88c502622bf24d6c043009e012412f89ad05d6395c54849ad809e012412f83f905d6398a381d6f30742207440d87d3112e26b43818d6b1b0a5fac68449ad935a2bec57b8c5695f71f4c5009263165d2bde6298359180926b66108de71bc919fe33f868513592afe325842a952334646418b351a52349c2ce8d2d101f01ec68b474d8666097c847870104f22a9c3a683330086013c0078abf02623dfc542909d2846203c5484abf826e5d345458ed32b4e614448e8a568e9b1c04323864131b629ec8478043009e00540078789142648d4124874b0e9a04dc769856106f25d345434aa7809e012412f82ea95435d3409b42eb86660bacc3f4a919da63972542c34121dd29e61a08b7e94df04c41cb4a218f1a2882536d4f905dd297e2928a68931f1494a0944798da2191c4c7432d8ed6297c23c832c94cb597c5324a5785de410a503c181031a08a218cc78906321dc232ec17f0cb926d6141828713ad00660088019128e26d24f5ca29209d269e11d87b09153027c09b8ec91df5228e36889a690e3051c01146af8d5e12fa3e6cd250f9a348a418c9eb0fb91ec63bd97ed211109ee887827b24590e0e38782c907060d8234fc6770eee20c4454869f0eba1ec2418c7610ebe228c56847b1a40a1cda0c5c1ad274102a6054804704fe024c14190b481c710dc78e40a9850644b46d98047225a02a49c881910276042c8a540a9808e0f3c0678047233a1774a22912d1b3e06440c980870316038c05482ba83170644773914a81c7038c41840c78316031c4cd4045808a01340d14041834600748798041140d1e4601687050f2205943d894f2800b00144384a4d8c362cdc9598d38929b06544a6408f8e92023a399c64b0b8d19963998664945b0ab43a4987e94530bbc7be4a058f7a5dea4ffc7670ed61dbc9e9954493e70bec78d49eb8d7a1c243ba88752af11a0e843868320a5278681e89c785de40024dec4352fcd26ee1bc96f2937314942f749af8c963a9201ec03f208900ee01e803b2b1d26365f2850317d925de3c0877b1b8d25ce11d90b0929b042c9e4493f8dee1e3a08ac1152c4122d672790d91ee622d488f44c3a462130a496c2e31e6a0b9a1b4c77106d25512261c04b098624b40fd8933891e3e1cc3f44c3925a012c261492d855e38d23b4c40f063e0f342ec83cf001e0fd4271910c89371da424d48919d4216da3fac5850055) (ReplayFast.packedGroup 6 0x48aa220d56b093211042d04889856207ec0ff923510f204c4bb2812f00aa09040058483115e0a1c548888313d2224cb544883942e46a47a784a490f30894111808d037a07a402a8241050a09e414081a5218e3a4230fc1e91a96457a1c0c9511541062e1c0818a8abf187c2af47c1871a222222dc45b0f811cce1a587328c2b140430a474d8c02466a369c76b0e990f9636983e490771e144bb4031807e00c235ac23722090db61a4836c86df4f4c0de86b506dd1f2612a883a8f87093c75347b3889e3bba36bd33d14e919f633e86d68c9b0ea432647a1889e3d2a3cbc2ef204513961a084e48e9b1d9c8fc47278f1247a200ec01d12b51a163428a128cd7012433546fb831a1eca37cc9e3064e0da237ac6770b061b8e71c8dd88cc71de4b6e440580fa43dc10c87c885974b5c1c59363045901463318bcb080a0dfc5d38b8706f20b2c02890ad178a2f1c49e894124021ef457042cb8cc62f2c02882cb178910160288ae10cc62f2c5e282cb25650146202833300a22ebc371852f0c963a9454246e3b06a1012333d1eb24c110163318bcb02ba027c96b881d0fa62064401838b2f5610141cb8bbf1d924efc1828bc30be70b1c77244058cc62f2c0ae809f071622a20aecae1039a01445e3866317961ddc11d8b8701b20e2468b881d0f7e21140ae8bbd1f96273c958415d847605745e48051175e198c5e5906f1782607cb61415d8cc62f2c1c48051175e1e342979413120a15843d88bc280a32b8411d8bc70cc62f2c5c38051071242c2028cae1170e036411d8bc700a203cc8bb881b080a4aea028c051178e18d45e48073150a2e1c0288333178e2b843318bcb0eee1b440ae840525d60b5405a825f055209cc33385f31fc510163318389179501465e38ae10cc62f2c3bb88e71032207440d88550f7e225c5c384311a3e507c2058bc90c5a101402890168d13239c40e87bf086201cc16a82a9201110165c3823b178e198c5e5834b17360e248588405081a4bc44848bc087a7027c09b83d28cc7198c61b8ae10ccf2f1c04f8387257a206c44b881523d620743df8785170e1a4490f941f0862098c316807305120aa445446638cc60ccc5e392d5013e421440e87d3177e44a40ec8e2b1785198e1998bc5238e15843318a5b013d198e5e2833330922efa313c387013d188e8c592d6899b47b468b43f3871201ec1d04051a46201421e9cec91de901464fd805102ca013c9e494e7020e605c542904280a30144c3f837907a61c0427c85350a5214bc5528bc513a22f021e9d45f13f50cfe0d1841d0e0101460288b5713f5065e46686fa82ef0a0c12d82af30fd03d619a8cd8804b04c408b802501ea00ac1a08b9707120baa07ac25f009e010c00a813101ea065c0128117066605dc1c482d506822b94175c579262905de44185ad066603640bb84f9157e554215cc3d72a622f420fbc0d902ef60ecbbd862d02ee219a012c25f0092010c00a813101ea065c08b833303ee0ae416a834106f22eb4012838917d90b5606c823b0f0a345c85888150c5a05de8f5817705110ae61a08951172107de00a813101ea0d044a88aea832f045c1a08aed17e22f6411d877b0712345c40e886f12a22fa42bc85b481eb04c407a818586820d0c5f740f582620a94b5580d9022e2e8c5ed80150666010c027804904be1a443c2834101ea31440c2862d0512098c13782bf2eba0de45d6866d037a18349bb8626830b314411d869117b642c4c1d87c3099a0f4a07ac7850d22090c2cd93a9175a345c40a91eb243e098c14494230c5a4abc9b5859b299a36fc13c975b03ed0096121859b21bd0056199804904be0bac012862d04f2005409881172d562e8c5ed82a5284603d40c2838f037a4ddc19f82bb05161e148dd4185847642c41a08bac81eb0d045f78e0317c1005600a802504f20ccc09b80f525ba04f692886d529f103d6012862d05d64f141cc80f506f225cc67c40f584be005400983330092004489493470bd627ba00ac02504f20bac1998043009e012408d825f00220d4c07a837905620a7c1c8813714fa065c67793c50732061466e801505722474b2e813d0b5614c48c68e9b2e1e0fcc7ea413d82ca04f41dd900111c6105429890872a2e0b547d042b98bd60ccc7728a770b52112c0d48223114e49dc04f8d1905aa09a200ac02505d603d412f8049009e010c13c82b1053e0e4409b819700220de41cc818519ba33bc00a916b11f23b943d0922f138d061631683f93036525c8b58ee50b52112c453809f046206120cbc333001e508c1b3925105ba065c1fc89f6852f0fe47694197866625240aa9423002600440078197034a0a5c12288c30b565fcc16a8eef125221e20cbc011001e065c07382b911aa60c481a42b9866625242d597f305aa446a14bc3790666069412285ab23aa108c52640f5809e012412f80f5026e0a5c03182a315650a5e07a802504f20bac199804f0092097c00a82b925ba0db43b3876b0daa26fc1d78063052e23e477683b907a70be47ad42b98c5a4f141cc82b90516018a1ccc34318d50ae61cc91bb19f103d6012827905d60ccc024825f002a027c09b8663046203d481a806307a61924145901513264f143c2920923d620541c383a081eb027c175802504f204dc11886630c5a0ccc021804f001e0fe407a8185284650dc50a4185a162)))) (q (q (ReplayFast.packedGroup 6 0x17e1f0913a803b031400e8a95018a007403780cd032614d402f872308860f2c15882ad00d636440628193003a14d422183cb0e0501ae07882c480bf017c00e852d0a6a07a4120800b025e04c493e89e90b92064c06291b300aa002c098824124fa007429a81e903f607fc29681830326031403782a9051245244cd80ab13121564b3483cf08922a4202fc06b003a14d40c980c500be0aac8968389156609cc412406b803a14b429a8193018a01bc066812f02620154120806b03c2017c89680c71cae3642063c19309f201547a1913880bf064c062914b0512017c06341e189f2002c1bc81e924fa27a42e491b3227101ae15880c5003a01bc156801d0a6a064c062844307960acc39184f9019a01543d4806b1b223ccc6ab40f18dde0be421040c783260314144910f057501be0058e950cfe1aa200ed129003901ae0988241229638f486f97b4803b0074890405f848201ac814401d80be01bc00e8445018e19b40b2902d1c32016c13986831e8901be113805501e201bc1a18dc480df03c4005812f026201bc02f826d0c5627a4063916309f2098c1138ea1068636645b581e119a503c603780c722c613e407883892de507866ed93fc81e30154815805f04c601bc136800b025e04c431589e90686365c665929707121dec266406f803a11140638227018a046c02a824119ba4f146778cf72e1608f47508cf300d215e442583b7084901a619a834319f5017e00e8445018e089c0628055048205941448443055601a414e82a900de441c02f839919e64f1467b8cf901b260ec348823d1d425dec790886710da47ac8bb9209243e03cc078809900b200b404187a703731fcc8c191310ba60c4c7fe405f818e0314144829d0552017c037c12f24a227fc96e405f818e031414482ab1d2603140638289088607340379231053a0aa4227910720a63ef470c901100be3ff2037c241018a031c222801d0512110c1558069084a1272034c1652e16508c8968cdd205a414c7498ed92046386402d84610295007622280c7018a046c120801d02ae5c2c8f384e9079613e419782890886337489682ab20a638648288f8f20463a4c2308032803b00741b7813104820554314800b00de26cc6fb401d80d2127422280c7044e031409880550512110c155878f03c2060c00e829d0016261411192c3037100760aa815303060aac098824100162a6ca9d89c50dae0a7415489a3003a3cdc8b341e1825e04c412081cd034a103c0f0822504ae20ba0f0d16924fa1a649eb84831a162092034c49d018e141c0c1849906da0dbc0f0925125ba0fdc36a80691dcd0dbe0978131001601bc1b79274893351a402a8cf7278a08f424e8507081e060c27c83d7018e089c0628289088607841558cf91122219c41f95310932120c4578d631ac25b0c6b24499825e04c412081eb03fe095c24c4507818e03140988241001634340d2850728d20a241559231053a0aa44d1846922cd141e063849d018a10aa24ec445018e015429b87411a1a1952222c0c7018a01541fc844507960a24896849d0a6e2b2a24ec3f9088a031c06283cb0512508c14e82a90933441c8af43cba59a055c1e5444587f2031c0628055088a14dc720444587f21264bea85db0bb22d5c0989445018e031422282890482443c24e8df703d206ec0de9346893b055c097800b04da45c44cd93b10b2a10f224cc0c7018a1ea2222c3f9018a44b43d443cb825e04c4005806f1be20dbe4f4865a818f064c0498055039a031411380870016031c4cd85070cba0904493812f026227a422289b304ee0f2c1b79251071e436a222c0d301561974039844512f6126466e8e9320a23e3c81b903b04fe3d1422d85fd24764f9c75487230f41126624c903b093a155c750851b2f0e2d4a2abcda90f462d3a24ec5150a1e371487b8b6489334f146778cf70732143c15b444580e61272113c12f02620154120800b044e01cc0c98093010e19744cd8507124e02ac4f493512b960dbc2228499093b1d0481d93c519ee0adc1cc4499926213d491785e52af5111632e87670ed61dbc51a978f09e21d0481d86a919ba1c8c24e436f810e09dc04983cb24a21b545674227844e0dbc06284430d524b721b7c22722c609cc24c4227818a04bc11384450aae0dbc144455780aa14dca3485a103d607a42ab861f2e351686a3481830482002c50b91491bee266c2ec85e30bca02ac86095cb245d111611380c500aa0904905873523ce1d0481d8cdd088a3b3c8684445a25a2b2a113c0c5044e11141448499a21e060c894839500c640a4033924c888b04bc1b7c395053a24b41ca915e844f03148b6842a838b369ca708d8c818b03141208093050a089c7af920b025e04c40e282811a1a01543258445273e41341c7829506dd11168a6862d208633dc1cc90af19f10a8e21c847c83c304bc098800b13d207845074227818a44a414087e907f20a8c0ff81fb115e398a062c889044e0aac062819530fd03160978227018a21e412081310931089e43c8131025e0904113844509330a140e2444591120a8e0ca8440844f0a8c44482410262089cbb2892724561114220c28130fd0a8e444923510f204c4bb2812f00aa090450b8229140e46a48a38883038a1cd47a780c51c7a0a0422082a308df113c73142a380162a4423791db0546268a237c46f0fe2) (q (ReplayFast.packedGroup 6 0x5ea146d2410d523a543c486ad06964e7c1ca848e82f71e2491e98d482d71e241ca923531a901760bd8333168208ec6b6802b0f0a239c06c86912782206440e881505162024146834f069601446708145043606a40b586c92726596c43a82c700ba341a0b5c17b051a0a1414183171a42359c294851f051a0c5c69085290d9e05ec1a780510dba2d0401580d91ada0ccc473881523d60b0c40d8897103a21143df886f04fa0a1414195311abe0f7c8379635084e35ac31e977b129610c4705816b1dc10a365a0802b01b235b40bd833311ce20548f582c3103a211418b8d2114a229546b7828d19c20d240288371125e35ac0818d670c7641bc18941038d4e040a1b8c17b051a33841a480511ade2d0401580d91ada0ccc473881523d60b0c40e8845062e348427c981f0a1a5d0431d8312851b35bc5a0802b01b235b40bd833311ce20548f582c3103a211440c88a510124f0414586910f0a09f4141831714a2295418586c31f6609941a881490e0e05941bb83bd09f21b9c31984fb018a018c1b880b501a2341c60b91171df60a342f044fb968200ac06c8d6d02f60ccc473881523d60b0c13382651032200c9e0827d0506294452a8379055e13ec68383911dca35c43868d6889f7195ca9c828d0e26372c8d343bd82f60ccc5a08d6d11ce0ece40c88a50f890dde0bd834919c22d0419983171a420b1c10693931ace14acc5683d707be35b4189d5311abd05ee0158313168208ec6b696fb1036225c34887850d4a05ec0288b41062e34841898d6d0d2208ecb7d881523d6487c131881d0f7e024c529862d051210c41549231077a07843138688862705ec028831306ee207440a881b10de1efc8f5889709f635ac3c38b4101b235b41d986912ef6632c161843128621a9404f80bb0bf2286227dc3171a42235429882452e92401a1bbcb4104764aec6b64313862e34840bd80510126294c1bc81e10c4d05ee0bd8165062e348418984f9211e2a62189c17b09f635aa0bdc237062e34846b6878502f613e42b88ce1067605141d18819103a205440491eb06ee192c3c6891b242e2d046b393fb27260b1c015869101b24824189821a86ef47ac4228145062e34846b681651ade607c28686c30f2a4fb48378d5f0d1e21d43838377297654c45a04377858e038499d946f06270a2c18981a906ee341a2b8c17b09f208dc0b283171a4226bc6b7981f068e20ac8379423102a357c333802a82f70c5c69085711ade0d1c81d852302f6359a2b8c3171a42192c2978ea520760cec67043d3812615c21d9c3171a42024c0eb801d04823bfc8034317862e35b46b786351682243c348802a862f0c5cba68d6d16821e14028807d0766027c1e983332f0e086427243d380a20ecc1a083d287670c5c96a8d71168201f41a084cd21ed0c5e5a08d6b062e01441fc83b300fa0adc01543179ada35ac5a083171ade18d428d983b00550c5e6b68d6b168208f418b8d710c02359c28195dd2de6187c06691f68c3f0de45288a55182e1ef401546018f120d3c4954317869e35ac3969327062e027c27c8503003a09047148d668bfb00746f643179ae235ac36e8aa52dea429c1c58333019a0c5a2f4c01d14b9178e29297ce8b930914293941a8b43145401544998d6e12622b8c01d123d010600e8241248a01022acc01d11b1155e8908ec71ee627b48784507803a2442278c2310ad252a2266c0d90055127640e82d50f7e4e321fed1eb1e0a0b021aac5191a7d0bf62888d3e80c30184be1415d80aa05720f8c3fd0f5209fc1aa960503e2596417e954c83e31ea44b483f92f86064c0f8449989c65efca1c447ba3120074a73429b8bd60b7414d445b803a600222cc58d0b7907ce83493af03e622320f8c01b20fa07c2224c6012e4d0f961e383e51f55111654f903a8887042c9e4801d02750f86121894e87971624500436f8a4e43f2197c2850d710b8612185252e910b162b890888567295c7b9425794fe00aa126c01d0482081a113c23b13fa1d7cb964209a5b638aa0fdd20b1ebe1c920f4d21f26fa0b020f0c01d201d075e00e9518814f007405341bb803a1aea065cdcf019506061c49692827b192c7964131803a01240fd82ab025f539c24741158ece170a078c5e91c6d032e6eb8e0f1cbd031e126831c818b0074120819f03ae032c703406fa74e4b7200ec00b025e04c400e8181018e1a644f481eb288601bc0c88349032a0d3c0628055048201c4108825701e2167c2ca9443042253a413e878f0d5e13c423e84292faa1d042ee913281e3031c0f58131048204bc00e818100de510c02a80c5032a064434c800b13d201c410882570ac20ccc2148b5707b2288c8e38d26818f007403880c700de00740c08191069206541a78333018a046c02a824101e20aac170842926163d5c1ec88b481e30ccc86f915d0412084492681bf1f8e06ec14d85db0bd64a2408a88a7077633944728d68818f01bc00e824122524ea4067847f28f20842037c01d0482002c0ff81fb03d21bec0788645133602ac037912908fd01be02a80c5003a0ccc1a78195032207fc0fd800b0df607a412080f10c8a266c055813d018e0734a77806e827b11ec22c8acb08565c5454140f1803a44a40638191032a0ccc062811b1c8222d489085f9223d031e13e801c80df44848788f7308b63b1a035c13d065d) (ReplayFast.packedGroup 6 0xa2c430881d0fa6009c622813702423bd477d83911b561f046d08a7306960b1c62280290f0a05941a0920f103a1f4c6d587c11b4204dc0908efb10322024675820d27265fcc0434027804e44a40148b4f0f0a000c0b28341241e20548f5802b24120a2c40d8897001606f49a8838f1b560dd41ac863f00ba033c1088a1a810f00a43c28b4f02ca483c40e88450dba07146c688d7121654c42fc82bc8007009c014802b17ae033462283f906a62d3c11d86dd0d220e1c97292bb2162207440a85f90f7e47ac0018431093e487a001c23b216217e406c86910f0a0cd49e097872a9e194c1338265000618e2013c029169e00ac06c8d390f0a021c5eb8341004d021e3488d39047603341a78c45070e4af4858881d102a1efc8f58431243e01cc205826305aa122c154912d19d60cd48044041826e0dc2014c0290a3e2d4419a82b719d900a65a880291b3a07746d68087103a21bc0a784cd0081053e6d385050c3d01060ee8dad010e2064404881d005236740ad8b510082311c11781e52e6234ec46a8ced029e4e4c10d82c7035a06bc6888ee51b4507960ee8dad010e20644528781005244046ce41dd82b60d3c0758041188e0e1c0148d9d1a7607746d385032b110776ba6815b805236740208c4716a22f641198dad03ba088c1d78a6b1b5e056c9ec81e50ef6369c40e805d066e1e343e984f90f8211646d1423397b200a46ce80410d4e311a014c029008204dc5358f1a84472f640208c47069604dc5358ced070e062c77d83911a210876325890883bb010411c4029805218040ad974d1b4d056e6d7804109be311a014cb510082311c1178dad0f02021c40e886f108a00a410e82451b4e056c6d184df046616d46d7851b0ac215fc38e8d3b0aba088c02e415b83ba369a014cdad010e20740208c4702b6369c01484df1b5d00a66d6878110de369c5a88041188e08bc11985b50a3615fc69d802900b90776437804109e2311a0adc15b023636b4043881d0fa601046238b510a4e0b846d792370b8225542b08da303ba0172170c15b023636b4043881910066064163811b0082311c5a8822f0faa368c293819f23ce0d24676820f1dca34420cfc5270ab20434c76921282b736b4043881d10de1e040ad8da7189e17220adc15716a2056c0cf80930dda34ea0adcb5109f24ff2043c041203a311a020c15b17b201546d38b5104760f9c6d7877b010e15842da8873103e0b840158d1712ae0de402042e196a208ec1f38daf0ef6056c5ec80551b4e021c2b085b510da45dc00e82411dfe13349c641b78a7240ea0adc15b1a762d441f38daf0ef64f641a08819103a1f1c43781b721ca36746d382e1239636b21f3c15b1a764b541468da71b5a146c5048dac82b7056c5ec8241003a01546d383e71b5e12dcb79837906f634449a882a124f50f9e0ad8bd9003a0f9ca8c8dac87cf2d440ad8bd900aa369c11e80870ac21de448a85b482b72d440ad8da725aa36bc1f38dad087a13e429196c31b3910f60ad8da725aa36bc9ec8817113e0e24a87805d058a60146d143e782b6215c6d3415b8b5a05941a080fb2dea36b427c815b1b61021e5a880551b4e08f400e82410f0e0f9c02e80871b4615942da8873103e10f46d78b510f0e0e2468b443d96a217b4688837b1a2d021e1f3805d00aa369c00e8241037e081c21e80871b5d10f61bc802087cf01546d38787003a09045a883e507ce10f46d18d8f037e587c06d8207016a2492240c01d019e587a21ec3e51b5e01546d38787003a09045a883e71b464b04b0f8d11016a0dfc975802a87cf36bc5a8823d280a159c434889f2752312c844402987ca311c6d6878116a200ac06c86870a3e471cb7a8089238215842b484f90a0a02d440e8da31b3a2114014822309010f962cf8488810f0174043821d037e07246238d1107ca234c6d3408780ba021c8628da6810f0f9c623824d06f2021cb7943e796a208f405f857f09ea16d44369177265200aa1f2cb51035a0df43c390a2844726f46c7842d268200aa014d26502ae002c1e383c5205e26dc623843d005216041f283e71b5e10ec111461f91fa369a28fc3431b5913d63c387811b4e38946d64489803a0f4e06787ea8447164c93288d104461c7427a87670ede19f43a5435b847a24dc1ad8a30847304dc5358ef482b70f4c5ec8239211e0ccc32591b11b5e50bc40e884510de2d441c48e1b0782198ca0295e500ba368c2b089212c02056c21e8d8f085a37ec06d851f091112de27c85ad010e2f6408b8e591b62187c32591b0810f13e4005801d096e0a0c04380931d6625ac1468ac6896f007427c891f300636b42828d9c831706b41a08231070e05141648841073e1d5c3ac8f0303150ade15b833302aa122c015826304ee09e406c84b71b4e1e1c2e38daf0c76311c96b838b102e0afc44f875f0c5518ee00e922c8c57160439c42b786822f62020c00b066628e402a81e10082369c03984f9056d189e3ab875f0d49187e6d389651a7507760d781dc8bc321944c6885b132115c600e91888a1b18f400e892287db0a0c1f642518496094479d44fb899e44521dec06523090dde7a3905930c23d0cb7c4371871a2f7a18bc60708225d4a189c4572b210a360b5807100160a3400b83951c45005e38d8719002d0a36516816b851a09f40b5428da4820a3414283ef03fe))) (q (ReplayFast.packedGroup 6 0x38dc2678e5a887b0edcaa58e62880742cc8b48d1c88033f4c2308e8687fb0edc0d343e7a102226a1d9c6651df50ebe8e3822287070e448b9435b826e3bd4111c22312e9008e094802286b327f41c48680862f5bb435042e987160d6212acd530a2645ba129cf7b1cf611847aa4251ade62fb20f1cfdd1b7236d20afc0510242027a09ec5d9079904d673e845f1eb104ce3689414825f01f41ad40a9a16600dc83f804f015245b48c4915e815309f4027916d0276042cb464041808200dc89480a3827a41fa020d0b3008253c48904041a16600dc04a81330e5a057c31680a900e610a402085f9222a028c763802d04fa410c50c81348147057c05483f9009e028c0b2801d0bf23dcca8b8fa9231209d415940a3809e04ba020c475261a07f42ec85ab03fa11c48d5910328ca028c25a804109360fda0afc15f223e104486c415f82be02a60548e4e82bf0f5c0398429009e0a0423d848e826742cc01b8132826b09cc7d44133809e110c49980c184fa457a04ac0372166013c04a912d12650256060907f009e44b404a834f025d025602783cf222a01c404a813502661d4a09ac1e329ce4f7c5f1950f183e04d4a28815e83c70074b324133809e46742ee8251079d02560998f2d225a013c1e7919d0bee44542ee807103c611d4234809504a3483400f859327be577c3a0409580e2113c199809504a2447c31a855684a3158476e859b22e9025628a85191f523dcca8b809483c71d4c88d89f103c634fc28d85211b563f0c5ee41e38a2214542608d570afa16fa09ec9f1223504ce13a80c1a25a61fa01bc03704ea0ba2032d0b3006e445413a827700ca030409984f9153e3fec09b413389f2013c09997d528e60f7c09e968b08b904f6bea84f904aa51cc31492892a1e40bc58f94688267182c027813902160aca060c04f003a4624129406589f204f43804037a16600dc7d480c1055213e40998f7303c62c0c159806504a2446a0f1c371012b0a0c727406585523dcc06080651c16393a032c2b105523dcc0f190f10a1a44341d691210182184c02782af053e3b1c7ea95ff24761f7c1fc840127c6436404a84db00ca28320f1d12103c60c361578ec684a3013c47540c18266447a01bd0b31f524454128813305520c5cbea8b570e4617dc821911f1ee6113c8908379009e046c14f82af1faa3b1c32980c1006e57fc44786790fbe1f9434e87f3230621243db944728961c3c0e6822f035a20048c4960b1ffa0c3425796d3221a12b486c4317a22a04cc15488df04a30aa488a8133053e253428680710506393c7d491211faa194c128911f221a3dcc26d91650c2652cc1d693f08607013c2b842e9a166013c221825385520aca099c2850266007428687e9009e04f420e9765231204ec18b8f5f314649440038303208504ce14282e9250a013c3f48379050204cc462813d0c5a0c5c1c1825305650e0e6db90b1150104ce09982bd0b7a558cbe5896f0c6d0ba63f4911485370a6c74582e886eb0ecc55843718c261034443436181324decab9435f8b7a16fc3b393f886b316243714345a3e2291219bd2c921110c0e1228cf322290b8650180bf20610b5627d90b2859f0d0419a8b6e8547210c1a28a788193032415142bd8b7a16fc3b39696856f15e401442918a1e00aa13dc0d912ae02241fe8814846723ec52c42238252595a10dc403204907c636181dc83cb280449d41dda40622b441541c5847608c457f403b80763b7a0d8cd551a0649ac616415b9f3e020a0a7c6910efa1a92092c01b118e3fd2076ca6d08ad025e09b818f000d021e5d4837d16e9010612285270a91009e55991d31c61000e001828d004d000e5a780031a1e36ac43e8817113e2054405881d0f7e2b54013823b00520104120801d010e025c6758383274606a46d082050ac21654b68805c812f49cc0aa834d058e18eca058073042e03ca043c027003a09040018d0f169e02d40438ceb091605541a6987926da033c31d81d7098609ec69c85f103e1021e00e887d102a202c40e87bf04760e0ca1582171b3603b42968073300501065a780031a1e36ac56a80870052010402e408797ae021c0018ad51b56009c0e68d0f169e00a42278a89151a133443e8815101620743df870f0476509c0799141005a01d409282cf0f22174404b8362824b502c1af81b10ba1021e5a780031a1e36ac56a80270052010402e80cf010e0494020834110fa205c44f881510162064401870f039a1e1455487390ce61584aad814f237e0c0c2c5947b10c5053e16382c9311633aa043c34110fa20644018ef52a720d2c67540418e1e08ec33b8fe8804f000c6878029188a5f1c40a880b010e36ac1cb802700822f5a043c0290006343c62297c71032202440a880b029e33ac04382c724e62f5c09b834102420d2c77a4087988a2d3c01480031a1e3c4404380bf00ba1a1c3c497c7102a202c8df85cb1b41053e0d6818b066a0e0c5eb965b029e36aa043d7c7102a202c40e87d3103220240d68b4f0476076c0908bd7004e36ac0438ceb066a596c0a7c6011b35021ebe38815101620743e981ad0476076c0908bd7023e1efc5448a8d24e60b1c1b0835d0e2a021a013c1ad281a0e0c1638026810f1e14a1392eb01de035406b829100024dea013d27319d5000e0148b4f0f0a000c0b28341241e20548f5802b2412) (q (ReplayFast.packedGroup 6 0x79e1fc81e687cb444c219432d8eda0cb2105cf911c3108163eb8a9e83031dd443b413d8c8211e2071c5eb01c501a6142827d00d20fe4120801d0302081414192113006390409e8a66840b0a0c56541818482007406798750302081400e9548840b090400e80cf30ea0604034801d13021034141883483030a0c0348241003a4b7c1a48ab880d301a4142819b003a0f9413e8181072a1d1206ed11d2166102c8e64069833603741428181019e00741208069040a082c1a4965d04fa57d20c0c76923650376142819b1cad01a61a7819b09f20fe419980dd00d21c841428e5681bb15841bc926f00aa20ec2b0839d1032205c452889f01ba370cb0b8dc081bb205c44f856122a62d946e289a70e7a19dc6dd85951b0501a61a7856109f20d2419980550482007493d8a27037e0604551883b01ba0e7403491531b850606199907f06f249ec6c89335030118a61c48b668c4b0b244fa461f803a068a30bc0bf1d8e4c2c859460b8ea2632201ec231047e00f2300c4bd1afd17de51b92292079129614384a48beb015488c81a0877b0ef4aa545f1a93e5dea034cb6b1b8e3714034892e8bdb0d0447045d5867a0dd22e8c2232de60becb7a45bfb0de42ca17fc2ff055e41fa25ac01d141a175408494ea856f476ca4288ae810f1a3cad640278b320abc96a9467261646bc8a1858f0f163de48cc918f2f1e1c6c8e982b7231e1c6c7bc92d5004e490c8da8c16804f017401391d9182a021c03e899684f704ac77d403d84762bf201dc69104f500c601e803100750ade60a82b68017002c25a429b80160a6a2dec00b1d69005e00580168b3f002c80c431980160c6223cc00b08f1038e00580e28aa3002c2a8458b80163efa0f0c00b03c116260058e148b03002c47c40b3801602ca2bfc00b0d0915f600590988ae3002c75b456b8016292a2b3c00b202915960058e108abb002c7044559801627022abc00b1365153e00589a48a93002c4cf451f8016261a287c00b0be907b60f6854f03cd06de0f781b68a0b110c8a544e98ad636f4895404d809a11ea25ac1e1186d0f2e517802a876702fc6124363858e5ada15bc137076509562bd802a847315e4015419f8a0247ca0b1c3631ab60adc5db8255033e058c1a08389047213a4808436384aa4b5415b8bb702c60d0411c42b7833e5d3412ac2b706c600a46a98bb70a26067c12a8f2f0af212d46154363856e0d045db42b7856e067e0148d5906c630ac1e5819f1aa613ee28896b887970d8c0b1967f0471067e1b18c2b167609146ac8163005204ac1a18e031dea35140cf931a86c73564014836300aa354c288850f19ba0d8c02a8163048200740aa81a11646431a1b1d67f1ab2058c5db95eb06c6356c81d853d0a7e0e240148bb702c62ac411b949b06ea205440b875d19b647ac44f90bb2846160c2b682631a523534a998d31252e323a1b1c11725aa5a420b1c02906660f2c0b18d53238208fc40e886f06c630ac27d8d5912320e546ad44fb8666058c6a991c1103a21bc3c3802909f61cfc5db44fb86c630ac19981631aa6470440b889f103a21bc27d84b5851a356a1b1c33302c6354c8e0881d10de00a42bd861704aa35641a78bb682c70d8c3c68163176e14cc25a416387960de4199836309d230ac118839b102e227c40c880300e200a44898d4d02c638ac6ad4163985600a43bd858702c60b2c2e78979042e3fbc3278b3b203643da274c3790052015496a838f176e356c680870f13a6201c6a28561131d0d8e6ac84e91ab61dd401483cb06f20ccc51f850500aa0e3c5db8d01025257ac11b86b506ae1c3c38b88992dae2af440a86bf0d7a08542fc880b0f860d8a282c4e91ab200a41e58379066630ac09583971562244c40c8d4d100613d62f9830489d300a41e5807106664b54615812b07223404a5a81ad122e599c2b08585016a34a400f848282c730ac274816287970ccc1e58c2b0a0a13e427a80550a1f5bd46a9416ba5aa05ac29f4505879630ac27a80551aa600741208333005247041ed881d102e34a4437889f09f6356c2cf82832422081a27dcb3b00aa354c11e80290712259c48c870f1ab2033468044f5879630ac0148bb709f6356c2a3813109e913ee038833300524b543a9856104a913d611b802907124f346a9802926d64b546a68d5b0ada1ec21e5c38720fd0e4e1c9875282c730ac11b877b0e5a3ca41d0881d16760f2c69492e702c6036c69844f18b0e580a274c0bf1675058e3968f2902c654cc6a993cd0051137e4939331251a28aa26dca430a7d0c6e0a286c710ea1aac18d44cf8cde20c2266c60b2fa90f4e2cf83d2846753fc06e41ef94b208cc0f789008887013c22142b79aa6133461580cd051a36446ad82b7262913366a98387262a15ec014449d8476036424e44c58a2200aa260d2cd07ea189496e44b7817619cc45b44af928e4442256c0bf054509be2f2826f22d50ef620b877109d20ef2222c53b0889127624e8d16831b0cfc0c6818f095a3cb438044ad867e063c0c6908e867f0d3c19f449b881a5e1a19fc33f2a320cfc0eb804f2ada0cfc29a80931ebd0cfe89682b306060d3c19f853509110cfe1a7833e88eb0d3c24d864b08e9126e23a85350e01122689689fa88eb44b41db809513f511c61db8094828705040a1879a8377158427c80cf0375117e2628f1a88bb) (ReplayFast.packedGroup 6 0x2d5c06880f700e260c207bc0f7015e06540bf8b57050a2b2a07bc0af0276065408d816300aa0ccc1228191044603da0c8c09f210a20644018d2b035a06bc67e8d250b8234b42f9981882770d3c05740f7813e058c59a88ed0f0a09a206ec01508f502be0bf931b048a0154ba680af034a07ec89490fd02a62d5c14b8cdd1dda404c8b482af201502beba6817f26362d5c320855b015e44a445790132d5250dc72b40af832216e42ad864116ae05fc98d8165012a0c4c0578553230a5a9c89481a73062393c1ff90d8815f1904763809500720e9c2ad8b5703065d340bf931b048a01540b2865f1f8e02bc8099169239a100423082e1049e0264260801521ae04ec02d80f70e0902be12281830cbe190476380950ab62d5c0bf931b015e03748e68461286e570a057c0550b52156c0bf931b061a0c641fa8763021202bc0e543138c820254242855b16ae05fc98d824521da0894189431982fe4c6c5ab8245061a3d3c72b43139d8e00e489481a71d8a448487883ab2372208c1fd83be8323156c320817f263644a41f8809503223b14186c0952e9a05fc98d96a72025064602a8ab50cb6285a0bfc27f048a064c0c8817f0bea0aca111c5611f8506063ba86c10c2a060421797a510a21a6c37241dba0de088a0bac51702e9047e08f81da85af0164167c653013200b404187050f4e1eac3f987dd070a0b5c8984249aa32063455f42238392024c12280550b92196c8d441ef871e5fc20cec4dd06e505b600e8241033a054c0a8858a81db1e24ad4408f8c0e0f32001c3f901da05b40478003236207ba001c285000505b6076808f000605b41fc828d026e088c00f912d28a60f3ca95800f00263ce44a28ad284470a3409b801730aa01441578ec705aa02fc5ba41258ec20e92076c34f0005023e001834f000601c40b6828d002e023c71586630a4a13e41bc80512a7e0ccc1cd881910aa03b45bb8b7516f2121c1a58b6e81db07942c2857317a9023e0b683f9002e023c07682cf00a103b61fc816d00060ccc00b837909f2562404780710f12172c5f3400384460924299912901da1c9c23a85610f121bf436585c707f2023c29684f9051a005c1bc800302560c3419a8ef5024a064c79c8420861b14cc1fc808f002e0de427c80030256499c67a878504d206b41c88cd481db0fe412482230a66023c146803d225214b427c801706f21e24001847501da1d0c18683350de218b429684f924ce0c641e4828706250f26296853307f24b3496e8c67216233d2189c28106250c661fc8193118e4614b54430d802e09241fc82230a5a14cc894837909f2000c047812b08ea03b43a1828d0f123bd40c988c7230a56f2076c0170f121d2c38f871921220aa42fb80ed2001000eb798002844709240b6828d002e0f24111945500a242cc1dc8b75059f02fc1864223849205b41e48051063214941fc828d002e1e242e386fd0d960fbc3a4858f0972088c81c831f055e45a2111c3f910a6088c16743ef8f121bf436689d70afe491a1e4c0170cc60c66124816d07f2005c1bc808f1c0a136c31683190ac228f434583c925562fa21e4d313002d0c6689483ee84930f2422e87890dfe1b44380912931b61d2c53d824907f20c641fc828d026e54fc2b0816d002e0de4028945305aa2dd442981e488bb01cc3c48249051a11d422e43c98f120f2423a870104920a34143845d8346231c14b43c98f121bfc368870131b629ec124816d07f20a341e48319863207be0f79114879304dc1fc8051050e514c22e8b7510a6417c014416d87f20a3400b807d0cce0f2430b82af0cd61c041438165026e514c0b6845d017e0172335c72d002e01f41e49129055e3b1c154829f050602ec05f8df31c0245f472646178cce185c03e8165051a615433582831c8e145c001466b8f12636c53d906b173e0d6a1e4c6670c2e01f41fc828d02ca005c1bc83c930aa314c3c283412f0e086456690bc87930a3404f861700fa0f24629878506825e1c06c8c0487930fe400b82af225201f41e48909050e514c8e646678cce13e403e83f9046e005c1bc808f06825cec7444667802e14941e486638b32007c95743c9802e0abc158807d07f20a343c48e2b0cc60f241e7466382ca04dc03e90b33062027c02e812330de378c4da8f9486331e242cc83190e95185e00b83790a3a5bca149c1371e35088e1dc861682f71e242e5805c82f30b448d0408f811e13e44dd8016811f0a3401e801706f230a457e808f051a005c1bc8179100a205495d8c5282f30a340bc8333066a304486382790b8d05e6146852d189a005c1c88c1b2cb63044368834d218e09e474a408f89f22dec03e8341073620643e3822302f1005e00b827d069601c4841882d011e0a4c00b827d00e20d3c4a38a1d0e3e1c6c9a3408f802e01c41a5920d247a54ac841827d08f1005e3c4817b002e023c3a7403b8f0a00ea1e6c01f0799197603c948c8b6b1ef42da406f82aa01ba32dc22114c9195e1a589ae842301c410844e989d21fea196c7650659096600e82588cab04c48a1464f80e256da005c3950015176e336916481c7176c07140d182620342149d12905250a9e00e82a68c830074335463f803a289a31ed12923a10e4e894839283db0fe40f6456387f2158a31bd12923f518ae03c901e8bff0a8456444798f76452a219c3790bfd))))) (q (q (q (ReplayFast.packedGroup 6 0x163c0cd90b3235e12ecc37408f811e057c27c80a522521e2c96a802903e2040c1fc8ec704060dbc7168265017e312431a8201223a1da40f6426586de00a496a8b5315f22d2c31a86c10f31080e01483f9026e080c5a98a0b0c6a211ca298f16840700a476383f9017e2dd4624807d0c6a4734a298e4a820707c4014808f02be1e2c96a8ec704064a84291822b017e25fc6208b751892260c081802a84572d4c57c8ae50d4e2d2a101c3b3166d07c696a82af235e0aac894878b1ef24664aa28478811f057c89492d52e9a005c297808f055e07a609b81b50006282c42341b5826e1994423408fa5aa5d3409b91291c56149429780a5011e0c7c3b4811103ce1994789419b915e476c2dd8187056e5bf42f58fe6830f290426590b282ef0abc00b416d90565bec6c3415f82be16ec122822b25aa027c894805d02da5d9c2f1977505c238ac5a1871f00061f3467e416d82be091496a8137013e3b2402e85bb225205dc715824500a22d146be816d23965f4a0bbc56f1e2905b65a28d731c0635f20afc15f25aa04dc3c580d70b85057e3c592d5254202bc1e48f1a814b1e2c96a828702be5d34122836f1c5a43f49509371056a061caa580a502da404a052c0a52d8d05b63c5815f25424dc487e827f033602bc8948e7908ae45a20afc15f00724b5409b816d08260fb4048416d82be00e496a81370d6602420afc28725aa519c0af82830e023b1c821817f3069057e96a878b2252057c2c788e902da035e06b8f1a82db250cabe88e928ce0a1c8ed8847088e112cc2586650d2a0ef20afc2830f1641a496a88e904fe44a43a992472a5a0da448340b182562032048c27f13f5022e7b5806388ae410a01cc039089e106c8598417083e3d3421e403981160244049815f082e106c894828302da00e413f912907f2100c031914b01622834a3c8939134239e4542416da1660fe48ed96f900a23d341a08f4080730a0c894809302be105c20d841f07f209fc8598ec70072100c13b816d0dba10f488e8e790bce080a0b6d835115e39e4942845682bf0aac0bb8f7282a7007451d4151941a452a023c3b7098611b4227847721e2448432881510556011c0208f730992393a0a8cf1b05560bfc7b940d78b32057a04ec09d1776053c6ab974d01ae0d0c6ae40d782a2410a000c0bf20c2022406a80d700021c120a8cc91167e058c19988e7102a47ac40e87bf029e355c04e8bbb00aa30bc34893c1243e0d3c1a48d5d19be3bb4133826502a218cc0a98aab1a59054e0a78d57013a2eec02a8c2f14922cfc5238163089e2054405881d0f7e10c499482cf25c905466ae8b3f029e355c04e8bbb00aa30bc11781f0813b0d0459f816311ce206c44b881d0f7e1e1482181530696337c0a28c9127820544682809d1a6610c4994943122260f9432e4151a086054c1a58cdf028a2cfc0b188e7102a08d464880d90f3e053c6ab878d02a213e40c581b5185e24146a8409d82a6054427c814f1aae0d4c04e8f7f185d02760b18b3f19224f0482181530696337c0a288e7102a08d406c879f013a1a448f58785029e355c5248a4709ca06bc0d580791aa207a4a998653265634b20a9cd5d06aa05460a88b3f02c61e141d1415182c632443488b3f11ce20548f5921f103220249e08785046a292452383a52e5a17e4309865302a21b7424f831b2649054659f81630f0a239c40c8d5d0ffe337c6488691102a47ac90f82631492291c0818d492bf60b1ca1188a5100634fc09486eb1b920c1a0a7c14f17760d040a78f3d2de9053e2d682d7029e05442968d491a7e2cfc0b1823d019a3414a948d51037e13e4aee8873103e16b489c91c106f20ccc126863f02da158405a807322f5054659f8163069a01cc0a88311192105462d6861b05fa15841a6814f225209040d08507019e0cfc0a881530ab2114469642fd869a01cc17e8cdf029e058c3c18b3f0666181406691c12f0e34146c88624869b0d342b084010c0a007422d82af313510061a685610b5a17f430d434d869a0ccc8e3434d8c3e058c3c18b3f047a2924523931506f221742da8c9085fb053c2d68155069a068416bc61b1dda4c520a7cd5d05ae0bf40a742d799ba32446ae81630f062cfc11e85ad1492291c34880d912e2471cbc383a501f60224b9693c1102a118c317863323d6202c16b82c2829f0c2c59f81631aba57f4436889722ee219c8f5823d1922036416198cb029e03cc02c85d3005a1fbc3d691bd01050e8e11b83a310321f1c4f2978687ff14848a943fb80aa362c0288b491b1208dc1a383ff1aca041433a83d70c5a109c29183fa87ff0154028906f07f735e46f7805c87e304a41a0850110e10fbe5f8812900510686120801d03410f2604f812b00b90efe12586110bf252cc3f086710fbd0eae31a869e81eb03d41a0848b17610e9e5788bf117e62fb447f8b968653147c1944373a166139cc37431988a643c2179c2f31ff90c4e1da908c861b115c7c142f5ade6349a170c379002e150a14bc39b103a1efcb7a8963272a2d1a134ce0d1c3d093e06b80f28447350c41c41cb85ea3ff20d3c0db01b24e64b6480fb171106963c3849b2de90646138915924e105fe25696aa82770d0481d40ab807a187c462406181564292023c41b008e018434b819311d2033cb3440f7a8aa16fa068c8cb29c21ed408240af815e) (q (ReplayFast.packedGroup 6 0x3a6074879f02ce03e4419421f81aa53620d9c235036605d2104c0c70d4617e43d2860f0c71031e3b0868d018d080e7a9977a84032c044cc8995140a31620f8c33309f214ac1a48cf1293505060a0864c83cb44b40f241eda0f6102c896900883d31e5c7ad41e584fe3d0a0bbd12d1e85044e03e8b63179d03de186905280cf019c13840ed999e334463e820f18d10186248806081c335fcb5f9242816b10d41ef80e32ad65f7424b84b1096615242c08dfb155d028607680f7003e2bc405a80e101422ba456b81af0c464a4a076c0f715ca03b40508ae90942128c4608ae681ef2bac07680e1016a2b5c993931501ee2bc2076caed0f0a02d456b80a115d25aacb24881d0fa6076457240e181422ba405a8ad70ad215d4575801f15e1028605a8ad701da2bc41c6811315d62bb456c86910a8223c447a953f25ae4b94858881d102a19cc33b866f108a47ac40580510b1a54cc57180e126764d0421680a1257e461c56e82d12819044e0768af1016a4c9c56b40ed803e2bac076805115ca02d456b811301ee2162076c01f15d644a438e80ed02ed044e0898aee8397164c894938b0b9502d60e5828d15e202d40f241cb816a2bac0bbcaef02262b9205acae5003e2bc41c481cb03d202d40bb8ae90ada16c419996ab14be17b20bbc591003e2bc405a898f02ed072e00f8af10e1e072a0f2c1e515c9072e56e81e915c905de57780b503d22b741c48aed2d56083c56d817720de54cc56f83ab00a105de2c8912902ee57c40284177819e05860df824302c208a42c885090e56156c07340b583d22b74387838915da1ddc57380b50cee01440f68aef0d82072c574953315c65aac34794f502ed07b605a8aed0cee254402841cb8ada0cdc92c40b595ce072c3c681e915ba1c3c1c48aed0eee1cdc45e88132c862ba4482852f25a602d402841cb83d22b74387838915da1ddc57786c10e6e22cc0e5887483d30e245768ad90d220794825805103d2481c57441e9837a0e3c9bb85910bfe53120f2c38905d62baa0e5c69115b102d656f83b90b062bb43bb8677016a213c426883d1172119439e97a50e7610b41bc8ae92fde2b7205acae715be13f41dc858315da19dc26984d70942128c08d8ae9016a20f445d873d06f20e2cc048ad6816b2b7c1dc858315da19dc396846708ca02d4216850925ee2b5c36c92e515b106864a395130896476a089c6dd0b5a044c29d85112229044e0f281b503d207b4439881f022654945c041138a22044c0d081e903da21ac0e596b1109a128410084d30af207c2100c11b09a208042ca911a840344a4028911b2242153418c41f183ce0fba0e5c1e903da21cc40f823d0226046c3bf8ffd03960bc41cf41e995e2245457885790a2216ba0d0c6dd0226046c28885ad034207a419c86e9115621bc0f68af1118a38ea0f6c511047a5dec48c8bf083d3144456d81e7174106869f588390a7e00e4207841506e5044e28881e503d2044c3f6886b10ce21cc42688a5107e207c26a81a1094207c40f6952515e107b62d686dd2a4a2fc40f68ba483e31b7428885ad0a7644520f6c8390db605849f5853f2d9a0ae20f4c1e50a2215e45788bf103cf0d0c49741e5836a144436e81e515ae2df4151892e83cb045cb7a41b5839a04ac14941a186721ba20cdd1cf140105de36084ff2b35036e06d868f0f0a08ec40e881510361efc422889711961234bca80750c2219cc33793250c721c2443f88750f261b141ee415782ae06820afc0930c3d00d601a906705120134703414d8d2208ec3c283a10fb242c440a85f9093e0a3a088d20d2979041629a82488207239c40e88452562194401694e1020a184402d85f901b620544058361208e20841678141029a0f9207bc379002d035e15b81868033476c00c8e98814b02bc09b408f84a6118c73b4027a2a62df200fc027003e16649578b5f004f023c96a90fd026e5f2c06b808f222a023c07b80a5004e48c43c585c5043e4b5487e81372f961584bf291290222483492584f3197a0e1c0814111811e029487e80f717b6009c91892d5026e5f2c2b097e506f2040c088883902330d44821410397b654fc11581e5197903de047802725aa43f4bf2810324625ac408c40a5804e023c05280f70e01029605292d5011e43f4bf2878b050a46c41e08f950207445409b845f22190296013808f21fa4b543c597e50b8a088405281372f96005c3a180f7078248c48948f79102257d207bc64b28a502960148177002e0de4a9f87010dfe18b4a298607082242ac36586d10aca004442984471f1a0c5a013d2d52252029404797cb21fa03dc081802725aa1e2c89480a5011e43f407b81030856108c30e82af0c923be2081c13705aa040c5ed820322d21acc0da4103957e07a207bc08f25aa43f409b82d500b9023e96a80f7026e023c08190b330de040c96a80f7026e057c8948e2b2d620c94c184103a5aa03dc09b9129246238ac0818111ad6257d2081c0471d8e4b5407b8137014a48c473494550ed2040c0af91291ee6447c86c910d1c9e0ea402d912129660efc3ef84a9017222c2081c08f02be02941fc83b921660f341e794530ed2177400981e7041212fa07bc78b1c5a163c95080af06de059404780a5020648c418f876902223da48678e450f6a03dc88f41038f164a8496a912902be023c1b78e2d015e) (ReplayFast.packedGroup 6 0x594c0e4803d106e476c02e8c170fee5bcc3e78d81102e4aea04bc09b031e00744b68a172ada44a4033847d0aaa16940f4806b831e00744b68a172ada182404b8183032a0aec23c836b015a01aca7c82470bba004204dc09b118e028c8948067055e22bc957805d01364e1c154803305663e2c23d80152079028e04d912900ce00ccbe29387014610540528483115e027c1c3882504e60dda052c09b224a4e1c8948067014a4ba2051c09b224a4e1c09b912900ce029432088af01450296241909505560542051c09b026e029404f805d0146349c2bd88ed20f1028e01997c503a9026e052912900ce13e400e9807013604c445781072902028a083c05106f223141a082f52dea0a5c03e8b46814700cc04d801d014a14e4271912900ce601c09888af00ba05ac08382850146158c04e4107a252601c02e8051068240f204dc3f900ce44a4c03801d039a00cc4a38131115e017408383df09c624348598ec707fa1ee404d90eb098e439a083c01d014a13e408d80e38a760a34060c0511a320d049078899103a051c43788fd1ae9029603380332f8a13e408d8019225202942988137300e04c412185c30ece1dcc00f88af00a20fecc1a823702da22641c48819027e410c40195b123e9029689480670182032c24180a481970aac9c38048818344a403380c1026222ba060c01d00ce007c894980700a208dc0198019306a05b440c880309f2046c12185c30ee6226409f855b0a7a0174271903d050a032c2b182c70b3a0c12033c033081e11c2019c03300ce0aa40604067809a00ce0338033026d037612e8f9d117e426a019c0e3029600ca065c2750cf604548fa403380ce038c0838275050a07cc1589285055e13e408d87a90066032c8cb8df8806729f419980331d5a023c6e48a711f45023e129808f026900ce1998a7d00665be406e90c880673cc47ad8f8100663e0a083c10708860aca11ac44904b9041e071806703e60ac4157820b01c6019c9428025286a11ec09c89e1020e214cc0b8bda83ef07dc62841f3807207ca071c0e330fd082e8118e930526118482941c7a45624b44ff8fb682131d5415d847b0023003c008829b04e1038e071827500ce042400f80170c7a427c1a8410980e2038c09882bb00ce082c02784430a1a4f244a39481020e04248ae90492006071c12184e9318611fc1e286690b121132084c06727920424221804f03ea385c2578e53302a125a105c275050a0a0c3d4820b0712109404e420b8f52387c83d8f47032737247cb418d87123342073c3891635038e033813681bb29c4b7c909a80cf03740c680e3003a019c46391250a6244a40c181951e9a0124159806b13ce285c0738637072261fa06ec0e300ce064c212806707f2038c1408641032a0acc06e823483d30e442c9987a8323332c7018cb8831b064c03380e304f21092071c1950886038c139914b02970edc01b40e388860654033841903260a24154915e80cf064c0ca80e3099a5f543f48443031a0a3c2ec914b051208940c18195003a019c8c0832d09ba007c29b40e3856a09e415b82b5032a0074463827301c614cc894860d029606442af85c704e10646024861b03210126157804908f6452a0c8d129224a0e5c0c882bb1d22042c137829a8297065415a827301c614cc89482b70c1a286c296801d118e44941c1861b0322042c23d914313ce052c50b4191a2963bc44f5414b80260894b2f819d097a1f2431b843f0f662a2a071c2b504e60adc0ca82b9055e0ac4071801f072214dcb6a8cdd0805038e15a82b90562183414f82af119e00744639125056e060c0ca8403072e3374071832d0a6e1e3c38884b523023a7437c9159142e1524b2f40e3815e113c15b829f003a231c89282b50326060c0ca8165072e33741b6832d096a038c193820b03d20bbc0a5805b1ec1038e0ca819124e2143cad08a1701c6597a15cc2b7003a0b4400f82b9015d0b4600e81952296042c8a19125056e0ad4894860d05760b44906971b04de0a6c10642d1803a065430d90d30b560ae62278e6a856f064c15a82790f510ad615a81932d510ad615a82b70572525c8b5828105a211bc05742d1832a431a15cc2b7050206540c1806b02160074299848b0aa244a48a1916b0706279cb208eed0c36285c249863723b62a1a15bc04d278501ae035939e856b064c0ca82b5051206549288193053a0aa415b8e131c3e337400b8432856f007415a82a9053a0ab40b282b70a66005c30d8433211a2a4c76c9063131616aa15bc01d032a0ad4154829d055a0aac928816519ba0ae492a8c15056d0ae60ca82b524a23374154829d055a0aac0b28433056f3b648318a93151e052a15ac281032a0aca149d5bd1bc10a3e00e818f1ee100662998525003214bc3c6855b286e3ce437e4019852614bc15a86f300e20ccc27c878d003e046c14785bb026e0e049b58b570032014468c88990696338a15ac131026d0a4e479828f87c204da0eac1dd051e11040ee828f1e865c5c149804d05da0752149d71705f25752147c28520e507761fc81dd225a38d2133c2811b65099670f840d20f507761db83f90129049609281dc849b01a481f40db81b65382124c03713f508d68948402845716542404221824606ca0dfc68f2321059e2c8801f2252033c969848326d614243b2850d1d2d03e60df85970499))) (q (ReplayFast.packedGroup 6 0x333c0af8c9a820b0e2c08292f91991041696b881d0fa620643e3838b162e08ec0828ccf06961b44109815502c504160768135172503b60768c690e5a05d40988cc911aa058c02a8157180d03b60b68093020a333c19e872d0262332402a8c072b72205c44f8819101205b418580ed10f6330c39481c903b632ec9c982c7033905b60b18175199e05b40154175ae9a1cb40ba8c07264e33220bac0cd00aa028c664416d8e5a1b745318131180e0154664416b8b060e2c05f8b4d2b71057e297878d0ef62c5c11d8951254211646038b9319860e2c091880082af333c01592d7102e227c1c58b170476254c28a875d1385055600f8cd1162e5d345c9802b024608b410a8174827b0e249e640a58c6a0d0c09240a381520dec09e80a9014a302c09896f302aa02740eb80a3172d055614896f2814b2c6c1be80a482a34c9c579413fa79a00aa09ec0a900560dfc175413b869629a2098c13b026102c6058802a824f54cc64240a9815231fc093813b18f604f45fb80551706320463e8347027e31c433b8358827f02a463f8c7d024e04ec63d813d17ee01545c18b07239631bc640950f02ce13e4291802b18f2060463b413d827e04f45c1413f960e31f40938c81261231c41c5822f015231fc09d8c7b028e31e42c6953312fa31cc5b18c6e827b049c64080a918fe04d6b2a802a824f31f40548c7f160e007c09a8c7a815304fc054813d190102a6054828d17ed04760b4811d024e03cc077824f043d04fe00f8c8102a204fc5fb4151960e4b5c40c881d0f8e1efc0a88c6f2e9a2e0c110802a82a32c1c63e930918e21e3411d852f08b231e40a3c097005502a6583801f015231ea09fc13f027a0a34640413f98fa007c3c6805519022e0c015838927b2274c40b8c77113e14949ed890518f104f663d838904724c52098c06919a5045e00b808d820e00ac0468c090af60e1c959408d8056041c66780fb003a0f4c64e83db066602341cc40fb81f6045c6048b9512be00aa07dc0fb022f045c16696f481f703ec0988b6c8277041c0348cd1026b13140f3408d826a023209cd03b000e3bd2098c1b50055041e58c80691636041c01541158a3623f2083c511068613ec57994ff0aee2d8458540d3a2520cf449a94fe80d301a458c823f2a4a20744378919005501a6034813101a60e2401092b32de606ec64e40d3859a01a45ca8ccf068224ba034c069022a03ec5c94069826208f400e806901a604e409a977b10e6207c04683991055023600e824102aa0234bab40d380d20ccc11e8779105624bc8e38359024a205439786df020d01a6069806902c61ff404985e91975034e00e8241047a04e409d8c6902aa5d5c039808d01a6497c9ff413b847a1b0c19e94c3005504e627c815f02ae322209ac0d31d66258427c80730be104c69938c09180e0456015823d0ef2144448c85792dea5bcc1f3977310ce1b8439881078d3621d207ac0071e35038e78f80cb800e36ca057c82d041a0382056cb9716da4c2402840a9802e0de4052cf630055028e289802a80f761f422b84611cfd01b61e384690165010602082a9050a01261db806c808301ec325828500f6106420e82811b66452c08580411ebe4f22020c2850502452c1638db300f6106489480492456181c13c8411083a0edc31680a305320a542c08e530c324cf43b980a50c3e159c054801f24ee04fc020907f19ae307460f8ecb0d4a2254404833d2ac902a620e807b0822012413c912924560a141408db32296028c14c8581052a394c30c933d076e02a43c740a5928e36ca051c10b009e167c09c409bb06a05fc763404985560a140248db2812f0e2c2c387b080f70a14796848880db0924c3f406b850a0a1c252806b07f2191c14082872faa115c54b40678c960a1453d98db05020a1c316832f027a04cc835877300cd01ae10d8e1280cf019c03583412076384c285807d16b101ae28e813a80cf019c5f48be100d62fc2033c0a100ce2fb45c883890939019e0508067172e2e34035c3890a065bca033c8c5283e60ec44e85e1103e0e2495d405b8c960a1453d8163173204f4099809d118a0e2495d834101422ed403d8b84806703d400cc0f1231a421ca8b805b1f45001e036809b000e156c01997c5012e006415492850a4e3b3a00cc09700da001c01980192252026c2dc8067014602949698137019602b403540a5815e60d482140a3a252026c033844f144a60c204bc06d000e00cc00c91290136019cbe28531250a04dc2cd81fd3062007cc1a8fa507f501b6003801f00660064894809b00ce5f149c388f30262166c2c8827d04220a147e391db1cae41742ce838907f5001e04d8033012e04dc0fa80a50d32001c275806d0a760d2c05140a5814a026c04b813703fa251c03380330236429489484f909220f7c23e91db01c5029604d8097250a028c052827d091d029604b9129013604dc0b5893f006614e427586990a7e07f40f581f5250a019c026847b0576193cb2f84df092a0fa425340a38136025c942915f009a61fa04bc0a3012e44a40338033014a02b6030847c814b065415580488147025c00e88c7224a00cc052852b01461244a3a83f6814b025c00e91250066028c24894751d75028e04b8033044a065400e809b14c20ec47c582b2812f063c00e91290136158403384f9142e25b40d480970b46) (q (ReplayFast.packedGroup 6 0x95404bc00d2252000c1c18105001a44a400183832cc24aca001c0eb001a01dc3c280a90146005c001837915e606b40584077801a44a40638b0900ee2fe4993814f0706305495988590ad215ec0bd8c8a80ef031c006828d013a08e4063800d051a028c066921b17090036006813b018e01dc6468951190501de00681cd01d604f409d812300ee27344e48097172200ac9ec881d0f7e20643e3823b0a2e06cc08e8404812f003409d8c99019e04f409180c702720d3c066822b014e33045518561134d01de006813b0f1a01dc969815c80ef00ac075813d0f0a01f407a400d81d604f411d80c70272598495d8819103a1f1c3df800d00ee2fe4ba68b6d04ae06cc015407780560034075813d0476031c09c96612576206c44b8817113e207442287bf0fa62064426813b02461e1409585cf0b0e025c39e870b0e1205f40ef8673016e085c3af862701e601dc64189a91356322c8c3812680ef103420584d6801b03ac09e823b018e04e4b3092bb1036225c40b889f103a1efc3e981230f0a27344e48c8d180a00ac09585cf0b0e1cf438587090c4e475c97981df0ce618c405b80bb042e1f6c0798077001904f609d8b0b162a031c58481230272039c09e80a1046e0d049ec88190f8e04fc57989b900562c44094819e827f0d041f1802a827b1e34075878500aa14cc980802b15e61634095823110022c4a09dc12302762c540758677027a2bcc02a802b0142160c11b83890dc504f633b823105d104ee09180eb047600ac1c486f48247031c09c80eb02462c6c666809d04764aecba6881d172e1efc03e9141043200ac28b90bc8273007c58a80031919048e1bc8017199a031c1bc8017013a2c6cba68b9700fa03ac3c2802b01eb145c1a083a2818f03d40158139018e15e41c492b2818f04ec0638017027200ac07a8b970a26048a09dc0c7002e04e401580f503ae598495985790af6302a09cc13909c203d4063801701d604ec5c8813d10ae02b209ec78d018e005c5cb8139005603d411d85ef08b22db404b8b8e827704e401580eb01ea031c00b834102520fc44738819102e200c44f813d027e333465c83891df60c149ed8137058e33040f780a902760b24633413f81ea03ac1a088e71032202440187c700560fc409481390476031c00b864b0dba195c10e8cbf18c60e2409f814520f60c243ae81731c160c7209fc389100e3bec2b09413026d04f6075802b02520d0409c80c7002e1e1481d889906960514636838920ed04e601580eb01ea031c00b84f90a5e14d4294812317220fc465c412381d65bcc497838906822e5a07ac0c7002e03d458a8b1b0246075c09e80a0824703d458a80c7002e04160a88b1a81eb14bc32b8b05066a1e340638017163603d442b8af281eb03ac3c29649102e227c43d8b1308b20b4c58540c7818e041458a852f0cae2c14015813f16361e341bc80eb0f0a0cd407a838f15e608c42c3812b12f2200433b8b1308b22c2a07ac0c7020a04fc58d8b150a5e02a41cb870f03ae504c0508561100d031e082813f06f203ac3c28d17102e227c09c80c7071e02a438792150ac22374082802b018e0e3c05481d701d61e141bc8d171032200c3e3823b17220d04094819f2a7232e463385290275031e063974d020a04fc063802b027214bc11d80eb0f1a195c1bc80f502ae0cd41cb87851a2e205c44f93db0246325c40c880304ae13d2091c02b020a04fc09c837901d61e1468b8817113e031c29793db04761e3432b80f502ae1164601878d254214bc22c8105027e04e4075878506f2345c40c87c7047600ac3258097171e048c19d819f121232da0abcc5f17ea116404b8c64818f04140638c67069615145c8834106b505561eb95311949031e082813f027200ac1bc83f90dba151460289c9139a03ac3c28d171036225c40e87d3103220243e3823b1722048c27882cb067605140b980b7017606ac03a862b018e1e6c44292ab0fde082209fd129003e1ccc2a2828d0706319c5c88c05031602a209cc0eb0f0a0de468b8815101620743e98105005633343c6852f0cae31b409c80f51816327cbb38459254215846638b970246428209cc379071e241405493a3198d041601583790c9644a408292b32de615842bc857b09f2144c79f8b9703ae302a082c02b020a2c6c146854515e6257c050410580560de417540f581d608ec07a8c0b0cee473c37140f581d61e1468b819b103903b607587851a2e205c44f823b181619dc4ed86e318063b942b091c281d700ac0768cd1003e332458b80f51726041460384fb199e000c1a780eb02c5041607a8b9301da334400f8cc9051a007466783d306860f6c64d40f581da334400f8cc902ca257c07d828d180d03b658b823b01da2e4c0828c07027e03d41bc838f01521c3c1a093d910321f1c401802b0252067ca9c8807197631a42c1856d1936330c157953302c103d60768b930e5a03d40158ccf0a3206340948f1b000e422a07ac02b027e041460380ed17261cb458b823b0f1a04e41a58c690b4e0634094881701ea227c2f7890519360b146614139805604fc0768b9302520d0409c850108aa32ea09fc0ed1726332409ec13d005504160768b930716041409f8cc8820b03b45c9810518d20cecadc88190f8e2c5c0aa93550a2e00aa0aac0ed17260414634833b162e058c015965502d6) (ReplayFast.packedGroup 6 0x3400080232a1e00ac00385468047000c000834101d61e74011805716320ffc5844057801a007c000800300e6015c66991cb013901ce0018c9d2396320a02bc057000203ac11b80728047015c006801f0006000411b80eb0046334c64e80738dea00aa011c00d003e00041a080eb0f3a2064452823700462c6c585890300fe01cc5864023804600ac02b8001068203ac3ce8819114a200c3e382370a320c3c5178357146613bc55d824b296626c43b086bf0c66133c3ef4073800241bc01583571929008e006801f00020d0401180ea80af003400f800300020d04075966106f60e2407380a919a6472c8258c910047327c8898ca920de00ac1f88cbe801b01a40018001068203ac3ce88190f8e05940068057180a008c1e58073071201da039c003000205940068057162a472c646881d108a206403980750006003458a80eb09f22a04ba08155273901d6001807500ef2d840524075800600040b2800d01d6015c4e489cd10060d0411b89c309de2aec3b086bf0c66133c3ef94b3061e00aa039c003000205941a081188047000c0008165068204640348003000205940068c05193201cc03a8b15017202f40758341222632944e489cd00ae1e7440c88030f8e008c015820502860c3c51797710fca52ca03ac003000205940068c9922520de41bd8389015202941c981bd26a230dc8b68d470b2e3c3c9bb829d06a200ac16d81a101c101ce001800102ca003458a80eb0682444c6528069180a1e7440e87bf103203bc90e807300f201d410c80d500460d4403b800b2245008e001800106820594075802b040a008a03bc0030002059400689cd00ae2294404834106a2319c00586c302920404666905b15a101a60018001068203ac3ce881d0f7e1f4c0b2800d046e0e1c0908069162a01dc64c80bf24fe487203bc069000600040b2800d068203ac3ce881d0fa6031c0018069010e02940008165001a015c35389c9162a0d04075879d103a21143df82370f0a072c0d38ca51d8219d490e83e500ee54c2043c003000204d402b4069870e000c000834101d61e7440e87d3003e01a458c89d513b2334c98487c1193a3314a998ca716c6036a034c01f000204841c3834101d61e7440e88450f7e20643e382370d4e01a458d89dd197e59bc648906f1952610c1f295311196538403bc0b701760502034c1350003000c075878500d20004a9f8b6d054a02845ca800d10562e4440b801f113e2e5c056887b171e54cc2c6885f171100060348001003e598404680770462021a03bc01f2cc203ac5798c0b00ee2fe446a8bf5041e02a4076809f12fa15842c689a71805021e075878500d2000400f9661011a0d0c1ce881d0fa6021c0448c9f012e02c46634097803e2c6c07595330b1a32a44be8b630139022600f8b1b01d61e141a1839d103a1fd4500408781d61e140348001003e59840468343073a205c44f881910120c5443d80871616325c03b8c8311aa317c10780a903b632542f99392810f03ac3c28343073a205c44f887b1036225c04b808916262c342c6808712fa2c22044c0eb0f0a0d0c1ce8817113e21ec04b881b112e207442287bf1032200c40a8077014616344be89a913563214c2188cb01a2022405340a39946322ca9881bf012614c42eb409781d654cc589802b00ee380c645906f196d023600f800301d62c646048cd304764c2464e808d194e54cc0a38cc4811b1e1468b881b112e207442287bf0476235cc219531119612dc0df40018006000402bcccb011a04c2000c00301d60d0c0008107098a24ba000c069012e0d0c01e80eb0f0a2c544e689c9191a301447383871032207440a881710061efc44f80011932015c666887b198202240518ca51d82610c06880a7816e02ec074830881472c5400180b50145022610b834311ce205c44f881910060e1c3c28359024a022433786730c5e07440e790bb06121c2416c400191ce20743df8785000206ac05340578e5a01a46028b15068603ac02b8215035e0f9466081cb1949015e0348c05070e025c6468093019e02a41c88e1f0e5a0d0c0758b1511ce20743e989c9139a00f402b80cd1949015e473881d0f7e20644018815070e610c1f280d1016e02ec0748057060203fc38240cf8e5a0d0c0758b1511ce2054405881d108a1efc3e98069180a0e1c04b89c9139a00f40d680a71932033c65288d730864ac4a9888cb29c2040c32886110c6605e41ae40cf980a03360e580c7998202c60ec802a814f239c40e87bf0fa60e1c3c280bf023e000204bc34301d61e1404b9649103a21bc08a8b150b42152a04bd335180901a600180eb012e015403480a5072a48d40588343014e18d412640b1822e332a053c00300aa01a4052839501f200741e98343014e320c64594711919029e001805500d202941ca8241003a45b40498eff001609f4057802a814b04c4666406980aa000c075806919962c5403b8c8d012617a4051c1910055025e00180eb054a02845ca88e7102e227c0068b91003e2e5c1c4809702ba19dc1134097800600345c8801f172e03ac0b3802b27b62e3a03bc23b0149003607d8130800703ac006823f00060a3405180cd00ee025c9008873103e0e249ec92b30141025e006823900ef000c006828d0146033403b8b9706822592001c00d2252000c1c18097014e08e460540a7801a)))) (q (q (ReplayFast.packedGroup 6 0x19dc01f40438eda1da43108aad03f211fa011c02b04b639a411a87e50f6e1f7c8c1911f0056096c734803304d6512c7c4401380263b6c89f98111fb5004e78d802b224200ccc088e6d09550046006807100060104015825b129a39a411a87df23060a7c13a801100260d4429f830b081e00c2009c07100060104015825b129a39a411a87e50f6e13e436e8fcd069654b48e18023039a0e3c171812d05ca004c22785dd233a0fe4207803f801e3b6ca258fda804701c41cb83b506a617440114033805637742e98e8480633a047d44025872e505c1da4011801a01c400180410056096c4a68e69046a1f7c3c9829f04ea0ccc2b081f900220d4429f853b06460c8420784d909ee23241c7911f075e0cc46f14011800601c4020802b04b6253473482350fbe46e436e8fcd06961bdc106802502de61d40084025841a000c02082350fbe46e41c8801185c63abc55c812d021e12142498495089e630c1fc8659001f55dc751400d8006110c0314003800600340858655001e0044142827500e2006600c98312df1000e0018011004a5afcc2d4025801a003c008828504ea61a400cc02b217e432471b83711f39003e0078011801a000c008825b0056001c03882851eae09d4b5f90631c3e3bec7cb805930d204a48434011800e003414280030056096c3a2400f801a0a14021400d80060034085802b001e44a412d80e3003200fca5087e5002209e40e3802505420be4749905308c240346f040118006042c015800f2252096c144860d04de0422007c00f0006004413c8019007e096c8948a7d01c600ac12e87e5004a0be47098f8f20a640346f0951711de113c0b28fc11d8d00963d68e1f08123e5ca3090108023004412d800f0216000c894804300325be4227847b2286005420140199fc2418a008c007001f000c006c25b1b65000e018800f273e000c199811b06f20b1c1c7830510062064006400f8062001c00186b300060d2c1a48275050a0ccc0188007005604dca409285071e53e446482230bca0eec5f183f507b20202001c031053e0abc0018279123a0064003800f22d64e7ca4b835307f244a400880572df25c3c2308e9a801f000c00783f904f200c423d891d0032042c13c942300560abca5780072252096c53e825d0fca20a4012806f06a6015c008970f080e3a6a012c007026e4a140128a9d07761114a87805c801f000c13c9423061600c423d800f00560abca57891d000e44a412d8a7d0c5a006408d9497006650dca7c970f1d3603c41b280dd0c0623bc2048fd680af61a415780108067000c00c8031292e53e41b2835322520abc00898310785000e0188007005610ac0014011a1963ac4c088fc8800700c423d800f04b600ac144826f04e2096c01582890062001c8948f57055e52bc12e87df0fe611ec007804302c61834137801902160c9c00080110d2200cc1a987c907220e3c04e8137080605940fd903301561e3c30d89cb00061984b7c94d11bf900ce018825b00560a2423d80072252010c4648a690fce00cc09b809503f661a4b7c8741068a06c2019c02b04b6009410540198062001c894802b04b6015c13c864b0c8e29f402d916b273e08342f5835306ca019c23d800f071e04dc01981650afa61a4a1b801880670abc32580072252096c53e864704f200ac09b81650afa01a4a1b803280d33ee481098111d19019e018800700ae016c9cf916b0d6208340339213071e04da033c03100ae001c23d800f0c9600aca1b806b2ced016e3258279284604cc245806700b606da02bc01d0061010e0158aca80630abc034805700e200c4c3480432df101a602b8031050a01c40158acb00e601a4205911e80d300ac8e683c31f1637a2018c057050a015c864825b005600c40388a7d04ba1f7c8c1806904ea3c6c7588f9d00b209ac185820d216e0a7c1d680fd29323f22039c02b0f5101a60158e3680af00ac12d875b08ae44a407b90231d26118402b85cd0115015e230802b04b623bc4408293081660e424c9050808722bc8ed984d030d00ae14180630056410a01dcc510f061272015c04308f60bba011ce731e4a6044775401d800e1c02006c39b29ae0712005c0010d22024c02a801d048217a477f800d278a1e140058b6516b62c9c8e086c91032205440488752cb64e4c38383631661002e0498241003a3bfc2f4805500162c94ac28b208017024c120801d1dfe4f142f48055004600ac8b6800b072a09f40578b4e80574f1402a862920ea096427c83748047470440c88a52b0a008c5ae87c5041e13e412c8b2a80470e5406284f901a500360009129001a0ccc13e8023072a00ea011c001001a0ccc9e0828b0482007402a8023037a0e3cc3a8207298a23da011c0010d221e14006833312ae20548f5921f103a21bc9e0827d04760364894803b001a01543c7828504fa0ccc0498241003a3bfc89483f906f20abc01182e52f5a597482b8ab905c6124c0a992df0386158427c85b303e208cc6e240239cd20bdc41a95490bb60164a8b80831cfe1e9c04c81b8801b024c120801d1dfe18ec0f08961054e0aa455c890680071a4406c98c106224ef4943866f005a219c8f582c30582016476a87f9010500060018001068208dc075879d1032207445287bf108a01a4006801f00462bcc6048c0b2396240c5fc8c010a4641bc1f58bfc8047) (q (ReplayFast.packedGroup 6 0xa7c1cb856b08f6231c48e8015000633bc0fd832f0c6e43e200dc2a913f60046142800580220014007801c802344a4008800f208627cc83f400987120e1c5c04005a2520fe40078011000a002461b801b00020084155829d17460614130825f04e60c2c34896ab0166508c06c8029118a20ec62880130be216dc79094db10ce17e48f582c3093e2bd483f800713e500a61308ba32846097c1559129048641245ed86930b360f5416f8329306a013406b4021a252003c008987e802720ec46283f303c5002689480050022003c006827f05560a7400d8ba30546098412f8273013600240038bdb13e609ea004c0b3085610a4036800909da04dc15e801303a5000e001918c800b00441fc800f02ca006c01084f9007214c40f0803d0052001c1398001005e00b4185894913e6490c70f907b20c600147cb402da78a33e467b80d930761a44bbd8f210be2182c43385f9005a47ac90f80590c26020c3d387af230622142e983390c7100be014801b04e609840108039001e001c91982ab053a00440f08531007a13e40b283f9081e48c4227802f02220db44a4806d0b7a27cc189402f80024f1467c8cf701b260ec101977b1e423b1c4ce85f12aee219c2fc802d1f3e056c40587ab059e0e141d490648053003c00880cb00435ff4008800f004209fc0d1804508f6457a012c33502990086008800f0a0a0f4200dc00f208500460088039001e1c0415780110072003c821827f06f2024c5d180010042007c048814b0036008e0ff950f004660d200dc27711b6006a010d6ab0076061200dc39706ce0cac3b584dc80230aa40078011000e27ea008c011001e007c1bc870100360a24131800100420614b558c510d22036415f401b801e10ac0d183b700c900461548003001e0abc008802909f2001c29a852f0a520094029828908d639e42128eb908e609b400d86370906032423e855703f2124450f401b80360302012c0071cd21b7400780248053003c3808011855e0de4007802f002213e4018800100520084015c18503ee5aaa014cf57000e20ec1fc81650a560084015875b01ee01ecc3e8029093a0212018c00f00910046215802f001e0edc00882890002098c01b8030802300bc00781a30c3e143400883031de100c6001837902e239c405080d917d63d245f7402f801e00bc00385310a4601240158bdb004100be215800f219a07ec4fd9285009e11ec1af402b800618044834025881e00840018df31ede3b8c7ae915b2899008e001808e8043000c7a0401b80ba04a4028401987120dec5994013a0e2209a008c003004a3db2007c27d001b000c7b9400b8142014405f8b8100422dea004c57108720b7a001c00904b6000c1594009801a09d414280030056096c00580090022001c157800e8023000c1578ef2801f41ec1348f971c423722004c285001609d40388009000e00ac5658018801700341428275000600ac12d80090016001c83d82691f2e0dc482a400d80060bca005c14b00133fcc001c0030012012c12d800b001a11ec6d9400d8016000c00480470096010413a847b001d002e15780098012000c020800d04ea002c221800f8056096cb5f81c11c3e41ec13281928017000c12d894d1c69002600184430012003413a8003008201c4015825b1cd208d43ef87e523061eb4007830b00160fe47d6801100563ea41b88e4e80170034007834b061601c400180410056096c73482350fbe460c0058009053e09d4009822317c63eb2007c00d00e2000c020802b04b639a411a87e50f5a002c004827506a21b7400783f90022179c7d440119e3600ac89a8e65005e3eba007c00d00e2002c1a880090006010436e829f000209d41998011071e003c00d878d0065006e1e085df0036065a007d53f0056096c7348e4102c6003c06f400b80060c0c006834900120a7c038802b25be00c400f800b06a6008a018c00d00e2000c020802b04b639a411a87e31116002496f8349053e00cc0058031224100ce001835307220e3c0b791c3076a3f6489e98111dad008e7638fd530224482008c2e32a3e0b92005c39704822ae2004c379001a01c4199800300562534004834f069206240cc965d0f9608a400585c90a6200440728023230a1da403085b908fd008e298802b0b92015427c80411e3646cc040812b185a175460640119fa2597c17385dd27a1002e006800903120d24b2e8199045208341a7816500e2000c020802b04b6253473482350fc6222c14f84490022008c8908031127e002c1c7816f004a017a005c16500060e5c09690572f5a002c22784930e9a467c7e7403180061cb41c8812d089e2adc7ea40238006003400881892cba0664114820d02ca0104015825b2e361d9c3b789452f5a3f441c8838f02de5fcc1da805e80230624b2e819904521f2c038840f0ed21b4c322806100221d1c23f4011946a12543b84009801a01c4001894d053e09d4008803f06a20024001830b008200ac12d8e69046a1f7c8c1803080270c2c001804106a60b6c16e801280130c2c0388003129a0ccc0018769089e103c020802b04b639a411a87e50f6e1f7c8c184f91e36010c0e680230012030c0198eda80874f945358a0b0a96199201fc071000601044a686dd1f9a0d2c37b89090a5e5974021801f0056096c73482350fca1edc78d91b3013a058c3329121039a) (ReplayFast.packedGroup 5 0x3154a048df50401002e00682a904fe000c0bb4009801a09fc154800f000a0784139800300120d0c19a96650916304a004c28103c90016001800f001a0aa400080052086058c5cc8bb9002e027400d877706822b7c5da8389101d00160068281053a0aac154827f001e000c002801f0016384c008801500fa00240098bac802b007cb5180190027090c7fc804d24f5002e0068261050209fc001800b13e6001cbea8aca8017004c00682a900165aac0078273174600041a081850d220aac130825f055a0a740598005003e0a0483d863517e6044c6ca8677306a10e421b855c8027003413f8e4e800b002c0068281055209fc0078003118a00147098011002630dc00a838712e21f440138b7e802b231403e838712e21f44580915315fd004e006827f001e0014709800b002600547ef83a6800b23140058001001a09cc154800f00062e8c0c280052d563144a11869100fa2cb4755895912ba2814b79837b1755002e0068281053a0aac154827f001e000c00b800b08aa006c00e8e130022008403e838916d22d741f88b54804300245d682431ba649ea00ec017003a0d0419a8ba4803b0e240f2401b85022882005c00d0552005c000827f001e23140058e13002600540508bed17e2036434881a50749005603e896516cd004e001800f001a0aa41408389002309fc0f68e1280170034154801704be0004130828104e60a7415582ad04fe003c005801106820cd401a8ba480230e24000800f001a0aa415682ab053a09cc140826104be002c13f8265001a0aa41408273055609fc00780352009002e00b827f0016004470f826500260942008d6a31af6002417d8787025d002e00b827f0022002cb51807d0011002e13f80170022099400980a1118a1decb79900525d6345c5f488a30166002c97684391799004e03e81690bda3fdc77d40118712387a002c18518a25aac5d180d928463aac2f8400380060a1c00240038006004c008800522520054140914b04f2042c00d82a1038e589200dc003000a004432591290026005414090431746452c08586490c860aec4a3829a802b0014009801104cd000e00282810022004c00280cb241636cc8a5810b0c9209e4821800300de4ddc2b340038022452c00280cb0c9601041068002802700141408379000a0044325862d0002005482181850026007c46290b080270014008864b17460cbc000801b000e0abc02091290026008c09b4013ad56061462880130055005600282790036001c02080110c96410c00a8391003a043408581590007000c677401d80de0b8c1594015800a010400882af04f2410c00d80070c96482c30f86490c86))) (q (ReplayFast.packedGroup 2 0xaa413f800f000a078400180091dda387c04e800102c61a4412f826104e60a7415582ad007a002c8198cdd139602cc2b38a8b087617ec98a400b8006058c36e848b004a2c72004c00d04fe0aa4007828100120774b8b4009801a0a04004800b001a0aa400b801f04fe003c00281e100020a741a183872cc6) (q (ReplayFast.packedGroup 1 0x24006827f0552003c00281e104be09cc1568003000e000400b811119b9001e13f800b19ba409c00381fa8017091413f85331e0e44942a74001801a) (ReplayFast.packedGroup 0 0xf2086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38660 : (runProg 6 (evenMask 217) (s38660,get4 s38660 0) p38660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h40 h58 h84 h86 h88 h104 h106 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6649 u40 40) u58 58) u104 104) u122 122)
  have u95 := (R (R (R (R Z6650 u40 40) u58 58) u104 104) u122 122)
  have u47 := (R (R (R (R Z6651 u40 40) u58 58) u104 104) u122 122)
  have u111 := (R (R (R (R Z6652 u40 40) u58 58) u104 104) u122 122)
  have good : Claims4 f s38660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R (R Z7626 u58 58) u122 122),(R u1 Z3 1)⟩,⟨Z717,(R Z4460 u120 120),Z717,Z717⟩,⟨Z1826,(R Z5096 u87 87),Z1826,Z1826⟩,⟨(R u49 Z2548 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3794,Z7718,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4650 u106 106),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1975,(R Z5453 u87 87),Z1975,Z1975⟩,⟨(R u86 Z2789 86),Z6921,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3998 u72 72),Z7813,(R u1 Z423 1)⟩,⟨(R u26 Z1309 26),(R Z4766 u72 72),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2246,(R Z5669 u120 120),Z2246,Z2246⟩,⟨(R Z3121 u122 122),(R (R Z7130 u40 40) u104 104),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z594,(R Z4162 u106 106),Z594,Z594⟩,⟨(R u26 Z1506 26),Z4920,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2364,(R Z5811 u120 120),Z2364,Z2364⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7291 u58 58) u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7650,(R u65 Z29 65)⟩,⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1865 u104 104),Z5137,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2632 113),Z6834,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,Z7743,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4680,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,(R (R Z5481 u87 87) u106 106),Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6991 u58 58) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4036 u72 72),(R (R (R (R Z7832 u40 40) u58 58) u104 104) u122 122),(R u26 Z471 26)⟩,⟨Z1370,(R Z4832 u72 72),Z1370,Z1370⟩,⟨Z2262,(R Z5754 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3162 127),Z7163,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z614,(R Z4318 u87 87),Z614,Z614⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z4988 u120 120),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R Z2395 u106 106),(R Z5843 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3328,Z7366,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R (R Z7671 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R Z4580 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R Z5172 u106 106),Z1912,Z1912⟩,⟨(R u84 Z2682 84),(R (R Z6855 u58 58) u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3880,Z7763,(R Z270 u22 22)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4712 u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2137,(R Z5499 u87 87),Z2137,Z2137⟩,⟨(R u63 Z3024 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4087,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z4869 u72 72) u106 106),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2295,Z5774,Z2295,Z2295⟩,⟨Z3211,(R (R Z7231 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R Z4346 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1736,Z5023,Z1736,Z1736⟩,⟨(R Z2503 u111 111),(R Z5869 u120 120),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3399,(R (R Z7443 u58 58) u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z7695,(R u65 Z115 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4610 u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1943,(R (R Z5436 u87 87) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2738 113),(R (R Z6880 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3939,Z7791,(R u15 Z320 15)⟩,⟨Z1280,(R Z4742 u72 72),Z1280,Z1280⟩,⟨(R Z2214 u47 47),(R Z5618 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3080,Z7044,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),Z4118,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1470 u31 31),(R (R Z4895 u72 72) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2348,Z5790,Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R (R Z7264 u58 58) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R Z4368 u87 87),Z695,Z695⟩,⟨Z1797,(R Z5044 u120 120),Z1797,Z1797⟩,⟨(R u113 Z2529 113),Z6738,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z7573,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7633,(R u1 Z8 1)⟩,⟨Z721,Z4468,Z721,Z721⟩,⟨Z1833,(R Z5100 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2573 113),Z6807,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z176,Z3811,Z7724,Z176⟩,⟨(R u84 Z1020 84),(R Z4657 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5467 u87 87),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R Z2800 u120 120),Z6960,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4010 u72 72),(R (R Z7820 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R Z4803 u72 72) u87 87),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2250,Z5676,Z2250,Z2250⟩,⟨(R u63 Z3125 63),Z7134,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z601,Z4170,Z601,Z601⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z4958 u87 87),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2368,(R Z5815 u120 120),Z2368,Z2368⟩,⟨(R u127 Z3291 127),(R (R Z7306 u58 58) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7655,(R u65 Z34 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4504 u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1869 u104 104),Z5153,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2636 113),Z6840,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R (R Z7748 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z4688,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2099,(R Z5487 u87 87),Z2099,Z2099⟩,⟨(R u49 Z2927 49),Z6996,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4044 u72 72),Z7838,(R u26 Z475 26)⟩,⟨(R Z1388 u95 95),(R (R Z4842 u72 72) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2276,(R Z5758 u120 120),Z2276,Z2276⟩,⟨(R u127 Z3166 127),(R (R Z7171 u58 58) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4329 u87 87),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4995 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2399 u106 106),(R Z5848 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3352,(R (R (R (R Z7382 u40 40) u58 58) u104 104) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,Z7680,(R u65 Z66 65)⟩,⟨Z811,Z4587,Z811,Z811⟩,⟨Z1920,(R Z5176 u106 106),Z1920,Z1920⟩,⟨(R u84 Z2689 84),(R (R Z6865 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u86 Z283 86),Z3884,(R (R Z7767 u58 58) u122 122),(R u86 Z283 86)⟩,⟨(R u26 Z1236 26),Z4720,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2143,(R (R Z5503 u87 87) u120 120),Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7023,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4098,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1428 84),(R Z4875 u72 72),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2318 u47 47),Z5778,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3223,Z7243,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z660 79),(R Z4353 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1754,Z5027,Z1754,Z1754⟩,⟨(R u49 Z2510 49),Z6713,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R (R Z7452 u58 58) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7702,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),Z4618,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,(R (R Z5440 u87 87) u120 120),Z1955,Z1955⟩,⟨(R u113 Z2745 113),Z6884,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z354,Z3958,(R (R Z7798 u40 40) u104 104),Z354⟩,⟨(R Z1286 u90 90),(R Z4746 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2223,Z5623,Z2223,Z2223⟩,⟨(R Z3094 u58 58),(R (R Z7067 u58 58) u122 122),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z579,Z4138,Z579,Z579⟩,⟨Z1480,(R (R Z4902 u72 72) u120 120),Z1480,Z1480⟩,⟨Z2352,(R Z5797 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R (R Z7272 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,Z4432,Z703,Z703⟩,⟨Z1808,(R Z5051 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R (R Z6747 u58 58) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7585,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R (R Z7642 u58 58) u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z727 15),Z4480,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1847,Z5123,Z1847,Z1847⟩,⟨(R u49 Z2597 49),Z6820,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3826,Z7733,(R u84 Z183 84)⟩,⟨(R Z1046 u22 22),(R (R Z4662 u106 106) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R Z5472 u87 87),Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6977,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4018 u72 72),(R (R Z7824 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1355,(R (R Z4807 u72 72) u87 87),Z1355,Z1355⟩,⟨Z2254,(R (R Z5690 u106 106) u120 120),Z2254,Z2254⟩,⟨(R u63 Z3136 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z605,(R Z4178 u120 120),Z605,Z605⟩,⟨(R u86 Z1535 86),(R Z4962 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2378,(R Z5821 u106 106),Z2378,Z2378⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7662,(R u1 Z38 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4512,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1894,Z5157,Z1894,Z1894⟩,⟨Z2653,Z6844,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R (R Z7752 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4696,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2121,(R (R (R Z5491 u87 87) u106 106) u120 120),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z7000 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z496,(R Z4062 u87 87),Z7844,Z496⟩,⟨(R Z1393 u95 95),(R Z4847 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2286,(R Z5765 u120 120),Z2286,Z2286⟩,⟨Z3186,(R (R Z7187 u58 58) u122 122),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z630 15),(R Z4335 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5014 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2476 u40 40) u47 47),(R Z5857 u120 120),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨Z3372,(R (R Z7397 u58 58) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R (R Z7686 u58 58) u122 122),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4593 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,Z5186,Z1929,Z1929⟩,⟨(R u49 Z2706 49),Z6869,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3899,(R (R Z7777 u40 40) u104 104),(R Z295 u72 72)⟩,⟨(R u26 Z1242 26),(R Z4728 u120 120),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2154,(R (R Z5507 u87 87) u120 120),Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R (R Z7030 u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4106,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z4886 u72 72) u106 106) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2328,Z5782,Z2328,Z2328⟩,⟨Z3227,(R (R Z7250 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨Z680,(R (R Z4358 u87 87) u120 120),Z680,Z680⟩,⟨Z1761,Z5035,Z1761,Z1761⟩,⟨(R u49 Z2516 49),Z6722,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3455,(R (R Z7471 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7708,Z139⟩,⟨(R Z969 u87 87),Z4632,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1959,(R Z5445 u87 87),Z1959,Z1959⟩,⟨Z2756,Z6896,Z2756,Z2756⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3973 u72 72),(R (R (R (R Z7802 u40 40) u58 58) u104 104) u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1291 26),(R Z4750 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2237 u111 111),Z5639,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3105,Z7102,Z3105,Z3105⟩⟩,⟨⟨Z585,Z4152,Z585,Z585⟩,⟨(R Z1495 u95 95),Z4911,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2356,(R Z5801 u106 106),Z2356,Z2356⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7276 u40 40) u104 104),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z708,(R Z4442 u106 106),Z708,Z708⟩,⟨Z1813,(R Z5055 u120 120),Z1813,Z1813⟩,⟨(R u113 Z2537 113),Z6755,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R (R Z7596 u58 58) u122 122),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7646,(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R Z4488 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1858,(R Z5131 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2621 113),(R (R Z6828 u58 58) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z7739,(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R Z4672 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5477 u87 87),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6985 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z455,(R Z4028 u72 72),(R (R Z7828 u40 40) u104 104),Z455⟩,⟨(R Z1363 u31 31),(R (R Z4811 u72 72) u87 87),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2258,Z5698,Z2258,Z2258⟩,⟨(R u127 Z3151 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z610,Z4183,Z610,Z610⟩,⟨(R u32 Z1619 32),Z4981,(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨Z2388,Z5837,Z2388,Z2388⟩,⟨Z3321,Z7354,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R (R Z7667 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4572,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1901,Z5161,Z1901,Z1901⟩,⟨(R Z2671 u20 20),(R (R Z6849 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z251,Z3876,Z7759,Z251⟩,⟨(R u86 Z1122 86),Z4704,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2130 u106 106),(R Z5495 u87 87),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2961 u122 122),Z7011,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4076,Z7849,(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1398 26),(R Z4862 u72 72),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2290 u106 106),(R Z5770 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3200 u58 58),Z7216,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4341 u87 87) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1723,Z5019,Z1723,Z1723⟩,⟨Z2492,Z5862,Z2492,Z2492⟩,⟨Z3380,Z7424,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R (R Z7690 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4600,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,(R Z5190 u120 120),Z1933,Z1933⟩,⟨(R u49 Z2719 49),Z6875,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3922,(R (R (R (R Z7781 u40 40) u58 58) u104 104) u122 122),(R u15 Z308 15)⟩,⟨Z1261,(R (R Z4736 u72 72) u87 87),Z1261,Z1261⟩,⟨Z2189,(R Z5610 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z7034,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4113,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z4890 u72 72),Z1465,Z1465⟩,⟨(R Z2343 u111 111),(R Z5786 u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3233 63),Z7255,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,(R Z4363 u87 87),Z691,Z691⟩,⟨Z1770,(R (R Z5039 u106 106) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2525 113),Z6728,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7485 u58 58) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z152,Z3769,(R (R Z7714 u40 40) u104 104),Z152⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4640 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1971 u104 104),(R Z5449 u87 87),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2776 u22 22),(R (R Z6910 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3978 u72 72),(R (R Z7807 u58 58) u122 122),(R u1 Z408 1)⟩,⟨(R u26 Z1299 26),(R (R Z4761 u72 72) u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2242,(R Z5650 u120 120),Z2242,Z2242⟩,⟨Z3117,(R (R Z7117 u58 58) u122 122),Z3117,Z3117⟩⟩,⟨⟨Z589,Z4156,Z589,Z589⟩,⟨Z1500,Z4916,Z1500,Z1500⟩,⟨Z2360,Z5806,Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R (R Z7286 u58 58) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z713,Z4452,Z713,Z713⟩,⟨Z1818,(R Z5092 u87 87),Z1818,Z1818⟩,⟨(R u49 Z2542 49),(R (R Z6763 u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,(R (R Z7613 u40 40) u104 104),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R (R Z7629 u58 58) u122 122),(R u1 Z4 1)⟩,⟨Z718,Z4462,Z718,Z718⟩,⟨Z1827,(R Z5097 u87 87),Z1827,Z1827⟩,⟨(R u49 Z2551 49),Z6790,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3799,Z7719,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4652 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1976 u104 104),(R Z5464 u87 87),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2796,(R (R Z6925 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z424 1),(R Z4000 u72 72),(R (R Z7816 u58 58) u122 122),(R u1 Z424 1)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z4767 u72 72),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2247,Z5670,Z2247,Z2247⟩,⟨Z3122,Z7131,Z3122,Z3122⟩⟩,⟨⟨Z595,(R Z4163 u106 106),Z595,Z595⟩,⟨(R u26 Z1507 26),(R Z4954 u87 87),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2365,Z5812,Z2365,Z2365⟩,⟨(R u63 Z3272 63),(R (R Z7292 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7651 u58 58) u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4498,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1866 u104 104),Z5148,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2633 113),Z6836,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,Z7744,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4682 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2084,(R Z5483 u87 87),Z2084,Z2084⟩,⟨(R (R Z2883 u24 24) u40 40),Z6992,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z472,(R (R Z4038 u72 72) u120 120),Z7833,Z472⟩,⟨Z1371,(R Z4833 u72 72),Z1371,Z1371⟩,⟨Z2273,Z5755,Z2273,Z2273⟩,⟨(R u127 Z3163 127),(R (R Z7166 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z615,(R Z4320 u87 87),Z615,Z615⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z4989,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R Z2396 u106 106),(R (R Z5844 u106 106) u120 120),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3335,(R (R Z7369 u58 58) u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R (R (R (R Z7672 u40 40) u58 58) u104 104) u122 122),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),Z4582,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R Z5173 u106 106),Z1913,Z1913⟩,⟨(R u84 Z2683 84),(R (R Z6856 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R Z272 u22 22),Z3881,Z7764,(R Z272 u22 22)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4714,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2138,(R (R Z5500 u87 87) u120 120),Z2138,Z2138⟩,⟨(R u63 Z3025 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4088,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z4870 u72 72),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2300,Z5775,Z2300,Z2300⟩,⟨Z3213,Z7233,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z657 79),(R Z4348 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,Z5024,Z1737,Z1737⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z5870 u120 120),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3420,Z7444,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R (R Z7696 u58 58) u122 122),(R u65 Z116 65)⟩,⟨Z917,(R Z4612 u120 120),Z917,Z917⟩,⟨Z1944,(R Z5437 u87 87),Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z6881,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3946 u106 106),(R (R Z7793 u58 58) u122 122),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z4743 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,Z5619,Z2217,Z2217⟩,⟨Z3091,(R (R Z7046 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z562,Z4120,Z562,Z562⟩,⟨(R Z1471 u31 31),(R Z4896 u72 72),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2349,Z5794,Z2349,Z2349⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7265 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z696,Z4422,Z696,Z696⟩,⟨Z1798,Z5045,Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R (R Z7577 u58 58) u122 122),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R (R Z7636 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z722,Z4474,Z722,Z722⟩,⟨Z1834,(R Z5101 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2577 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3813,(R (R Z7726 u58 58) u122 122),(R u84 Z177 84)⟩,⟨Z1023,(R Z4658 u106 106),Z1023,Z1023⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5468 u87 87),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2806,Z6971,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),(R Z4012 u72 72),(R (R Z7821 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z4804 u72 72) u87 87),Z1341,Z1341⟩,⟨Z2251,Z5679,Z2251,Z2251⟩,⟨(R u63 Z3126 63),(R (R Z7136 u58 58) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z602,Z4172,Z602,Z602⟩,⟨(R u32 Z1516 32),(R (R Z4959 u87 87) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2370,Z5816,Z2370,Z2370⟩,⟨(R u127 Z3293 127),Z7321,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7657,Z35⟩,⟨Z758,Z4506,Z758,Z758⟩,⟨(R Z1870 u104 104),(R Z5154 u120 120),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2645,(R (R Z6841 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R (R Z7749 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4690,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2105,(R (R Z5488 u87 87) u106 106),Z2105,Z2105⟩,⟨(R u49 Z2930 49),Z6997,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4046 u72 72),(R (R Z7839 u58 58) u122 122),(R u26 Z478 26)⟩,⟨(R Z1389 u95 95),(R Z4843 u72 72),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2277,Z5759,Z2277,Z2277⟩,⟨Z3175,(R (R Z7172 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),(R Z4331 u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5000,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2400 u106 106),(R Z5849 u106 106),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3353,(R (R Z7387 u58 58) u122 122),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R (R Z7681 u58 58) u122 122),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4588,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1922,(R Z5177 u106 106),Z1922,Z1922⟩,⟨(R u84 Z2693 84),(R (R Z6866 u40 40) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u86 Z290 86),Z3885,(R (R Z7768 u58 58) u122 122),(R u86 Z290 86)⟩,⟨(R u26 Z1238 26),(R Z4722 u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2145,(R Z5504 u87 87),Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R (R Z7026 u58 58) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4100,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1429 84),(R (R Z4883 u72 72) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2319 u47 47),Z5779,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3224 u122 122),Z7244,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z669,(R Z4354 u87 87),Z669,Z669⟩,⟨Z1757,Z5028,Z1757,Z1757⟩,⟨(R u49 Z2512 49),Z6714,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3445,Z7458,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R (R Z7704 u58 58) u122 122),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),Z4620,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1956,(R Z5441 u87 87),Z1956,Z1956⟩,⟨Z2750,Z6889,Z2750,Z2750⟩⟩,⟨⟨Z364,Z3959,(R (R Z7799 u40 40) u104 104),Z364⟩,⟨Z1287,(R Z4747 u72 72),Z1287,Z1287⟩,⟨Z2224,(R Z5634 u106 106),Z2224,Z2224⟩,⟨(R Z3095 u58 58),Z7078,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z580,Z4140,Z580,Z580⟩,⟨Z1490,(R Z4903 u72 72),Z1490,Z1490⟩,⟨Z2353,(R Z5798 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3253 127),(R (R Z7273 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4434,Z704,Z704⟩,⟨Z1809,Z5052,Z1809,Z1809⟩,⟨(R u113 Z2534 113),Z6752,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7586,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7643,(R u65 Z21 65)⟩,⟨(R u15 Z728 15),Z4482,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,Z5126,Z1848,Z1848⟩,⟨(R u49 Z2598 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3827,(R (R Z7734 u40 40) u104 104),(R u84 Z187 84)⟩,⟨(R Z1048 u22 22),(R (R Z4664 u106 106) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R (R Z5474 u87 87) u106 106),Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R (R Z6981 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4022 u72 72) u106 106),(R (R Z7825 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1356,(R (R Z4808 u72 72) u87 87),Z1356,Z1356⟩,⟨Z2255,(R Z5691 u106 106),Z2255,Z2255⟩,⟨(R u63 Z3137 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z606,(R Z4180 u120 120),Z606,Z606⟩,⟨Z1536,(R (R Z4963 u87 87) u120 120),Z1536,Z1536⟩,⟨Z2382,(R Z5822 u106 106),Z2382,Z2382⟩,⟨Z3318,(R (R Z7346 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7663,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4556,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1896,(R Z5158 u106 106),Z1896,Z1896⟩,⟨Z2658,Z6845,Z2658,Z2658⟩⟩,⟨⟨Z244,Z3873,(R (R (R (R Z7753 u40 40) u58 58) u104 104) u122 122),Z244⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4698 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2122,(R (R Z5492 u87 87) u106 106),Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z506 u90 90),Z4070,(R (R Z7845 u58 58) u122 122),(R Z506 u90 90)⟩,⟨Z1394,(R Z4848 u72 72),Z1394,Z1394⟩,⟨Z2287,Z5767,Z2287,Z2287⟩,⟨Z3197,Z7191,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z632 15),(R Z4336 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5015,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2477 u47 47),Z5858,(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨Z3373,Z7411,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3718,(R (R Z7687 u58 58) u122 122),Z87⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4594 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1930,(R Z5187 u120 120),Z1930,Z1930⟩,⟨(R u49 Z2707 49),Z6870,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3902,(R (R Z7778 u40 40) u104 104),Z300⟩,⟨(R u26 Z1245 26),Z4730,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R Z2157 u58 58),(R Z5508 u87 87),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3056 127),Z7031,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4108,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R (R Z4887 u72 72) u106 106),Z1447,Z1447⟩,⟨Z2329,(R Z5783 u120 120),Z2329,Z2329⟩,⟨(R Z3228 u122 122),Z7252,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z688,(R (R Z4360 u87 87) u120 120),Z688,Z688⟩,⟨(R Z1762 u106 106),(R Z5036 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2518 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R (R Z7472 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7710,Z141⟩,⟨(R u88 (R u84 Z997 84) 88),Z4634,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1967,(R Z5446 u87 87),Z1967,Z1967⟩,⟨Z2764,Z6897,Z2764,Z2764⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3974 u72 72),Z7803,(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1293 26),(R (R Z4753 u72 72) u87 87),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2238 u111 111),Z5641,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3107,(R (R Z7106 u58 58) u122 122),Z3107,Z3107⟩⟩,⟨⟨Z586,Z4153,Z586,Z586⟩,⟨(R Z1496 u95 95),Z4912,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2357,Z5802,Z2357,Z2357⟩,⟨Z3264,(R (R (R (R Z7277 u40 40) u58 58) u104 104) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z709,(R Z4444 u106 106),Z709,Z709⟩,⟨Z1814,Z5056,Z1814,Z1814⟩,⟨(R u113 Z2538 113),(R (R Z6757 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R (R Z7604 u58 58) u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7647,(R u65 Z25 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4490,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1859,Z5134,Z1859,Z1859⟩,⟨(R u113 Z2622 113),Z6829,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R (R Z7740 u58 58) u122 122),(R u1 Z201 1)⟩,⟨(R Z1075 u87 87),Z4674,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5478 u87 87) u120 120),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2860,Z6987,Z2860,Z2860⟩⟩,⟨⟨Z459,(R Z4030 u72 72),(R (R (R (R Z7829 u40 40) u58 58) u104 104) u122 122),Z459⟩,⟨(R Z1364 u31 31),(R (R Z4812 u72 72) u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2259,Z5704,Z2259,Z2259⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7157 u40 40) u58 58) u104 104) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z611,Z4184,Z611,Z611⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z4982,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2389,(R Z5839 u106 106),Z2389,Z2389⟩,⟨Z3325,(R (R Z7355 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R (R Z7668 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4576,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1905,(R Z5162 u120 120),Z1905,Z1905⟩,⟨(R Z2672 u20 20),Z6851,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z258,Z3877,Z7760,Z258⟩,⟨(R u86 Z1127 86),Z4706,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2131 u106 106),(R (R Z5496 u87 87) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4084,(R (R Z7850 u58 58) u122 122),(R (R Z510 u90 90) u106 106)⟩,⟨(R u32 Z1400 32),(R (R Z4865 u72 72) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2291 u106 106),(R (R Z5771 u106 106) u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3201,(R (R Z7220 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4342 u87 87) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1733,Z5020,Z1733,Z1733⟩,⟨Z2493,Z5864,Z2493,Z2493⟩,⟨Z3392,(R (R Z7427 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z7692,(R u1 Z92 1)⟩,⟨Z864,Z4604,Z864,Z864⟩,⟨Z1934,(R Z5191 u120 120),Z1934,Z1934⟩,⟨(R u113 Z2727 113),(R (R Z6877 u58 58) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3923,Z7782,(R u15 Z309 15)⟩,⟨Z1273,(R Z4738 u72 72),Z1273,Z1273⟩,⟨Z2191,(R Z5614 u120 120),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R (R Z7035 u58 58) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4114,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1467,(R Z4892 u72 72),Z1467,Z1467⟩,⟨(R Z2344 u111 111),(R Z5787 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z7256 u58 58) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,(R Z4364 u87 87),Z692,Z692⟩,⟨Z1788,(R Z5040 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2526 113),Z6729,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R (R Z7487 u58 58) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z154,Z3773,(R (R Z7715 u40 40) u104 104),Z154⟩,⟨(R u84 Z1006 84),Z4644,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1972 u104 104),(R Z5450 u87 87),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2778 u22 22),Z6913,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u72 72),Z7808,(R u1 Z414 1)⟩,⟨(R u26 Z1300 26),(R Z4763 u72 72),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2243,Z5652,Z2243,Z2243⟩,⟨(R Z3118 u122 122),(R (R Z7121 u40 40) u104 104),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z590,Z4158,Z590,Z590⟩,⟨(R u32 (R u26 Z1501 26) 32),Z4917,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2361,Z5807,Z2361,Z2361⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7288,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z714,Z4454,Z714,Z714⟩,⟨Z1820,(R Z5093 u87 87),Z1820,Z1820⟩,⟨(R u49 Z2544 49),Z6782,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,(R (R Z7615 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R (R Z7631 u58 58) u122 122),(R u1 Z6 1)⟩,⟨Z719,Z4464,Z719,Z719⟩,⟨Z1828,(R Z5098 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2568 113),(R (R Z6792 u58 58) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3800,(R (R Z7722 u58 58) u122 122),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4654 u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1977,(R Z5465 u87 87),Z1977,Z1977⟩,⟨(R u86 Z2797 86),(R (R Z6931 u58 58) u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4002 u72 72),(R (R Z7818 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R Z4800 u72 72) u87 87),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2248,Z5671,Z2248,Z2248⟩,⟨(R Z3123 u122 122),Z7132,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z599,(R Z4164 u106 106),Z599,Z599⟩,⟨Z1510,(R Z4956 u87 87),Z1510,Z1510⟩,⟨Z2366,Z5813,Z2366,Z2366⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7296,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7653 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1867 u104 104),(R Z5150 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2634 113),(R (R Z6838 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,Z7745,(R u65 Z225 65)⟩,⟨(R u86 Z1108 86),(R Z4684 u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2087,(R Z5484 u87 87),Z2087,Z2087⟩,⟨(R (R Z2884 u24 24) u40 40),Z6993,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4040 u72 72) u120 120),Z7834,(R u26 Z473 26)⟩,⟨Z1376,(R Z4834 u72 72),Z1376,Z1376⟩,⟨Z2274,Z5756,Z2274,Z2274⟩,⟨(R u127 Z3164 127),Z7168,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z616,(R Z4322 u87 87),Z616,Z616⟩,⟨Z1659,Z4990,Z1659,Z1659⟩,⟨(R Z2397 u106 106),(R Z5846 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3341,(R (R Z7376 u58 58) u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R (R Z7677 u58 58) u122 122),(R u65 Z64 65)⟩,⟨(R u79 Z791 79),Z4584,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1918,(R Z5174 u106 106),Z1918,Z1918⟩,⟨Z2687,(R (R Z6863 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u86 Z281 86),Z3882,(R (R Z7765 u58 58) u122 122),(R u86 Z281 86)⟩,⟨(R Z1155 u31 31),Z4716,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2140,(R Z5501 u87 87),Z2140,Z2140⟩,⟨(R u63 Z3030 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4092,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1410 26),(R Z4871 u72 72),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2314,(R Z5776 u120 120),Z2314,Z2314⟩,⟨Z3217,(R (R Z7237 u58 58) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),(R Z4350 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1750,Z5025,Z1750,Z1750⟩,⟨(R (R Z2505 u104 104) u111 111),Z5871,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3432,(R (R Z7446 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R Z7698 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z934,Z4614,Z934,Z934⟩,⟨(R Z1945 u40 40),(R Z5438 u87 87),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z6882 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3950,Z7794,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R Z4744 u72 72) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2218,Z5621,Z2218,Z2218⟩,⟨(R Z3092 u58 58),Z7048,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z565,(R Z4130 u87 87),Z565,Z565⟩,⟨Z1478,(R Z4899 u72 72),Z1478,Z1478⟩,⟨Z2350,Z5795,Z2350,Z2350⟩,⟨(R u127 Z3248 127),Z7268,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4424,Z697,Z697⟩,⟨Z1799,Z5046,Z1799,Z1799⟩,⟨(R u113 Z2531 113),Z6742,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7581 u40 40) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7638,(R u1 Z18 1)⟩,⟨Z723,Z4476,Z723,Z723⟩,⟨Z1838,Z5117,Z1838,Z1838⟩,⟨(R Z2593 u122 122),(R (R Z6817 u58 58) u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u84 Z181 84),Z3816,(R (R Z7729 u58 58) u122 122),(R u84 Z181 84)⟩,⟨Z1037,(R Z4659 u106 106),Z1037,Z1037⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5469 u87 87),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z2811 63),Z6972,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4014 u72 72),(R (R (R (R Z7822 u40 40) u58 58) u104 104) u122 122),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z4805 u72 72) u87 87),Z1343,Z1343⟩,⟨Z2252,Z5686,Z2252,Z2252⟩,⟨(R u63 Z3127 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z603,Z4174,Z603,Z603⟩,⟨(R u26 Z1519 26),(R Z4960 u87 87),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2376,(R Z5819 u106 106),Z2376,Z2376⟩,⟨(R u127 Z3296 127),(R (R Z7331 u58 58) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R Z7659 u58 58) u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4508,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z5155,Z1871,Z1871⟩,⟨Z2647,Z6842,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R (R Z7750 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4692,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2107,(R (R Z5489 u87 87) u106 106),Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6998,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,(R Z4048 u72 72),(R (R Z7841 u58 58) u122 122),Z481⟩,⟨(R Z1390 u95 95),(R Z4844 u72 72),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2278,Z5760,Z2278,Z2278⟩,⟨Z3177,Z7177,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4332 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5001,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R (R Z5850 u106 106) u120 120),Z2454,Z2454⟩,⟨Z3357,(R (R Z7391 u58 58) u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7683,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4590,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,Z5179,Z1923,Z1923⟩,⟨(R Z2694 u120 120),(R (R Z6867 u40 40) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z291,Z3886,Z7774,Z291⟩,⟨(R u26 Z1239 26),(R Z4724 u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2147,(R Z5505 u87 87),Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z7027,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4102,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1430,(R (R Z4884 u72 72) u106 106),Z1430,Z1430⟩,⟨Z2326,(R Z5780 u120 120),Z2326,Z2326⟩,⟨(R Z3225 u122 122),(R (R Z7247 u58 58) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z671,(R Z4355 u87 87),Z671,Z671⟩,⟨(R Z1759 u106 106),Z5032,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2514 49),Z6719,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z7460 u58 58) u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R (R Z7705 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u84 Z951 84),(R Z4624 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1957,(R Z5442 u87 87),Z1957,Z1957⟩,⟨Z2753,Z6893,Z2753,Z2753⟩⟩,⟨⟨(R Z374 u24 24),(R Z3963 u120 120),(R (R Z7800 u40 40) u104 104),(R Z374 u24 24)⟩,⟨(R u26 Z1289 26),(R (R Z4748 u72 72) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2235,(R (R Z5635 u106 106) u120 120),Z2235,Z2235⟩,⟨Z3096,Z7096,Z3096,Z3096⟩⟩,⟨⟨Z581,Z4142,Z581,Z581⟩,⟨Z1491,(R Z4906 u87 87),Z1491,Z1491⟩,⟨Z2354,(R (R Z5799 u106 106) u120 120),Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4436,Z706,Z706⟩,⟨Z1810,Z5053,Z1810,Z1810⟩,⟨(R u113 Z2535 113),Z6753,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R Z7587 u58 58) u122 122),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7644,(R u65 Z22 65)⟩,⟨(R u15 Z731 15),Z4484,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1852,Z5128,Z1852,Z1852⟩,⟨(R u49 Z2609 49),Z6823,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3828,Z7736,(R Z189 u72 72)⟩,⟨(R u86 Z1057 86),(R Z4666 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2022,(R Z5475 u87 87),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6982,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4024 u72 72) u106 106),(R (R (R (R Z7826 u40 40) u58 58) u104 104) u122 122),(R u65 Z450 65)⟩,⟨Z1361,(R (R Z4809 u72 72) u87 87),Z1361,Z1361⟩,⟨Z2256,(R Z5692 u106 106),Z2256,Z2256⟩,⟨(R u63 Z3139 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z607,Z4181,Z607,Z607⟩,⟨(R u86 Z1546 86),(R Z4964 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2383,Z5830,Z2383,Z2383⟩,⟨Z3319,Z7351,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7665,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R Z4564 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,Z5159,Z1899,Z1899⟩,⟨Z2664,Z6846,Z2664,Z2664⟩⟩,⟨⟨Z247,Z3874,Z7755,Z247⟩,⟨(R u86 Z1119 86),(R Z4700 u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2125,(R (R Z5493 u87 87) u106 106),Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z7006,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4072,(R (R Z7847 u58 58) u122 122),(R Z507 u106 106)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z4859 u72 72),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2288,(R Z5768 u106 106),Z2288,Z2288⟩,⟨(R Z3198 u58 58),(R (R Z7195 u40 40) u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4338 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5017,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2478 u40 40) u47 47),Z5859,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7688,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4595 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,Z5188,Z1931,Z1931⟩,⟨(R u49 Z2717 49),Z6871,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3903,(R (R Z7779 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1247,Z4732,Z1247,Z1247⟩,⟨(R Z2159 u58 58),Z5594,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3057 127),Z7032,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4110 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,(R (R Z4888 u72 72) u106 106),Z1452,Z1452⟩,⟨Z2330,Z5784,Z2330,Z2330⟩,⟨(R Z3229 u122 122),Z7253,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z689,(R Z4361 u87 87),Z689,Z689⟩,⟨(R Z1763 u106 106),(R Z5037 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2522 49),Z6726,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3458,(R (R (R (R Z7473 u40 40) u58 58) u104 104) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R (R Z7711 u58 58) u122 122),Z146⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4636,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1968,(R (R Z5447 u87 87) u106 106),Z1968,Z1968⟩,⟨Z2765,(R (R Z6900 u58 58) u122 122),Z2765,Z2765⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3975 u72 72),Z7804,(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1294 26),(R Z4756 u72 72),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2240 u111 111),(R Z5647 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3114,(R (R Z7111 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨Z587,Z4154,Z587,Z587⟩,⟨(R Z1497 u95 95),(R Z4914 u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2358,Z5803,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R Z7282 u58 58) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,Z4446,Z710,Z710⟩,⟨Z1815,(R Z5089 u87 87),Z1815,Z1815⟩,⟨(R u113 Z2540 113),Z6759,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,Z7608,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,Z7648,(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z4492,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,(R Z5135 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2623 113),Z6830,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,(R (R Z7741 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4676,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5479 u87 87),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2870,Z6988,Z2870,Z2870⟩⟩,⟨⟨Z463,(R Z4032 u72 72),(R (R Z7830 u40 40) u104 104),Z463⟩,⟨(R Z1366 u31 31),(R Z4828 u72 72),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2260,(R Z5706 u120 120),Z2260,Z2260⟩,⟨(R u127 Z3153 127),Z7159,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,Z4186,Z612,Z612⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z4984 u106 106),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2390,(R (R Z5840 u106 106) u120 120),Z2390,Z2390⟩,⟨Z3326,(R (R Z7361 u58 58) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R (R Z7669 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R Z4578 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1906,Z5163,Z1906,Z1906⟩,⟨(R Z2673 u20 20),Z6853,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z260,Z3878,Z7761,Z260⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R Z5497 u87 87),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),Z7014,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4085,(R (R Z7851 u58 58) u122 122),(R (R Z511 u90 90) u106 106)⟩,⟨(R u32 Z1401 32),(R Z4866 u72 72),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2292 u106 106),(R Z5772 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3202 u58 58),Z7222,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4343 u87 87) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1734,Z5021,Z1734,Z1734⟩,⟨(R (R Z2501 u104 104) u111 111),Z5865,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3395,(R (R Z7433 u58 58) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z7693,(R u1 Z102 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4606,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1941,Z5192,Z1941,Z1941⟩,⟨(R u113 Z2731 113),Z6878,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3934,Z7784,(R u15 Z314 15)⟩,⟨Z1274,(R Z4739 u72 72),Z1274,Z1274⟩,⟨(R Z2210 u47 47),Z5615,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3071,Z7041,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4115,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1468 u31 31),(R Z4893 u72 72),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2345 u111 111),Z5788,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3237 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R Z4365 u87 87),Z693,Z693⟩,⟨Z1789,(R Z5041 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2527 113),(R (R Z6730 u58 58) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7567,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3774,(R (R Z7716 u40 40) u104 104),Z159⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4646,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5451 u87 87) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,Z6915,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3990 u72 72) u87 87),Z7810,(R u1 Z415 1)⟩,⟨(R u26 Z1302 26),(R Z4764 u72 72),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2244,Z5663,Z2244,Z2244⟩,⟨(R Z3119 u122 122),Z7123,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z591,Z4160,Z591,Z591⟩,⟨(R u32 Z1503 32),(R Z4918 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2362,Z5809,Z2362,Z2362⟩,⟨(R u63 Z3269 63),(R (R Z7289 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,Z4456,Z715,Z715⟩,⟨Z1821,(R Z5094 u87 87),Z1821,Z1821⟩,⟨(R u49 Z2545 49),Z6783,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3540,(R (R (R (R Z7617 u40 40) u58 58) u104 104) u122 122),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R (R Z7632 u58 58) u122 122),(R u1 Z7 1)⟩,⟨Z720,Z4466,Z720,Z720⟩,⟨Z1832,(R (R Z5099 u87 87) u120 120),Z1832,Z1832⟩,⟨(R u113 Z2570 113),Z6806,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3810,Z7723,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4656 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1989,(R (R Z5466 u87 87) u106 106),Z1989,Z1989⟩,⟨(R u86 Z2799 86),(R (R Z6939 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4004 u72 72),(R (R Z7819 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R (R u26 Z1312 26) u58 58),(R (R Z4801 u72 72) u87 87),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2249,(R Z5673 u106 106),Z2249,Z2249⟩,⟨Z3124,Z7133,Z3124,Z3124⟩⟩,⟨⟨Z600,Z4168,Z600,Z600⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z4957 u87 87),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2367,(R Z5814 u120 120),Z2367,Z2367⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7300 u40 40) u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7654,(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R Z4502 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1868,Z5152,Z1868,Z1868⟩,⟨(R u113 Z2635 113),Z6839,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,Z7746,(R u65 Z227 65)⟩,⟨(R u86 Z1112 86),Z4686,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2089,(R Z5486 u87 87),Z2089,Z2089⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6994 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z474,(R Z4042 u72 72),(R (R Z7836 u58 58) u122 122),Z474⟩,⟨Z1382,(R Z4836 u72 72),Z1382,Z1382⟩,⟨Z2275,Z5757,Z2275,Z2275⟩,⟨(R u127 Z3165 127),(R (R Z7169 u58 58) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z617,(R Z4324 u87 87),Z617,Z617⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4993,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2398,(R (R Z5847 u106 106) u120 120),Z2398,Z2398⟩,⟨Z3351,(R (R Z7381 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7679,(R u65 Z65 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4585,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1919,(R (R Z5175 u106 106) u120 120),Z1919,Z1919⟩,⟨(R u84 Z2688 84),(R (R Z6864 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z282,Z3883,Z7766,Z282⟩,⟨Z1235,Z4718,Z1235,Z1235⟩,⟨Z2141,(R Z5502 u87 87),Z2141,Z2141⟩,⟨(R u63 Z3031 63),(R (R (R (R Z7021 u40 40) u58 58) u104 104) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4096 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1413 32),(R Z4872 u72 72),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2317 u47 47),Z5777,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3219,(R (R Z7241 u40 40) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z659 79),(R Z4352 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1751,(R Z5026 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2509 49),(R Z5872 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,Z7450,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7700,(R u65 Z126 65)⟩,⟨Z935,Z4616,Z935,Z935⟩,⟨(R Z1950 u40 40),(R Z5439 u87 87),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z6883 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3954,(R (R Z7797 u40 40) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1285 u90 90),(R Z4745 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2219,(R Z5622 u120 120),Z2219,Z2219⟩,⟨(R Z3093 u58 58),(R (R Z7052 u58 58) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z567,(R Z4132 u87 87),Z567,Z567⟩,⟨Z1479,(R Z4900 u72 72),Z1479,Z1479⟩,⟨Z2351,(R Z5796 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R (R Z7271 u58 58) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4430,Z702,Z702⟩,⟨Z1800,Z5047,Z1800,Z1800⟩,⟨(R u113 Z2532 113),Z6744,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7583,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7641,(R u65 Z19 65)⟩,⟨(R u15 Z726 15),Z4478,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1846,Z5118,Z1846,Z1846⟩,⟨(R u49 Z2596 49),Z6819,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z182,Z3817,(R (R Z7731 u58 58) u122 122),Z182⟩,⟨Z1038,(R Z4660 u106 106),Z1038,Z1038⟩,⟨Z2015,(R (R Z5470 u87 87) u120 120),Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R (R Z6975 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4016 u72 72),(R (R Z7823 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1349,(R (R (R Z4806 u72 72) u87 87) u106 106),Z1349,Z1349⟩,⟨Z2253,(R Z5689 u106 106),Z2253,Z2253⟩,⟨(R u63 Z3128 63),(R (R Z7144 u58 58) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z604,Z4176,Z604,Z604⟩,⟨(R u86 Z1534 86),(R Z4961 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2377,(R (R Z5820 u106 106) u120 120),Z2377,Z2377⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7342 u58 58) u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7660 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4510,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,Z5156,Z1873,Z1873⟩,⟨Z2652,Z6843,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R (R Z7751 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4694,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2108,(R (R Z5490 u87 87) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6999,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z4052,(R (R Z7842 u58 58) u122 122),Z486⟩,⟨(R Z1392 u95 95),(R Z4845 u72 72),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2285,(R Z5761 u106 106),Z2285,Z2285⟩,⟨Z3185,(R (R Z7181 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z622 15),(R Z4334 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2475 u40 40) u47 47),(R (R Z5851 u106 106) u120 120),(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨Z3359,(R (R Z7396 u58 58) u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R (R Z7684 u58 58) u122 122),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4592,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1924,Z5183,Z1924,Z1924⟩,⟨(R u49 Z2705 49),(R (R (R (R Z6868 u40 40) u58 58) u104 104) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z293 86),(R Z3895 u72 72),(R (R Z7776 u40 40) u104 104),(R u86 Z293 86)⟩,⟨(R u26 Z1241 26),(R Z4726 u120 120),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2151,(R (R Z5506 u87 87) u120 120),Z2151,Z2151⟩,⟨(R u127 Z3050 127),Z7029,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4104,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),(R (R Z4885 u72 72) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2327,Z5781,Z2327,Z2327⟩,⟨(R Z3226 u122 122),Z7248,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z676,(R Z4356 u87 87),Z676,Z676⟩,⟨(R Z1760 u106 106),Z5034,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2515 49),Z6721,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z7467 u58 58) u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7707,(R u65 Z130 65)⟩,⟨(R u84 Z952 84),Z4628,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1958,(R Z5444 u87 87),Z1958,Z1958⟩,⟨Z2755,(R (R Z6894 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3967,(R (R Z7801 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1290 26),(R Z4749 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2236 u111 111),(R Z5636 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3097 u58 58),(R (R Z7100 u40 40) u104 104),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z583,Z4144,Z583,Z583⟩,⟨(R Z1494 u95 95),Z4908,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2355,(R Z5800 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,Z4440,Z707,Z707⟩,⟨Z1812,(R Z5054 u120 120),Z1812,Z1812⟩,⟨(R u113 Z2536 113),Z6754,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R (R Z7590 u40 40) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R Z7645 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),(R Z4486 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1853,Z5129,Z1853,Z1853⟩,⟨(R u49 Z2610 49),Z6826,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3829,Z7738,(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),(R Z4668 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5476 u87 87),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2849 127),Z6984,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4026 u72 72),(R (R Z7827 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R Z1362 u31 31),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2257,Z5697,Z2257,Z2257⟩,⟨(R u63 Z3140 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z609,Z4182,Z609,Z609⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z4965 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2384,Z5833,Z2384,Z2384⟩,⟨Z3320,(R (R Z7352 u58 58) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R (R Z7666 u58 58) u122 122),(R u1 Z41 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4568,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1900,Z5160,Z1900,Z1900⟩,⟨(R Z2670 u20 20),(R (R Z6847 u58 58) u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z249,Z3875,(R (R Z7758 u58 58) u122 122),Z249⟩,⟨(R u86 Z1121 86),Z4702,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2128,(R Z5494 u87 87),Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4074,(R (R Z7848 u58 58) u122 122),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1397 26),(R (R Z4861 u72 72) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2289 u106 106),(R Z5769 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3199 u58 58),(R (R Z7201 u58 58) u122 122),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z643,(R Z4340 u87 87),Z643,Z643⟩,⟨Z1712,(R Z5018 u120 120),Z1712,Z1712⟩,⟨(R (R Z2479 u40 40) u47 47),(R Z5860 u120 120),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨Z3378,Z7423,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7689,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4596 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,Z5189,Z1932,Z1932⟩,⟨(R u49 Z2718 49),(R (R Z6873 u58 58) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3914 u87 87),(R (R Z7780 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1254,(R Z4733 u72 72),Z1254,Z1254⟩,⟨(R Z2162 u58 58),Z5597,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3061 127),(R (R Z7033 u58 58) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4112 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,(R Z4889 u72 72),Z1464,Z1464⟩,⟨(R Z2342 u111 111),Z5785,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3232 63),Z7254,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R Z4362 u87 87),Z690,Z690⟩,⟨Z1765,(R Z5038 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6727,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7482 u58 58) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z148,Z3767,(R (R Z7713 u40 40) u104 104),Z148⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4638 u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1969,(R Z5448 u87 87),Z1969,Z1969⟩,⟨Z2767,Z6907,Z2767,Z2767⟩⟩,⟨⟨Z406,(R Z3976 u72 72),Z7806,Z406⟩,⟨(R u26 Z1296 26),(R Z4759 u72 72),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2241 u111 111),Z5648,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3116,Z7113,Z3116,Z3116⟩⟩,⟨⟨Z588,Z4155,Z588,Z588⟩,⟨(R Z1499 u95 95),Z4915,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2359,Z5805,Z2359,Z2359⟩,⟨(R u63 Z3266 63),Z7283,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,Z4450,Z712,Z712⟩,⟨Z1817,(R Z5090 u87 87),Z1817,Z1817⟩,⟨Z2541,Z6761,Z2541,Z2541⟩,⟨Z3521,(R (R Z7611 u58 58) u122 122),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z7649,(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z4494,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1864,Z5136,Z1864,Z1864⟩,⟨(R u113 Z2624 113),(R (R Z6832 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,Z7742,(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4678,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2029 u111 111),(R Z5480 u87 87),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u40 40),Z6990,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4034 u72 72),(R (R (R (R Z7831 u40 40) u58 58) u104 104) u122 122),(R u26 Z465 26)⟩,⟨Z1369,(R (R Z4831 u72 72) u106 106),Z1369,Z1369⟩,⟨Z2261,Z5707,Z2261,Z2261⟩,⟨(R u127 Z3154 127),(R (R Z7162 u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z613,Z4188,Z613,Z613⟩,⟨(R u32 (R Z1629 u31 31) 32),Z4987,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2394,(R Z5841 u106 106),Z2394,Z2394⟩,⟨Z3327,(R (R Z7363 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R (R Z7670 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4579 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1911,Z5164,Z1911,Z1911⟩,⟨Z2681,Z6854,Z2681,Z2681⟩⟩,⟨⟨Z262,Z3879,(R (R Z7762 u58 58) u122 122),Z262⟩,⟨Z1142,(R Z4710 u120 120),Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R Z5498 u87 87),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),(R (R Z7017 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,Z4086,(R (R Z7852 u58 58) u122 122),Z512⟩,⟨Z1404,(R Z4867 u72 72),Z1404,Z1404⟩,⟨(R Z2294 u106 106),(R Z5773 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3203 u58 58),(R (R Z7226 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4344 u87 87) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1735,(R Z5022 u106 106),Z1735,Z1735⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z5866 u120 120),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3397,Z7441,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,Z7694,(R u1 Z104 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4608,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1942,(R Z5434 u87 87),Z1942,Z1942⟩,⟨(R u113 Z2732 113),Z6879,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3938,Z7788,(R u15 Z317 15)⟩,⟨Z1277,(R Z4741 u72 72),Z1277,Z1277⟩,⟨(R Z2212 u47 47),Z5616,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3079,Z7043,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z556 79),Z4116,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1469 u31 31),(R Z4894 u72 72),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2347 u111 111),(R Z5789 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3238 63),Z7262,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R Z4366 u87 87),Z694,Z694⟩,⟨Z1796,Z5043,Z1796,Z1796⟩,⟨(R u113 Z2528 113),Z6731,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R Z7571 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R (R (R (R Z7717 u40 40) u58 58) u104 104) u122 122),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4648,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z1974 u104 104),(R Z5452 u87 87),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u86 Z2788 86),(R (R Z6916 u58 58) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3992 u72 72) u87 87),(R (R Z7811 u58 58) u122 122),(R u1 Z420 1)⟩,⟨(R u26 Z1305 26),(R (R Z4765 u72 72) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2245,(R Z5665 u106 106),Z2245,Z2245⟩,⟨(R Z3120 u122 122),(R (R Z7127 u58 58) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z593,(R Z4161 u106 106),Z593,Z593⟩,⟨(R u32 Z1504 32),Z4919,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2363,Z5810,Z2363,Z2363⟩,⟨(R u63 Z3270 63),Z7290,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,(R Z4458 u120 120),Z716,Z716⟩,⟨Z1822,(R (R Z5095 u87 87) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2547 49),Z6784,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,(R (R Z7622 u58 58) u122 122),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38660 ok38660)
