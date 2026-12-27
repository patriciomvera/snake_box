import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s32560 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162383) (lf 1098981670956531760) (lf 155653)) (node (lf 103914386137229) (lf 954842291477512208) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399648939) (lf 1117009263874179148) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 666609713886167052) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3178813) (lf 8707800060372300988486) (lf 684626317392527492)) (node (lf 30239724199943) (lf 105563585609756) (lf 30239724199943) (lf 30239724199943)) (node (lf 126458200121478) (lf 1098955282677751820) (lf 126458200121478) (lf 126458200121478)) (node (lf 110016824868412175078228012) (lf 9002902897670079692812) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 26939175837705) (lf 3178869) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538124898317) (lf 1116985074618302504) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396716465226540220432) (lf 936857580520210502) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 139104933028083) (lf 8707773011286746021908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893331) (lf 116561118134339) (lf 10268893331) (lf 10268893331)) (node (lf 16443138213) (lf 1117010363385823276) (lf 16443138213) (lf 16443138213)) (node (lf 1794139) (lf 7674584199774221926408) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 7674755351953225105444) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3490073) (lf 1098993765584617520) (lf 872488965)) (node (lf 1319067) (lf 864776900562878488) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 105014501302310) (lf 68723570745373) (lf 68723570745373)) (node (lf 909415) (lf 7453223273088327909388) (lf 909415) (lf 909415))) (node (node (lf 11476787339) (lf 3457359) (lf 8707809073069113884752) (lf 11476787339)) (node (lf 1384489) (lf 963875883843239964) (lf 1384489) (lf 1384489)) (node (lf 128657491869899) (lf 860278799299035172) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194343) (lf 738671705970737172) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817673) (lf 3416479) (lf 114909770817673) (lf 114909770817673)) (node (lf 61026049777679) (lf 819750793317302316) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 945870277333106768) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896983) (lf 7674593222366639472676) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428896601853558792) (lf 684626313297985552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 1116998272382074926) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 8707628889501600137224) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345000124) (lf 828753594659766310) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 9002920936257845018680) (lf 1006706695)) (node (lf 12953329821) (lf 927825091356885016) (lf 12953329821) (lf 12953329821)) (node (lf 516151) (lf 891787499385962504) (lf 516151) (lf 516151)) (node (lf 925797) (lf 9002776796880513089548) (lf 925797) (lf 925797))) (node (node (lf 86321394720907) (lf 3359067) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168335525) (lf 105564390916136) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802504204) (lf 860285396503117862) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507192107217) (lf 8117333085738890510356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161191059) (lf 89619861962768) (lf 14161191059) (lf 14161191059)) (node (lf 26941189333009) (lf 1135007169977434156) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832804051) (lf 6272523563778688778248) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515448) (lf 846766893926055972) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107389979) (lf 7600815242275805528080) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 954868686601748538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492372788570325020) (lf 7453313342881852227592) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1958079) (lf 8707854085975643488294) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3178801) (lf 7748569363040101335100) (lf 1122313)) (node (lf 1351717) (lf 1080947480969445400) (lf 1351717) (lf 1351717)) (node (lf 15369674885) (lf 860278797688422412) (lf 15369674885) (lf 15369674885)) (node (lf 16040943819) (lf 7674674273965792755724) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3260771) (lf 5301985295) (lf 5301985295)) (node (lf 90068884532266470469812234) (lf 9297942731852075089960) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071971074416656582) (lf 108864469516336) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846332147) (lf 8117396136133673811988) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876947) (lf 10939367468) (lf 10268876947) (lf 10268876947)) (node (lf 11289920815357025861650) (lf 117653516156972) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248573974) (lf 6936642379230459625480) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 7748461263454904713252) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537319477269) (lf 1134986279256424464) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526441) (lf 1117009268706312276) (lf 12953526441) (lf 12953526441)) (node (lf 2105553) (lf 7748542312855034740744) (lf 2105553) (lf 2105553)) (node (lf 3195139) (lf 8707800044979138199594) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1062958370958917680) (lf 1106053)) (node (lf 8117414157133615939732) (lf 1134986279256686608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 1135024762163740748) (lf 102816351084699) (lf 102816351084699)) (node (lf 893029) (lf 7453151215494289850380) (lf 893029) (lf 893029))) (node (node (lf 756688309946753156) (lf 3162443) (lf 8707854103567829532742) (lf 756688309946753156)) (node (lf 88859811120682653817520134) (lf 963856087935975452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663561) (lf 81370236190740) (lf 663561) (lf 663561)) (node (lf 1135039063399416036) (lf 8707773006888699510796) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 26941055082509) (lf 9150512894450206359592) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948497) (lf 1062958370958917695) (lf 16174948497) (lf 16174948497)) (node (lf 16443662549) (lf 8707800032884510294036) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429642899) (lf 113260637044812) (lf 14429642899) (lf 14429642899)) (node (lf 12416491669) (lf 1135039055815114796) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825607806998102042) (lf 9002749773083725561864) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245757) (lf 9002920925262728740900) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 6936804531906789441586) (lf 2483134469)) (node (lf 1269911) (lf 6715371531134182948888) (lf 1269911) (lf 1269911)) (node (lf 106115557187741) (lf 860268901815189512) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449927719) (lf 8707601870102859120652) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3162451) (lf 9003074071839315427408) (lf 13624500363)) (node (lf 3288670247) (lf 1135012669683630108) (lf 3288670247) (lf 3288670247)) (node (lf 1053962173398212746) (lf 891802892548751396) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943791) (lf 7453223277486374420500) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 96218744414351) (lf 927837185984806956) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 1098992666073096272) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 9002758795676143108132) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 702640709660016656) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123407757334) (lf 7822347324439237607470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 846751500763267080) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 990883183661023270) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 9002947957855609290808) (lf 4764852231)) (node (lf 1319065) (lf 1080947480969183256) (lf 1319065) (lf 1319065)) (node (lf 1564855) (lf 990866690986729480) (lf 1564855) (lf 1564855)) (node (lf 925737) (lf 891789696731316236) (lf 925737) (lf 925737))) (node (node (lf 79174300680324) (lf 3539291) (lf 79174300680324) (lf 79174300680324)) (node (lf 828755251310133384) (lf 963862685005742120) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 945860936248999974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990160) (lf 891794094777827348) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161240211) (lf 89620667269148) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 1116994970222805036) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832804051) (lf 7305541231908302716936) (lf 14832804051) (lf 14832804051)) (node (lf 16712114361) (lf 945846087204601892) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698127515) (lf 9150341744470226436112) (lf 14698127515) (lf 14698127515)) (node (lf 66524279136297) (lf 113262583201868) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 8707691939896383438856) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 891806189405732906) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 8117513251714218213436) (lf 22541666230281)) (node (lf 10773348923201055662114) (lf 864783497901178908) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15302557828) (lf 891817738975625228) (lf 15302557828) (lf 15302557828)) (node (lf 15772246187) (lf 9002839847275296391180) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3178861) (lf 11745239183) (lf 11745239183)) (node (lf 837765199679471754) (lf 8855274917277769089064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071970524325265550) (lf 115455096930352) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315731) (lf 7674692292762348781588) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876933) (lf 138549404860460) (lf 10268876933) (lf 10268876933)) (node (lf 12550824083) (lf 138546787221548) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 7748299118475156291592) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 7305757420083579682852) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 9150368766067990708240) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 1080983770222166106) (lf 16711622825) (lf 16711622825)) (node (lf 942181) (lf 7748569334452799012872) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1062947375842476080) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1062960569982206000) (lf 1138823)) (node (lf 270363) (lf 9298113855443775946768) (lf 270363) (lf 270363)) (node (lf 9224227824150620029098) (lf 1135039055815114828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 8707529812508821061644) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3342667) (lf 9002947967751213940810) (lf 5033271307)) (node (lf 100616656707719) (lf 864786796436111388) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979623499) (lf 936853735786283028) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371817700) (lf 8707800028486463782924) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 59926672416781) (lf 9298113868637915480104) (lf 59926672416781) (lf 59926672416781)) (node (lf 63228026216531) (lf 1098987168514957382) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114389) (lf 9002956945263654748180) (lf 16712114389) (lf 16712114389))) (node (node (lf 7896026202252887867526) (lf 119852807847971) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16443220133) (lf 864793394713935918) (lf 16443220133) (lf 16443220133)) (node (lf 121510733373595) (lf 6936723444023752441864) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 9002947946860493013028) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 8707709980683172020280) (lf 11074084997)) (node (lf 1564823) (lf 8043537104443686584344) (lf 1564823) (lf 1564823)) (node (lf 139100906021021) (lf 738665112055087112) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 8117315066942334484492) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3342675) (lf 9003074078436385194076) (lf 24740957921293)) (node (lf 26940786647049) (lf 1080949679992700956) (lf 26940786647049) (lf 26940786647049)) (node (lf 59929625469003) (lf 990896932388569124) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 8707601874500905631764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 855780147877691534) (lf 1116988373152940076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970819895442) (lf 1062970471157170268) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880247) (lf 7305676355290286866468) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349897) (lf 8855139796094808195088) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 945830694041813000) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 8707691956389057855526) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 8707854095871248138296) (lf 10134560903)) (node (lf 303139) (lf 7822203197156533583896) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 1062924286098661384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742795) (lf 990868890009862156) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3277149) (lf 1171471) (lf 1171471)) (node (lf 101166412513416) (lf 1134999473395957800) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967755) (lf 105014769352746) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 990873288056373268) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 819747502097350696) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124826914795126824) (lf 116561118134316) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2007253) (lf 8117197971152999383048) (lf 2007253) (lf 2007253)) (node (lf 8389615707) (lf 7674647265562168016932) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 837748699420786704) (lf 14698111115) (lf 14698111115)) (node (lf 12416639145) (lf 131954281152588) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 8117414143935113560072) (lf 16980353181) (lf 16980353181)) (node (lf 17249050817) (lf 990885382684278826) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79790579942186610048679940) (lf 3408183) (lf 9003074060844199149628) (lf 79790579942186610048679940)) (node (lf 11342749829) (lf 7895963154052764991516) (lf 11342749829) (lf 11342749829)) (node (lf 6912860231) (lf 945860934504169484) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930637) (lf 8117414146134136815628) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3342701) (lf 11745222791) (lf 11745222791)) (node (lf 8633913991695749628042) (lf 954868685393788968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 134148203995184) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 7453376399873705295892) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 95668450983982) (lf 14295408773) (lf 14295408773)) (node (lf 8929061901273685835922) (lf 1117005965339246636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868629) (lf 6125057697579801018376) (lf 16711868629) (lf 16711868629)) (node (lf 68727732084797) (lf 8117414159328276348964) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280084) (lf 927847086018904080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184537) (lf 1135039060378615920) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 8117513223126915891208) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 936849882931986480) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 1062963868517138480) (lf 1335435)) (node (lf 221199) (lf 9150666003643397701648) (lf 221199) (lf 221199)) (node (lf 1548349) (lf 9298122896727891165262) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 738667307924226060) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3539277) (lf 8707854105766852788298) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 819740899189112860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 990873288258060308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 9002956940865608237068) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059465) (lf 3187075) (lf 114908697059465) (lf 114908697059465)) (node (lf 59927477723149) (lf 9298140890235679752232) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 990902975072010314) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298276040563618513108) (lf 747687701318516772) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 6198790635077291409424) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098981675520901284) (lf 954868685796442158) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1126020867820241098) (lf 6567806576947399835656) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104664395965) (lf 8707854084876131860516) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1155205) (lf 3490079) (lf 9002902921859335503928) (lf 1155205)) (node (lf 2214830097) (lf 783709901133545496) (lf 2214830097) (lf 2214830097)) (node (lf 16980091037) (lf 105012487651336) (lf 16980091037) (lf 16980091037)) (node (lf 8121098343) (lf 6936741460621285212172) (lf 8121098343) (lf 8121098343))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 9150666010240467468316) (lf 2751766537) (lf 2751766537)) (node (lf 51132727140365) (lf 1062939679261450276) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722499121) (lf 8117315071340380995604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570256915) (lf 756694357259911184) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959233624260750) (lf 954863182198259756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 1099008059235991647) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 8707628904894762926116) (lf 2039929) (lf 2039929))) (node (node (lf 6789122479188201341064) (lf 6715371526736136437776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135801968320663) (lf 954868686333313078) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788973043788) (lf 7748434226463977652232) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056431) (lf 7748542329347709157414) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 7748542341442337062972) (lf 13355835527)) (node (lf 1351843) (lf 837753098675372056) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 860268902083624972) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 7748434228663000907788) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 58827831877675) (lf 7600842277067709333544) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405666967695) (lf 1098971775352168490) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896979) (lf 7305739396888977145876) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182981046451145187346) (lf 1080956277062172707) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1466419) (lf 136352327729196) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 6272559592575707807752) (lf 16443416725) (lf 16443416725)) (node (lf 16980599019) (lf 6936804524210208047140) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 954842291477250064) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719513) (lf 1080977173152399438) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 7748524298456525225992) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 8707691958588081111082) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 8707773038774536716358) (lf 92918464454789)) (node (lf 30239724216359) (lf 9297915703657241051164) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883271) (lf 1062926485121654796) (lf 56630687883271) (lf 56630687883271)) (node (lf 110016824881924623630630988) (lf 7674737324360576057356) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 59926672416811) (lf 1116998271979421736) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965261) (lf 990895278289051708) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681428) (lf 9002902902068126203924) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3691192343) (lf 1116988376039227438) (lf 3691192343) (lf 3691192343)) (node (lf 16443187379) (lf 1117009263874179116) (lf 16443187379) (lf 16443187379)) (node (lf 2040021) (lf 6789140484234552836104) (lf 2040021) (lf 2040021)) (node (lf 68727329235005) (lf 7748524313849688014884) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 1080969473349779472) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624059232307) (lf 1080977167783411788) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 9003001974662858768392) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 1098979471933243440) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 936857579513495600) (lf 155655)) (node (lf 121508719730829) (lf 963849490866470928) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399648923) (lf 1135023662652096588) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 6789068428839538032652) (lf 1990819) (lf 1990819))) (node (node (lf 756683911430455428) (lf 3277117) (lf 9002947965552190685254) (lf 756683911430455428)) (node (lf 56628540203047) (lf 85767007600668) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575865442438) (lf 738671709124853780) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110016824881924623227781164) (lf 7674755338759085572108) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44531361882121) (lf 3195253) (lf 44531361882121) (lf 44531361882121)) (node (lf 59927477723179) (lf 1134999473396219944) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174948559) (lf 945864779774967878) (lf 16174948559) (lf 16174948559)) (node (lf 16712114419) (lf 9002920916466635718676) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893319) (lf 131954281152547) (lf 10268893319) (lf 10268893319)) (node (lf 12685090981) (lf 1080983764853276716) (lf 12685090981) (lf 12685090981)) (node (lf 51133398278219) (lf 7748371176069194350600) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 7748542328248197529636) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 1062970465587003440) (lf 1409359877)) (node (lf 1319063) (lf 702645109854011416) (lf 1319063) (lf 1319063)) (node (lf 1423171021246398492) (lf 860264503768612872) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 974951) (lf 7674584201973245181964) (lf 974951) (lf 974951))) (node (node (lf 13624270987) (lf 3539279) (lf 9002956978249003581520) (lf 13624270987)) (node (lf 26940786663461) (lf 981890282352754716) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593516682) (lf 765702102982148132) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194319) (lf 6789140490831622602772) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3441021) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 91277957943850287122169894) (lf 837765192095219756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605092925651) (lf 990906273405468735) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798679) (lf 7748380198661611896868) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330428900450345598984) (lf 7822104113566684741648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772796967) (lf 1135012670891589678) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 9002776794681489833992) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 846767993437683750) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 7748569360841078079544) (lf 2617319431)) (node (lf 1319069) (lf 954846689523761176) (lf 1319069) (lf 1319069)) (node (lf 516143) (lf 909801897895477256) (lf 516143) (lf 516143)) (node (lf 991333) (lf 801717702841729036) (lf 991333) (lf 991333))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 92364077367336) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 860288695038050342) (lf 1695823) (lf 1695823)) (node (lf 141303419347153) (lf 9002776801278559600660) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 783715955561054232) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 105565598990380) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745107) (lf 630578717843881992) (lf 1745107) (lf 1745107)) (node (lf 16712130805) (lf 891802890870849572) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361555) (lf 7822176171160722800656) (lf 10537361555) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 1080969476168351802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 7674674271766769500168) (lf 14832853205) (lf 14832853205)) (node (lf 1153058960071049406) (lf 9003001991155533185062) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 13745036271623) (lf 3211569) (lf 8117504244514963456060) (lf 13745036271623)) (node (lf 24741763391493) (lf 1116976278525280280) (lf 24741763391493) (lf 24741763391493)) (node (lf 1867988) (lf 765688908842614796) (lf 1867988) (lf 1867988)) (node (lf 16040943787) (lf 7748461250260765179916) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723237347941498886) (lf 3309923) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816082649227) (lf 864791195287994408) (lf 102816082649227) (lf 102816082649227)) (node (lf 936862535504150670) (lf 111063492804656) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662547) (lf 8707691946493453205524) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 131948911886371) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 119852807847980) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 7305577260705321746440) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 8117396144929766834212) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477261) (lf 864786795630805008) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 1135023667215827028) (lf 12953526425) (lf 12953526425)) (node (lf 1712289) (lf 8117477194329896861704) (lf 1712289) (lf 1712289)) (node (lf 3219847) (lf 8707854088174666743850) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 1098987168514752560) (lf 1138821)) (node (lf 8117414157133615939724) (lf 7896134284241535614992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001260109995) (lf 1080983764853276748) (lf 138001260109995) (lf 138001260109995)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 1138699) (lf 3244363) (lf 9003002008747719229510) (lf 1138699)) (node (lf 100617059377319) (lf 1080949679992438812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 891817739512496148) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 9002920912068589207564) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 59926672416805) (lf 8043735271623384268840) (lf 59926672416805) (lf 59926672416805)) (node (lf 131955422773392) (lf 1062958376529264710) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028069) (lf 9002947938064399990804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 116553870311459) (lf 12282159239) (lf 12282159239)) (node (lf 16443187365) (lf 1135043453861691436) (lf 16443187365) (lf 16443187365)) (node (lf 121510733439179) (lf 6272640657369000624136) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 7748569349845961801764) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 7748569357542543196210) (lf 2483200005)) (node (lf 1269903) (lf 864783497632743448) (lf 1269903) (lf 1269903)) (node (lf 139101174472891) (lf 666607518017028104) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 9002749775282748817420) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3227987) (lf 8707854110164899299410) (lf 1155085)) (node (lf 3825541159) (lf 927827290380402716) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140427) (lf 909817291058266148) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911055) (lf 7674584206371291693076) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 131403384971431) (lf 954858784151683116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970954121427) (lf 990907373118521426) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712130775) (lf 765702099828031524) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 864776900026007568) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957927) (lf 7896161322331974303790) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 891787497708060680) (lf 68725718605901) (lf 68725718605901)) (node (lf 974959) (lf 1062940778772693030) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 8117513249515194957880) (lf 4765048839)) (node (lf 12953329809) (lf 1116976278525018136) (lf 12953329809) (lf 12953329809)) (node (lf 1564847) (lf 990896930509520904) (lf 1564847) (lf 1564847)) (node (lf 991273) (lf 909804095509233676) (lf 991273) (lf 991273))) (node (node (lf 85771571798154) (lf 3178845) (lf 85771571798154) (lf 85771571798154)) (node (lf 101166412513444) (lf 981877083783659560) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929432590) (lf 990896932522786854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837136) (lf 909808493555744788) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161436819) (lf 92361929850915) (lf 14161436819) (lf 14161436819)) (node (lf 62125695672337) (lf 1135009369000722476) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916693) (lf 7453115184498247565320) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 990882084149395492) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627475) (lf 9297915697060171284496) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 116561118134348) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 9002839845076273135624) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050873) (lf 909820588183650346) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1677860873) (lf 3227955) (lf 9002956967253887303740) (lf 1677860873)) (node (lf 88255274378863047984037892) (lf 756690504405811228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302557828) (lf 891789698409218060) (lf 15302557828) (lf 15302557828)) (node (lf 1941613) (lf 7305757406889440149516) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3244397) (lf 13892722831) (lf 13892722831)) (node (lf 1053944579064422562) (lf 9150422822457658785832) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 120959097602096) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 7748479269057321205780) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295441557) (lf 819750800632234030) (lf 14295441557) (lf 14295441557)) (node (lf 16308986035) (lf 954876376337989676) (lf 16308986035) (lf 16308986035)) (node (lf 16577650839) (lf 8117233999950018412552) (lf 16577650839) (lf 16577650839)) (node (lf 2072701) (lf 7453331372673524531236) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 864791193677381648) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 1117012567241195610) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 8117504215927661133832) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1098976173398310960) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1098989367538040880) (lf 1204359)) (node (lf 270359) (lf 8043744265628499492880) (lf 270359) (lf 270359)) (node (lf 9224227824150620029082) (lf 1135043453861691468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 9002677717688710758412) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3375437) (lf 8117513259410799607882) (lf 2885804043)) (node (lf 100617059360903) (lf 783712102170083356) (lf 100617059360903) (lf 100617059360903)) (node (lf 50032947060747) (lf 936830092729516052) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554573168868) (lf 9002947933666353479692) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 33538124849165) (lf 8043744278822639026216) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618214931) (lf 936859779543466058) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664461525) (lf 8707854076080038838292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 119857706909772) (lf 1253401) (lf 1253401)) (node (lf 16443220117) (lf 8855274920576303972398) (lf 16443220117) (lf 16443220117)) (node (lf 138003407855819) (lf 8117315064743311228936) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 8117513238520078680100) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122437) (lf 3408159) (lf 7674737348549831868472) (lf 1122437)) (node (lf 1564815) (lf 8855193843688383250456) (lf 1564815) (lf 1564815)) (node (lf 12953559197) (lf 860278797419986952) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 8707610877302113878028) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670245) (lf 1116978477548535836) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688525) (lf 990882084351082532) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 1071961176664260774) (lf 1135002771930857516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970954113170) (lf 1062970465587028060) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577781943) (lf 7674611236765148987428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 9150287701274697891856) (lf 10805780617) (lf 10805780617)) (node (lf 135802102669479) (lf 9298239972726016966702) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995575837) (lf 990866690986606600) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 8117414160427787976742) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 9003002001051137835064) (lf 11208302727)) (node (lf 319523) (lf 8855220865286147522584) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1098953083654234120) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742763) (lf 1062926485121531916) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973579) (lf 3293533) (lf 1140973579) (lf 1140973579)) (node (lf 101166412497032) (lf 6862972514117985091624) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912858300559) (lf 891817740988891178) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986913395) (lf 1062930883168043028) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496389) (lf 105564391890984) (lf 15944596496389) (lf 15944596496389)) (node (lf 91882494582086001678942224) (lf 117660629778476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1745045) (lf 8707493781512778776584) (lf 1745045) (lf 1745045)) (node (lf 8389615675) (lf 7748434241857140441124) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 105562780303376) (lf 14698373275) (lf 14698373275)) (node (lf 12416639129) (lf 136352327729228) (lf 12416639129) (lf 12416639129)) (node (lf 1135028616763703452) (lf 8707709954294892953608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018097) (lf 1062942977795948586) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 7674755370644922777670) (lf 92918464454791)) (node (lf 15369314469) (lf 8043537106642709839900) (lf 15369314469) (lf 15369314469)) (node (lf 5302181895) (lf 945832893937762316) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930605) (lf 8707709956493916209164) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706439) (lf 3285391) (lf 13892706439) (lf 13892706439)) (node (lf 26941055131685) (lf 963875884648546344) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 891817741525762098) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867123) (lf 7674737328758622568468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7822122132367603810436) (lf 954858789453594670) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685090995) (lf 1135020364117164076) (lf 12685090995) (lf 12685090995)) (node (lf 14430150809) (lf 6272631650169745866760) (lf 14430150809) (lf 14430150809)) (node (lf 70926889558125) (lf 8707709969688055742500) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280076) (lf 954868683783176208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9150449853405433495704) (lf 1135043458425127032) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925349) (lf 8707809033486695284744) (lf 1925349) (lf 1925349)) (node (lf 3457287) (lf 945857082320945200) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 1098992666072973360) (lf 1335443)) (node (lf 188431) (lf 9298239956233342550032) (lf 188431) (lf 188431)) (node (lf 33539064438813) (lf 9150666041026793046100) (lf 33539064438813) (lf 33539064438813)) (node (lf 2007269) (lf 6789140486433576091660) (lf 2007269) (lf 2007269))) (node (node (lf 10403029131) (lf 3359055) (lf 9003002010946742485066) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 864793393505976348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233316286277107722) (lf 1062930883168428052) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 8707854071681992327180) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 1433647) (lf 9150666016837537234984) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1062960575552520266) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 6789149506826970382372) (lf 8121147495) (lf 8121147495))) (node (node (lf 84626873552489231146975240) (lf 684626311150501904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1098979476094877844) (lf 963875885051199534) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 990912328639266970) (lf 6789167505832317108232) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139104127525053) (lf 9003001990056021557284) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3522847) (lf 7748542339243313807416) (lf 1220741)) (node (lf 2214797329) (lf 819738698689380376) (lf 2214797329) (lf 2214797329)) (node (lf 1135012671898730652) (lf 860285394489851912) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 925799) (lf 7305676342096147333132) (lf 925799) (lf 925799))) (node (node (lf 81000833945388945089052676) (lf 3473751) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825606697) (lf 783718697226567720) (lf 3825606697) (lf 3825606697)) (node (lf 59928820162573) (lf 1098968476817285156) (lf 59928820162573) (lf 59928820162573)) (node (lf 8657969201) (lf 9002758786880050085908) (lf 8657969201) (lf 8657969201))) (node (node (lf 5570453523) (lf 89619861700624) (lf 5570453523) (lf 5570453523)) (node (lf 26941189365801) (lf 963870381587218476) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158293) (lf 5460866824533992112136) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147509) (lf 9002776810074652622884) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269787) (lf 6862945479326081286160) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1080969475899916342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839352759550854397980) (lf 8117369107938839773192) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056383) (lf 8117477210822571278374) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 8117477222917199183932) (lf 11208417415)) (node (lf 1368227) (lf 105563317436440) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 666609717040283660) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 8707664920497642422284) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 58827831894059) (lf 7822203205952626606120) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 105015306240048) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 7453313349478921994260) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981044251920580612) (lf 1080956277062393896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439284424723) (lf 138551351017516) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 666607514862911496) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 7305739405685070168100) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 963849490866208784) (lf 33537051025429) (lf 33537051025429)) (node (lf 136902151184567) (lf 1117005970171428942) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810641) (lf 8117459179931387346952) (lf 1810641) (lf 1810641)) (node (lf 17248952513) (lf 9002839863767970807850) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 9002920943954426413126) (lf 92919001325701)) (node (lf 30239321546759) (lf 783712100156801052) (lf 30239321546759) (lf 30239321546759)) (node (lf 126458200178887) (lf 1062954524816015372) (lf 126458200178887) (lf 126458200178887)) (node (lf 110016824881924623630630956) (lf 7748524300655548481548) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538124898341) (lf 1135012670488936488) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448785) (lf 1098981670956818492) (lf 5436448785) (lf 5436448785)) (node (lf 13724918087124272316500) (lf 7674755343157132083220) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 5838675991) (lf 5838675991)) (node (lf 12685041829) (lf 1135023662652096556) (lf 12685041829) (lf 12685041829)) (node (lf 1745049) (lf 6936714436824497684488) (lf 1745049) (lf 1745049)) (node (lf 68726792364093) (lf 8117459195324550135844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 1116998270368808976) (lf 103914386186381) (lf 103914386186381)) (node (lf 32439015923739) (lf 1135020364117164108) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 945859281344233520) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155659) (lf 3408145) (lf 945864778902454320) (lf 155659)) (node (lf 6936696433977169445004) (lf 1080943082922934288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399583387) (lf 981902372551442508) (lf 103916399583387) (lf 103916399583387)) (node (lf 1089999768121016482) (lf 6936642381429482881036) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 756688309476966532) (lf 3350935) (lf 8117513257211776352326) (lf 756688309476966532)) (node (lf 56628003266567) (lf 927827290380140572) (lf 56628003266567) (lf 56628003266567)) (node (lf 663623) (lf 860278798225293332) (lf 663623) (lf 663623)) (node (lf 139104396091627) (lf 7748542315054057996300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398541) (lf 3228021) (lf 44533509398541) (lf 44533509398541)) (node (lf 59926403964941) (lf 8043708250025619996712) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448465) (lf 990900782491205702) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 7748569341049868779540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 131954281570416) (lf 12282175639) (lf 12282175639)) (node (lf 12685090965) (lf 1117012562409111596) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608357357961242) (lf 8117306057544056471560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 8117477209723059650596) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 1098999263142838320) (lf 2483101701)) (node (lf 1319055) (lf 756688303235072024) (lf 1319055) (lf 1319055)) (node (lf 1423205656064000028) (lf 630578720997998600) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 843847) (lf 7748371178268217606156) (lf 843847) (lf 843847))) (node (node (lf 11476885643) (lf 3211601) (lf 8707854109065387671632) (lf 11476885643)) (node (lf 22542605918217) (lf 1080969474155085852) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656686538890) (lf 105014366699556) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194287) (lf 6936714443421567451156) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 91277957943850287122169870) (lf 105564793585708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 990906273606893648) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 8117315080136474017828) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 8855121781696298680336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 65424633258023) (lf 954858784151928878) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294605) (lf 801715503818473480) (lf 51133398294605) (lf 51133398294605)) (node (lf 9335178535360133824700) (lf 891803990382477350) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 8117504242315940200504) (lf 4764803079)) (node (lf 10805780625) (lf 963853888912719896) (lf 10805780625) (lf 10805780625)) (node (lf 1581247) (lf 936823495659749384) (lf 1581247) (lf 1581247)) (node (lf 991345) (lf 828739301008605196) (lf 991345) (lf 991345))) (node (node (lf 702640716170477700) (lf 3473755) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716168335497) (lf 927833887449907240) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 860290894061338662) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837136) (lf 828743699055116308) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161207443) (lf 89620667007004) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688721) (lf 954865381221548076) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416787) (lf 6789032397843495747592) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 909817289648767012) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361547) (lf 8043537100045640073232) (lf 10537361547) (lf 10537361547)) (node (lf 1515577) (lf 1116998273187381306) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 7748461248061741924360) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 828755793683021866) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1140924423) (lf 3244337) (lf 8707800054874742849596) (lf 1140924423)) (node (lf 55528357437477) (lf 756690502258327580) (lf 55528357437477) (lf 55528357437477)) (node (lf 1736836) (lf 105012756086796) (lf 1736836) (lf 1736836)) (node (lf 16846250187) (lf 8117396131735627300876) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 129205167055019) (lf 8855256902879259574312) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071971074416656526) (lf 114362027737136) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880275) (lf 7305757411287486660628) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 131952334995500) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 131948912148524) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 7453151213295266594824) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 8707691955289546227748) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 7822203192758487072784) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 1080981571198910550) (lf 16711688377) (lf 16711688377)) (node (lf 140752254009504) (lf 8707773004689676255240) (lf 140752254009504) (lf 140752254009504)) (node (lf 3227907) (lf 846774590507466800) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 945866977925742640) (lf 1204357)) (node (lf 8117414155484147122316) (lf 8855364976076177129488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001260109979) (lf 1135026961187029068) (lf 138001260109979) (lf 138001260109979)) (node (lf 827429) (lf 7748299120674179547148) (lf 827429) (lf 827429))) (node (node (lf 1006739467) (lf 3260747) (lf 7748569370736682729546) (lf 1006739467)) (node (lf 96218610196615) (lf 1116978477548273692) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 891794096455729172) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957302051044) (lf 7748569336651822268428) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 82209907429028706310520840) (lf 3252619) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 33538393350157) (lf 8855392010868080934952) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 1062958370959122502) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 8117513229723985657876) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 116559171977292) (lf 14429642887) (lf 14429642887)) (node (lf 16443187349) (lf 864791195690647598) (lf 16443187349) (lf 16443187349)) (node (lf 121510733439131) (lf 747672308155727880) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 8117504231320823922724) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 9002947954557074407474) (lf 9463472261)) (node (lf 1564827) (lf 756688305382555672) (lf 1564827) (lf 1564827)) (node (lf 12685107357) (lf 738665109907603464) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 747674507178983436) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 3277139) (lf 9003002015344788996178) (lf 24740957888523)) (node (lf 2751782921) (lf 954848888547278876) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162635) (lf 936838888822538276) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 7748371182666264117268) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155217544) (lf 3408255) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 131403384971407) (lf 963865983540641836) (lf 131403384971407) (lf 131403384971407)) (node (lf 981902380739747986) (lf 1062964968028889170) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130743) (lf 6789167521225479897124) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876937) (lf 702640711807500304) (lf 10268876937) (lf 10268876937)) (node (lf 101717107957911) (lf 8855392014166615818286) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 909801896485978120) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 6936804525309719674918) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79187223900077411688054791) (lf 3227943) (lf 8707809059874974351416) (lf 79187223900077411688054791)) (node (lf 1319057) (lf 864786796167675928) (lf 1319057) (lf 1319057)) (node (lf 106115557171361) (lf 990866691188293640) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605658701864) (lf 936825693676109836) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 85771370446980) (lf 3195229) (lf 85771370446980) (lf 85771370446980)) (node (lf 92919873962120) (lf 1080956277062205480) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644899552838074382) (lf 1062954526560845862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541456) (lf 936830091722620948) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 92363473387560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695639569) (lf 12885524524) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810645) (lf 7674476113383164837896) (lf 1810645) (lf 1810645)) (node (lf 1153058410315284664) (lf 1062939679261065252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 783705503087034384) (lf 14698111123) (lf 14698111123)) (node (lf 66524279021593) (lf 117660629778508) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353237) (lf 7674692286165279014920) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 936842186350526506) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2751602697) (lf 3309875) (lf 8707854098070271393852) (lf 2751602697)) (node (lf 10773348921001831055364) (lf 7600815248872875294748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 909804096918732812) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 7674692288364302270476) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222795) (lf 3260781) (lf 11745222795) (lf 11745222795)) (node (lf 1053937981793255562) (lf 105564391178280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465229) (lf 129755190755376) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 10537312389) (lf 10537312389)) (node (lf 102816619585683) (lf 963883575726948396) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108003719927611542) (lf 8707529810309797806088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732084845) (lf 7674692301558441803812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85835946946058649289785356) (lf 864793392700669968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115288604825) (lf 1135026965750710362) (lf 106115288604825) (lf 106115288604825)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 891813885987192880) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 945870276460675120) (lf 1335431)) (node (lf 270351) (lf 8855401004873196158992) (lf 270351) (lf 270351)) (node (lf 9224227824150619963546) (lf 8043744299713359953998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 6125057699778824273932) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3391821) (lf 8707809069770579001418) (lf 5033287691)) (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 945837291984273428) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 8117513225325939146764) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 59927477723173) (lf 9150548923247225389096) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026183699) (lf 945866978798223434) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549861) (lf 9003001981259928535060) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 131952334995532) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443023509) (lf 105564793831470) (lf 16443023509) (lf 16443023509)) (node (lf 120410684874907) (lf 8707610875103090622472) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224522429) (lf 8707809048879858073636) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 8117459206319666413624) (lf 10000375941)) (node (lf 855771900466610318) (lf 9150341748868272947224) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16980123837) (lf 860280996443275272) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 765688905688498188) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 31338833158153) (lf 8855401011470265925660) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 1062939679261188132) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194641) (lf 747678905225494548) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176664260750) (lf 105565330522156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1098999263142838335) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7748398213060121411620) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458905) (lf 756683905188560912) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669463) (lf 864793395250806838) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718556701) (lf 1062924286098276360) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 8707709970787567370278) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 9003074058645175894072) (lf 13355786375)) (node (lf 352291) (lf 864791194214252568) (lf 352291) (lf 352291)) (node (lf 9445602264933595545760) (lf 1098983321566609416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960491) (lf 1098955282677366796) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973575) (lf 3342685) (lf 1140973575) (lf 1140973575)) (node (lf 32438747504683) (lf 864786797241417768) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 936842187357421610) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679251) (lf 1098959680723877908) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 927833893154439208) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795094032) (lf 119859653066796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443482325) (lf 9002641686692668473352) (lf 16443482325) (lf 16443482325)) (node (lf 8255135803) (lf 8117369123332002562084) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 79169937834000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 138551351017548) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 9002857859474782650376) (lf 778331) (lf 778331)) (node (lf 2105593) (lf 1098971775351783466) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001325703) (lf 3473719) (lf 7748542346939895201862) (lf 92919001325703)) (node (lf 1026913085091496068) (lf 8855193845887406506012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912925767) (lf 990868890009985036) (lf 6912925767) (lf 6912925767)) (node (lf 62129722466349) (lf 9002857861673805905932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892968591) (lf 3375473) (lf 13892968591) (lf 13892968591)) (node (lf 33538393350187) (lf 981890283158061096) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465169) (lf 936846585403932722) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 8117459186528457113620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 963865988708352046) (lf 1237015) (lf 1237015)) (node (lf 12416606373) (lf 981901273039798316) (lf 12416606373) (lf 12416606373)) (node (lf 2040023) (lf 738665108900970504) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 9002857874867945439268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 963875883037933584) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 954876376337989708) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 9002956938666584981512) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 990893079265738800) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 729663413244969092) (lf 3424537) (lf 990907372917112880) (lf 729663413244969092)) (node (lf 516111) (lf 6198808653873847435288) (lf 516111) (lf 516111)) (node (lf 68723570860077) (lf 8855419057754612645974) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 6936714439023520940044) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3408207) (lf 9003074068540780544074) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 105563585871900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 1098983322371915796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 9003001976861882023948) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189349415) (lf 9298239969427482083368) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 1062960569982378058) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 6936723459416915230756) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330320810210796666888) (lf 6420151563962208682000) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1098981675118133396) (lf 981890283560714286) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1126020867820241050) (lf 6936741458422261956616) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131228) (lf 9003074047650059616292) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1351813) (lf 3178789) (lf 8117477220718175928376) (lf 1351813)) (node (lf 10805813401) (lf 105563317174296) (lf 10805813401) (lf 10805813401)) (node (lf 1564735) (lf 846751503112175624) (lf 1564735) (lf 1564735)) (node (lf 991335) (lf 8117333081340843999244) (lf 991335) (lf 991335))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670217) (lf 819747494782402600) (lf 3288670217) (lf 3288670217)) (node (lf 59929625468941) (lf 860280998456541222) (lf 59929625468941) (lf 59929625468941)) (node (lf 7583965233) (lf 765693303735009300) (lf 7583965233) (lf 7583965233))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 1080963973643681836) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327672045589) (lf 6051162634893771505672) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658034805) (lf 801730896981262372) (lf 8658034805) (lf 8658034805))) (node (node (lf 3959660571) (lf 864783497095872528) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 1116998272918945846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788973043740) (lf 9002812823478508863496) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023663) (lf 8117504232420335550502) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 8707773033276978577468) (lf 13355901063)) (node (lf 1400995) (lf 1080969473886650392) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 860277698176778252) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 9002812825677532119052) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239495) (lf 3195235) (lf 3154239495) (lf 3154239495)) (node (lf 90067113590792198824411146) (lf 8855220874082240544808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813078204559) (lf 105015708942384) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 7674674278363839266836) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 95668450738220) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 63225878470707) (lf 113254932774956) (lf 63225878470707) (lf 63225878470707)) (node (lf 12617996332616565440534) (lf 6567707497755597504520) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 7453313358275015016484) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025421) (lf 1080943082922672144) (lf 33537051025421) (lf 33537051025421)) (node (lf 101717107875993) (lf 963886881375436884) (lf 101717107875993) (lf 101717107875993)) (node (lf 2105565) (lf 8707754990291166740488) (lf 2105565) (lf 2105565)) (node (lf 2105537) (lf 8707709972986590625834) (lf 2105537) (lf 2105537)))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 7748569368537659473990) (lf 92919001391241)) (node (lf 56628540153895) (lf 819740897712635932) (lf 56628540153895) (lf 56628540153895)) (node (lf 117661570228358) (lf 1062926485121916940) (lf 117661570228358) (lf 117661570228358)) (node (lf 110016382146554406048989228) (lf 8117459182130410602508) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 3506545) (lf 26939175854093) (lf 26939175854093)) (node (lf 24741897609229) (lf 954855485617045544) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 909835989198389318) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798484) (lf 7748542319452104507412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838659591) (lf 100066497495094) (lf 5838659591) (lf 5838659591)) (node (lf 12685041813) (lf 981902372551442476) (lf 12685041813) (lf 12685041813)) (node (lf 2039961) (lf 7305649318299359805448) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658419804) (lf 8707755005684329529380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230797) (lf 1135012668878323728) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 963886874261880908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 6051198665889813790732) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 990895278289027120) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 990900775847247920) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 1116971880478769168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001394393259) (lf 1080981565829988428) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069))) (node (node (lf 756688309946753158) (lf 3547567) (lf 8707809067571555745862) (lf 756688309946753158)) (node (lf 88859811084653856798556166) (lf 954848888547016732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581641) (lf 105013292957716) (lf 581641) (lf 581641)) (node (lf 139104396091621) (lf 8117477196528920117260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538393350181) (lf 8855364989270316662824) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595473) (lf 990900776048754758) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549875) (lf 8117504222524730900500) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159251) (lf 131954281152579) (lf 12282159251) (lf 12282159251)) (node (lf 16443220153) (lf 1117024657037197356) (lf 16443220153) (lf 16443220153)) (node (lf 104576584825608357357895706) (lf 8707601867903835865096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 8707773020082839044132) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1099008059235991600) (lf 1409392645)) (node (lf 1564833) (lf 6420223625954293252120) (lf 1564833) (lf 1564833)) (node (lf 12953559227) (lf 666607515869544456) (lf 12953559227) (lf 12953559227)) (node (lf 843815) (lf 8117306059743079727116) (lf 843815) (lf 843815))) (node (node (lf 13624369291) (lf 3260753) (lf 9003002014245277368400) (lf 13624369291)) (node (lf 2751782949) (lf 1116998271174115356) (lf 2751782949) (lf 2751782949)) (node (lf 128657491845258) (lf 891817740586237988) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943823) (lf 7305649324896429572116) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 3539325) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91277957943850287122137102) (lf 95662612267052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 1062963868517261392) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 8707610890496253411364) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462601) (lf 6198808649475800924176) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 1080959575597350958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 828737101985349640) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872510601273245884) (lf 936839987327270950) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 8707800052675719594040) (lf 2617368583)) (node (lf 12953329817) (lf 981868287690637336) (lf 12953329817) (lf 12953329817)) (node (lf 1564859) (lf 945830694914506760) (lf 1564859) (lf 1564859)) (node (lf 8121098281) (lf 846753699786522636) (lf 8121098281) (lf 8121098281))) (node (node (lf 702640716170477700) (lf 3490139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101716168319113) (lf 954855485616783400) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 936853736994242598) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663541484) (lf 846758097833033748) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 783715955829489692) (lf 12013756563) (lf 12013756563)) (node (lf 26941055115281) (lf 1080966172666970156) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916693) (lf 6936606350433440595976) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 936838887815643172) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 8855193839290336739344) (lf 12550643867) (lf 12550643867)) (node (lf 31339772715033) (lf 1135012671696896058) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 8117396129536604045320) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 846770192460939306) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677795335) (lf 3309873) (lf 9002947960054632546364) (lf 1677795335)) (node (lf 10773096719422698307588) (lf 6420223628153316507676) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1867908) (lf 76972189679628) (lf 1867908) (lf 1867908)) (node (lf 16846250155) (lf 8707691942095406694412) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3211625) (lf 9731956871) (lf 9731956871)) (node (lf 129204361715851) (lf 864793394311282728) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071971074416623758) (lf 115461539381296) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880243) (lf 7453331363877431509012) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537345173) (lf 131948912074796) (lf 10537345173) (lf 10537345173)) (node (lf 16308953267) (lf 136347495530540) (lf 16308953267) (lf 16308953267)) (node (lf 16577650887) (lf 7674512142180183867400) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 9002839860469435924516) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 8855220860888101011472) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 1117010368217940054) (lf 12416524441) (lf 12416524441)) (node (lf 876645) (lf 9002920909869565952008) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 936846584397054000) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 990902974870536240) (lf 1335429)) (node (lf 8117414157133615890572) (lf 8855391997673941401616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7010609527555859234970) (lf 1117024657037197388) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 8117234002149041668108) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3293515) (lf 8117504252211544850506) (lf 2885787659)) (node (lf 127005338443943) (lf 1134992876326191132) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174317131) (lf 909808494965243924) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573168874) (lf 8117504218126684389388) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 59927477755949) (lf 9150539916047970631720) (lf 59927477755949) (lf 59927477755949)) (node (lf 50033618231379) (lf 1098987173548294214) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114405) (lf 8707809040083765051412) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429905047) (lf 117658683621452) (lf 14429905047) (lf 14429905047)) (node (lf 12684927125) (lf 7822239238048180518958) (lf 12684927125) (lf 12684927125)) (node (lf 138003542139083) (lf 6789149491433807593480) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 8707800041680603316260) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 8707809056576439468082) (lf 10000343173)) (node (lf 1237135) (lf 7822176175558769311768) (lf 1237135) (lf 1237135)) (node (lf 16980091067) (lf 860277697908342792) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 7674593209172499939340) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3293523) (lf 9003074072938827055186) (lf 42333143932939)) (node (lf 31339370061861) (lf 963856087936237596) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 945846088077295652) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 8117306064141126238228) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 1080959575597105196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639890) (lf 1098993765584724050) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880279) (lf 6936741473815424745508) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393365) (lf 7822122127965194256400) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669491) (lf 9150539919346505515054) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 936823494652854280) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7674674288259443916838) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 9002956965054864048184) (lf 9597689991)) (node (lf 1581217) (lf 783709903146827800) (lf 1581217) (lf 1581217)) (node (lf 141300197728441) (lf 1062954524547579912) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 945832893065068556) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 3244381) (lf 85771571798148) (lf 85771571798148)) (node (lf 828755251310133384) (lf 1116985074618040360) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300615) (lf 1098983323579875366) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663525072) (lf 945837291111579668) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 113262583201836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443482325) (lf 7748263089678137262088) (lf 16443482325) (lf 16443482325)) (node (lf 8389615723) (lf 1098968476816900132) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 819734300642869264) (lf 12550627467) (lf 12550627467)) (node (lf 12953526455) (lf 119859653066828) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 7748479262460251439112) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 945849385739485226) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2751668233) (lf 3359031) (lf 9003002003250161090620) (lf 2751668233)) (node (lf 10773348923200854310916) (lf 7822176177757792567324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839118407) (lf 936825694683004940) (lf 5839118407) (lf 5839118407)) (node (lf 68726792478765) (lf 7748479264659274694668) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892706443) (lf 3309933) (lf 13892706443) (lf 13892706443)) (node (lf 1053944578863022218) (lf 927847087629516840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 134153237332016) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 8707709960891962720276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295474325) (lf 105564794544174) (lf 14295474325) (lf 14295474325)) (node (lf 133603213598867) (lf 1080977167783411756) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761493) (lf 9002677715489687502856) (lf 1761493) (lf 1761493)) (node (lf 68727732084829) (lf 7748479277853414228004) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127537679366701088780) (lf 105562780565520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136902151184553) (lf 1117024661869101168) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 909828284765110320) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 990906273405468720) (lf 1204363)) (node (lf 221207) (lf 9298122862643030704144) (lf 221207) (lf 221207)) (node (lf 9224227823600260169882) (lf 8855401038958056620110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 6272631652368769122316) (lf 1941733) (lf 1941733))) (node (node (lf 5033517067) (lf 3457357) (lf 9002956974950468698186) (lf 5033517067)) (node (lf 6715398561535624495238) (lf 864791194482688028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 990873288056496148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 8707809035685718540300) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059469) (lf 3506553) (lf 114908697059469) (lf 114908697059469)) (node (lf 59926403915789) (lf 8855419032465845207080) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222141603906) (lf 990902981514461258) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549845) (lf 9003074038853966594068) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619751945) (lf 136350381572172) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777896962130068) (lf 927847088032170030) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 138003407790235) (lf 765686706665242632) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527037) (lf 9002956954059747770404) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 8707755016679445807160) (lf 11074117765)) (node (lf 2214830105) (lf 9297915701458217795608) (lf 2214830105) (lf 2214830105)) (node (lf 139101174472861) (lf 74771018940424) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720617126) (lf 6789167508031340363788) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825541157) (lf 9298122869240100470812) (lf 3825541157) (lf 3825541157)) (node (lf 59929625501773) (lf 1062954526426628132) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194609) (lf 6789149498030877360148) (lf 7584194609) (lf 7584194609))) (node (node (lf 5570224147) (lf 95668450910254) (lf 5570224147) (lf 5570224147)) (node (lf 1071961176664227982) (lf 100060658843692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 1098999263142862940) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 8117333094534983532580) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393353) (lf 6420223621556246741008) (lf 12416393353) (lf 12416393353)) (node (lf 100617327796375) (lf 105565330702390) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 1098953083654111240) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 8117459196424061763622) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 8707755018878469062716) (lf 11208351879)) (node (lf 417827) (lf 864793393237540888) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 1098953083654496264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 7674647252368028483596) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3318163) (lf 3154255887) (lf 3154255887)) (node (lf 32438613270539) (lf 783718699239850024) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912858267791) (lf 945849386612178986) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 8117369114535909539860) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 963862690173468712) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124826914660876304) (lf 131954281152556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832803989) (lf 6051198663690790535176) (lf 14832803989) (lf 14832803989)) (node (lf 16980599027) (lf 8707664933691781955620) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 927820693310373904) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 954876383585796174) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 7453376393276635529224) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 6936804527508742930474) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 84122371432581) (lf 3506487) (lf 8117477228414757322822) (lf 84122371432581)) (node (lf 1368103) (lf 9150341751067296202780) (lf 1368103) (lf 1368103)) (node (lf 5839052807) (lf 990896930777956364) (lf 5839052807) (lf 5839052807)) (node (lf 68726792233005) (lf 7453376395475658784780) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941055131661) (lf 1080969474960392232) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 936852082962071612) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 8707754996888236507156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910023) (lf 1080959579020197934) (lf 1677910023) (lf 1677910023)) (node (lf 12416606357) (lf 1080980466318344236) (lf 12416606357) (lf 12416606357)) (node (lf 1761433) (lf 6567779555349635563528) (lf 1761433) (lf 1761433)) (node (lf 68727329366077) (lf 7674737337554715590692) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 981890281547448336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 963883575726948428) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 8707854069482969071624) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1062950674377408560) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1089541) (lf 3473689) (lf 1062964968028782640) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 702645107706527768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 9298276037806919712880) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876133) (lf 7305649320498383061004) (lf 1876133) (lf 1876133))) (node (node (lf 13624254603) (lf 3440975) (lf 8117513262709334491216) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 954868684588482588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1098959680724262932) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 9003074034455920082956) (lf 16175194347) (lf 16175194347))) (node (node (lf 114909770817677) (lf 3391869) (lf 114909770817677) (lf 114909770817677)) (node (lf 25841409253391) (lf 9298275998224501112872) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 1098989367538212938) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 864774701002719248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098981675520786580) (lf 1080969475363045422) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1126020867820175514) (lf 8117333079141820743688) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345131196) (lf 6936741474914936373286) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3195173) (lf 8707773031077955321912) (lf 1105927)) (node (lf 10805813393) (lf 83567984345112) (lf 10805813393) (lf 10805813393)) (node (lf 516155) (lf 891817738707189768) (lf 516155) (lf 516155)) (node (lf 8121016361) (lf 8707628891700623392780) (lf 8121016361) (lf 8121016361))) (node (node (lf 81000834017453136196747268) (lf 3539287) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825541129) (lf 837761893560320040) (lf 3825541129) (lf 3825541129)) (node (lf 12249052440094493458444) (lf 105014500917286) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 111225898279995991998988336) (lf 6936741465019331723284) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403094675) (lf 105564056190992) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688749) (lf 1116992771199516716) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262509879316) (lf 6124949611188743929864) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131065) (lf 828752495148138532) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 756683907336044560) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 954863182198439990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788972978204) (lf 7305739390291907379208) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023615) (lf 8707800042780114944038) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 9002920938456868274236) (lf 13356032135)) (node (lf 1466531) (lf 1116998270905679896) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 738667311078342668) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 7453313345080875483148) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 3228003) (lf 5301723143) (lf 5301723143)) (node (lf 90068884478223274941366282) (lf 9150368779262130241576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 105015977410608) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 7748461254658811691028) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046451145187332) (lf 12886237228) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11289920813158002606098) (lf 116553870311468) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672278) (lf 6789068426640514777096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 7674674287159932289060) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143888187405) (lf 1116971880478507024) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297257) (lf 1080980471687282772) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810593) (lf 9002902895471056437256) (lf 1810593) (lf 1810593)) (node (lf 3162371) (lf 8707755008982864412714) (lf 3162371) (lf 3162371)))) (node (node (node (lf 6198790635083801870468) (lf 3506491) (lf 8117504250012521594950) (lf 6198790635083801870468)) (node (lf 56627600613383) (lf 837755296490553372) (lf 56627600613383) (lf 56627600613383)) (node (lf 126457663250566) (lf 1098983321835044876) (lf 126457663250566) (lf 126457663250566)) (node (lf 110016824881924623630434348) (lf 8707754992490189996044) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 26939175854089) (lf 3539313) (lf 26939175854089) (lf 26939175854089)) (node (lf 59926403964965) (lf 1080956277062467624) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 909835982755938374) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 8117477200926966628372) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838921751) (lf 102265520750650) (lf 5838921751) (lf 5838921751)) (node (lf 16443220147) (lf 1080981565829988396) (lf 16443220147) (lf 16443220147)) (node (lf 136353804877976) (lf 7453223270889304653832) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658419772) (lf 9002902910864219226148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 927820693310636048) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550600218) (lf 1080980466318344268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 6272559594774731063308) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1062952873400696880) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p32560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c2b044cd8bb21332263c5d9098d132e2ec84ca892f117424b449b88ba126a24ac45d0929147622f851ca3570b0c8d54459849e11628c7c25b231d46162239184a3070f8c8c151498c6a45228b9c65722e547261259160a21b184488651c780aa4442897c43f225d1a0e2258682a38b00e4233488f8076223a199c44b06650ce6225833885d3097417442ed84ba0bb2175c25d05d50ef622483bc878311241e043c388920f0a20bc447082d10462238410881f111c207429d84b60a7214cc25b05310a7e12d829e85df097417750c38142430a14bc25b052d0eee22483ba877f11241df50cf888e433a1b8c25f06e10bc612e82f088a711142294455888a11528bec25d22f910de1208436a1fb112487e4559807615628a9c13306be454c0ae51c38256015c14d481d922a207219ac297053a18bc19a48339066087a45ec8d9117921ce48a8872a3831a9436351bf8482115a8dec815121146ee319874c88d7185c23551b98d0a1a1c302432f8f860cbc11a51b780be18d424151b584be1d743ab8370a36703c4076801ca3633b447fe81e51ca146be1a3834913f146b622580e90d0546ae12c8031231e17c406751a9837a07c28d3c0e5046920be443882ea34b07043aa850f0b09468e0198468a3431a8434f8604a33f11240c283baa33b070c00e4913922a244a52aca5514560f2c5714a55879a0f2452a519b97be2f942878be8a33346648cd81e903d634ea8cdcd6b03ca35428cccd611a8e079c6e8516d8c3e45b28cbc7b10f6e1e727d9c6ed1f65464e8c98a5e9f67052c2974eb99d7238c40f28fb28827111c2095195844208a40dc4857910a215a8c9caf9078e2ef28c8d18d231f014c14e518d8c6618bc3e1435f84ae0d7a8c5c23d0371462618783191c31461e0a0852ea30b1d742095183888a091c21a8454a303035c1934415888e10528bfc4470eba10528bec66901520bba19bc44b066d1146222824108a10c0e1818e3f1c720be47394e3fa16a0bd471f43039c6a391c1818e5285bb095404782dca2f70ccc8bcc6ad0d5218128bbc255011e0b8222cc7dd08b145d68ba8da7020639128bac105020e35128b9c255012e0b828b8c135005614ec87a916fa1de056a40ac8d7102922b63098251115a22a447989191086240413683cd0df5205e4428816a2db00f4067516ba2d614f429c8df4a2d737c429d8df88ed317e42fd8768a2d317cc2fa8768a1a318d486851678a0a03ac2725165888a1f741278454a2c71f74127845691ef1f1c3a886710b561e0c35f891f124223da8b0c0e9025110de21b915f8fa2115a8aec6990ce61afa8adc24b08ad449e3078025224d456630787770d01455e308865304aa023c88682df22ab214441e5153825a203a8a8d13d0f961f0a13ac24d04e921a604b82de825b24644344127825a0894093514f8686278a8a6c0eb02490e9e22083a6a297016407a8482a2930eac8685147813e128a8a2c1c9038a128a8a1c189228300740e1823490b324ac42c513f9d420a9475a48279242209a89ec7590eae181289dc24b04eb03a409540cf84b209d2065c0cb0016033a14dc25b053544e604f84a4a1a3096c8685137888a1f5c1ed8458a26b111422c50e381ea438a899c09f094d1d7e3af85250b3944c601a813d003944be3aa81c107f944b61278458841f03a41258122841b0834110820ea257183413645fd814a17f42fc82f12253072c00e47f5907e246c3fa512784a20c54137512583ae174a891c251107a09b2890c2030199447e3e6879ca23b23ac420511b916a24ac40c5119857209aa88bc775097a1a0288ac0210976040c05e51138f361a3a888c5f108fd443e3ba853d0df944361288029062e09ba885c6510cf94426028804f0012440c883c4050469441608e80c891d72434475510383fe046c06251018eee1bf287fc8e90cf91fa63f489070df943f639a818f077d43ee359850a9113222448c883ca1f3002c23350f78a7604d40ae50f58c2609ba879c45f0daa04d428e50f182ba43be421881391e6204a876c88912321fda875c82111b2245a874c6a30d951b3e1128223066e1ef41e046838d4a0cda33fc67f06160c246a9467f9a7a0c446c34089813a0312043c0890012021a2f3c6830bce19fa364c6c90f661b3a873c65109621a0209fc6690152129209ec13f027a08d2872c86912322402871c6af09c9438622583348f4f1abc27447a58f4a1ebc3d350df830a0f4c0dc50dda1aa08d286dc919111143660c28234912f23ec44b485192322142473c7e911591f8e3f188e6911f154c232486b8c3e119a429c68111122464474484b9236212a2acc61b0ab211a2198c44b06611fb63f6888e90932464424480990d61a4e4868852831b23ec40441898312063400e468f8d2617cc34750d78316061c00e50d58306060400e4457888a115a869c1c90b39434602f829ca19f10a41208456843b087410c875307fe1e0c866c87b12562472865c07300f20072864c0b10211431e8628e35062e3f4a862c30b06120bcc71f4f2b9c323d341828f2aa187096c19482e8a1833e747a783111c5542fe18b830b1ca942f60e281c9094d09ae128826aa177015c02d8234a17300e423550b7a16e42e401080251bf942e685b8d57005234ea85bc023004e00ac69e50b586320c3c1818e34a1670c0c18783151e55) (ReplayFast.packedGroup 6 0x4aa63ee92a8a56f4adc722830b1c354ade18b83111e7d4ad673383091ec94ace3228b1e96771c743a0414982f205ec59d41458292051411a4b8b8cea19c45c552b180660212957c3111f314aa612580e9041e4aa422b9135084e0f8c1e792af066e014c8c785f905de002c04252af81d20cac90d92ad80164aae0088084a553438419887b30d5a44d41f083cf231d4a9e21a915e866b0f3c19a92a58012004406652a387c606e2950c44907ae236294fc447038e08d294ec1c708294a6e035924ca4bb0bb4353925ca5331abc07a84e6a52f0bf4652527582fe49d294ac65f05d9231624084e8912f169449084c1112e2312949c0f105260cda925d24b021d4a4601680c4a39b47340f640fd837a10fc11c929103da03f408087f3103a066a948c829104a20743f880ff03354a3e0218288a4f31abc93c528d866208bc1e1528b80d6068a944c0f50a154a1e33382eea50b142c2f252838ea21e0a940c33105c6435a93fd17b01010db61b691b2a4fb0d341a58ace90f321e447247ab913622d43d584caa4f746cc19b527981ea0cda93bc1c70411149e293814ca4eb1c941d35273a1c645f48e95221a442227a864d0c9105149c63ee85e4a4df1ebc3d9926d8b3e08ac272526b87ae44d43d887b324c549a641781f2924f06f43a9892703e5499e40e87f2a4cb010c3139170a4c70a2c19b822f0781474e07a91d2a453090c914523f888e48fa930c22b0255497e0198464a4bb19a4272525b8392171c105525983a6104a8fcc7cf23f1495e029801ca2b71f6c8ad52558386071486552538186450a928c14f033d48ae0de922aa49f070c0e2801ca457107c915524d82f2068a8afc24b22bd226640688988f571eac2b0524b831a20c244ec8c31139492690c8110a48f1ffc47852458e5e1f0a921c48d24831a74264523f8ec2104c373c6e70f8548f6120923b8fb6115a91cc7e3107d48de36b8838a46b1d9420a52338eb617143d152318fbe20f4137522f8f721052916c1bd24571d4c1ff52298fb21792913c65f05d5489630d8468a4470b541ff52219172158290fc06b0221487601c8464a4370cc419b86a905dd486640e8806a42f21644015215845e06e2909c755091a161a908c0e10995483e3b385a0a41b091c1f69134a41705540cf520988de1c940bf8560a40f09140915205830a0efa901c035018d0dbe3b081cb06de105a8f8c6710f8e16dc0df8751091a1e0c8f88586924f1e0c417c82f124d4806029829aa3ff185c23151fd836e021a8fdc17b034547e612185d10bc947de0e4859ea3eb18d424051f3837e16bc3a88586a3e3221449251ef8c220c5c88691eda23a1a028f5c1d30ece167a8f4c19d104623228f3c0e921c1479607491d4a3c7063408851e1813e0332416c82d03e5477e34b846f099520ae413881a821320a4415881d031a042410d819ca3bb13b4839c48d08de41ca8edd17b010547660df87510b0b143c2c251d79136200a8eac6a521c1474e35790e0a3a315bc24051cf8d3a0c9a8e6c113031a20aa8d2c9070f05464e222845890af215c41b519182f6067a8c4c0d7022146061209134a2f7013c0288234a2e31fac41a515d848e44d28abc21f11c123fe08786bf101a23fa8a7c6a309cd44b6008807ea257036408851179aae14ec6c4510f9a8636d41828d96a21303b419851038d4a0cca87ac923219320740d1432f88960cba71fc01122110cd612d833494ab112c8bd493584b64642499c30d1c7d24c63e3915c925f183c887492d8c264402495c60f222d24a611c90c8924317548d2491f862a462248dc4432301246652a9192922b0d348a7490d84a245c247dc31722ad21a632b88688d9f089c36748d98fb244b246bc02b21e9231e128912a910f00b4881426784a2099a192c44306490b8612a82e085bf095416f449d88ba12721d4c44107510a261298288850f094c143432788860c9a24cc45d09310c8e221832284db0944136426984a209a2137c25104dd0d8612b83608a37117c28d451788be145a28fc45f0a3d146622f85188b0f17542c344c98bb21322400c887100121e6443887890bf221c42f4823910e208a406c8871019087e46c821e905b2364416488591b2231a405c8d91015208646c8820800f22140034847910a211a3ffc8850ffd1fae46b87ea91a7235c46947fd91ae1ff2457c8d7115d1fbe47d87ee914323ec450485b91f6216a45cc9151171241e490891e9187248446148b3924222ca44ac921112921f6490887c91bb24ac46e47f192561fc2460c92b118122d649588b4913724ac44d487b925621ea437c92b10dd23ce479890691a323cc468488391e6220a467c90d119d222e486888a90cb243443247f9921a1fe2452c91b1149218e48d88629073246441c40e39232038a3efc9190fbd22a648c88a88f5b24c43d648e5926a1eb2471c92d0f59238649987ac91bf24bc3d648dd92521eb22f7c8e10bdd236e46f85ee907723742f7483991b617ba41bc8e50bdd20d647185ee843f20e410f4831906e087a400c83b043d1fce41a821e8fe320c410f40e39002038a026c7f100991fbe3f9804c800f1fbc00347eb8fd6001a3f3c7e7000d1f963f280068fc31f8400347df8fbe001a8e5c03b0aae11a21fec43f07f90ffe21f83fe8b1317542c445858baa16122afc5d70abd15762eb855c8ac3)) (q (ReplayFast.packedGroup 6 0x30d461d865308b6189412882ff0dae20e4985c83d04d14c0e2fc84a4a60315ec2314c238646118c611846699e704d436a851a99170ff48b94c4b8bb2038410f4c2982664c3a611c5351992111c224844b0012002c006801f007600cc01e8039052e0a7c15085f90bf60bc41b88c231852334c6458ca719e6183417e813304d6211440a815d03ce15346824c299896121c61450fb898603e487d4c4b888e11241b8844b05e214d42438c2f186a30ec17e813304ce211440a815d03ce15346254c69907a21143ef8815015e0572611cc69090e308a97dc8af1089333e3f58844999b15342f24ccb8f7608b42a1854d0b393326224844b198f18d402f829e998b00ac0cc930e998717e4008829e998319748994cbf8c2209bc88e90e6997b0204650c011018d321601d855708c913de41e88451082436c3fe88eb093202f427b867c98c3158c2404c33812221143fe80be9843133c09f4bb58ac62a5e02a848087f3025c32b849a872b024405f438b8c36118a191c323072a33141c58ccf070e4c24619438b87f2332c1c58ca10c1a32fc191802b04de210c4798845102a4ce4999853d02ba1bf43b5934287f30fe452bc54d24390fe652b854d23fe0fe252bcc61197e0c8c0a78227045a1114665820703ce2a021fcc395198a0e2c650860d197e0c8c015826f108a205499c8a9702ba14d452b8ccb0a7a333c1c3861b07f1295e2228cbf199a318452b8b4c952f333463083230f821ed422281e71996176c66386c50d6a12ec5e84a5789764cfa1fcd1a318650e562228323029e089c1168419072a081463081e5197e2a021cac3f9198232fc1ca43f9a66e332452b838b19420fe4667837919860adc20c860d197e0c8c015826f108a205499c814f044e08b4224844518c208140f28a69152e055c1e5930b154d295e1fc8ccf071632843068cbf064600ac1378845102a4ce45da815d0a72295a5dac3f9199e0c8c0f48a57999610f630d933a87f310641c58ca10c1a32fc191802b04de210c4798845102a053c22384450de24ccc1ce9337199243dc29d86fd071b107c5a14323997e0e2c650860d1842111c21e844b088a321498183c5070a0e341bb8cc5199e330497d82a107ce09a4421888326421cec39e8a5707f20fdc65e839526022c941758c61199a4c6432783232659295e2238449088a2ed452b8423257205e411b88771042067a990ccbf25f64c0c1f49320a5f732fc2228ac107164bec65046f7908623cc37b530399860e2c65082b7197e1114560838b059532fe1c58cbf194130ce1c58ca118660ae40a78231044e111466182cf03724c9265fccbf07163284991931b26054d162aa8462a687075c223844503d210ec662534188722a0299fc5db198d4cf63718718a677155485c53338dae4ccc6605339826a04cc6648cc1266f111c224933582961bb41b85333888e112436886d506e2052c6644cbf997a0bcc65f533191d619ea997c267263f1fe405e5301a63e111c2228b4326364c0298fc38b19420c5417d931ea65b0e2c650910d108223ac308867b0eee1564667532b97de4c561e58bba86471a64191885f11c90e56223844516864c8c980438b872a00dc1c5932b019e187498a8cbea65709cc8e28394a647111c2259310872b0e2c66184470f6a1efc225844518c20e541c88ccf26461d3439f8bc517420b5465e931b199a0c4465f5325833228aa991c39526464c92994c03d0c3e11a2992c391199e0e2c9928cc2a64f1cfc5ac5323872a0e441c587b50f7e1d321cacc61044e08b42228cc526464c9c1ca9328a64f4c9c6625329990a08140f28a80a64f333c63093230716330c3da87bf0e9a4c9639f9320a6470c64180931ea64311145ac531f999a4c6c65e438b997e0dd46608383198a0e2c223844526324c6c65e82f5263b0fdc5a1531b888e112c9135319999e33143dd87c10f6a1b1c666879f0d6e1ddc1878b88a62f056c8de86faa62b330c66787b50f7e11143a682bb0e7e2be2989c08f017d1fe63fc8840a6230274174530f82b643bc46345eb8bd61932986c02b02b643bc136530b8f6a1efc3a69309059d461e2b19186a613186c2a891a2a60f09bc37d930591e6210a981cccd062e3182980c3f719794bfe0198466a5fb1b5c37d52fb856632fa97cc4490896014c14b514f8a0e453a97bc43f0ea6237297ac25d04b60cca979c7db24194bc63e986c68dcf1bac37352ef8ea61e0a976c61b23894bae3ec824d0a121792974c7050e2645e2973c65f0d1149060709240a5cb1ec43de86c6a5c71c740bd85608feb1fd413652e183a61d9c2ce52df81ca039c00e52dd837a1d4c1fe5271849e49c296dc73307854b66392817f07514b5e12592c987de4b22867c33724361ecc86752a988420b5491644598842107c5a343358496111407492a908b2438419887b308ae44d421983e106694b560bd871d0abd4b4e11b92d18b6e249a961c87d11c54b06219916288b3092c07492a9013a4b0c95e844522c611642198427079e4b02967c42722c54b364238836a5970f94964c7d72269249e20f8926a58f4b1c15e82b91e7d4b1e6d382b31af14b1686b801d06ca0efa961c3370f66115c213921aa5830bbc2fc829d00120332898c09d04ba44c295fc09d01994af61f09192a553111495483e108b14aee43d922ca5730f2c0bc871f0751) (ReplayFast.packedGroup 6 0x18e44c587ed106a18f42ba8c008a2b122431f8f0b0a2a3c0c25284cf0cdf121c77c451585720c5c135884111d621143fe883d21b6094422f80910ca212d49ba885b0a2a126a31fc2b9062e09ac42088eb107a094422f86d50c7e216c243866e90b7194425a88390c7619f2337c6d505720c5c13588450ffa20f445484891de23bec240855b0a36001433784bd109f176c77f466f817a0404765463f8daa0ae418b826b108a234c41e88a90912129c2c085170ab612042438ef30bb63bd43ba84bd0b7118e6048865126e50c9e2c08516812717cc3038d6d1aae35bc69d83170daa443441e8845108622a43fe88f30dfa1bec496876b0eea1cfc6b08d6b1abe0dcc6ae8c4b0b02129c2e98d6503ae024425a80be80c717cc30385f1003e002c004813518d21b5403180931b0e34f419388a91202361c36a892f1b0a176c2ee8d8109761ad45ff84850d8a35f4351847e864f117c28d851d0ab6160424084a71afa35fc31280910ca212d44c5847722e1024e36a813508be09440498d53064e146c28e855b0b0212042538d491a96189432885830bde354447988130dfa43dc3b59124864f094445888e71152211c48088c711ae1bf437d863f0cde17ba049c6d5012622c4454884712020876463864b0df5024e9b586d5026a146c28e855b0b0212042538ddd1bca024423b937080c71b5409a85f30c0e17c472e938126fe1b5409a85f30c0e17c42448063102a22bc87b81e7090e4e0a031c90900c6203c454938480c7242436a86fb0e761cfc39c80930dfa1db4497938b091204d422f90f702b607640c98195043a239c0318f550bb63d42031c86d04ae0d7c0318360843b4dbc28d40638912192c1fa884f00c6189c02182870bde0c6c32982f11e6e176c799406390ce21541d4887110ea21f442d83ff0ca60c1404785ef05be1f9c310863901ba018c1ab832681271b5409a845f197232d47ab938d06be0d849c789090dfa1bec3e287530e764e14458881721ee056c0f281df03b2079c0ca878312462494439821f043a024c39f83a8a71f1b5409a88af0a36156c2409386a71b21b409688af12024e129c5d10103ca242440a90f6a713194c1829176a707146c2ad848127054e062f8860727021b5409a93891202242445488150a3643dc0ad855b03ca066424084871eb60dcc7b453898be2181c9c086d50df61cfc9c288b1102e43dc0f281e709124e241b98f630bb63d7a9c4cf6d0bb63dc29c2c6d5026a146c2ad8481270a4e1e2438f7ca70b24bc244848727073ddc2ed8f7aa7031b5409a937f857209b441e8845108622a440a88f326d14df61d5829ca51f189c9474e5d9cba0af415c8e189cef121c70f4e5d8daa04d424384891cba146c28e855b0b0212042538e790bb639dc2c18e7c9cbb22c445488471202231c37e8e291c461dd42ed8e2698d304d430385f1003e00246348e2b1aaa0ae49be8e5d0dba09b441e88a90a36156c24084871d014df609a8e2b05723314734826d108a20540ae83731cea07a49bdce9d0bb6122474953798a0a11fa634c60718d23e749bc8dfa8fc3212c3f05379857204d400f826d108a20540ae81e726ef42c42ed8489215131a609a85f30c0e007c0058c691b120c5c886883d108a2104454881511d605740eb81e71bf24ddc6de8c4b0b02129c2e98de70ed6194425a8680a6ef04d46c4910d108a20540ae81e51baa0dcc6e582b71b120c5c1698ac6a6eb024425a87df00ca02f2634c4890c0e17c400f800918d23e449ba84b51f123dfe9b084871efd4dd62448f91026a117c4c584871efe11fc26784c31f12024432884991122205c003806702b531a609a801f08be094418b82b918d209aa9b9c4b5093131a6422881502b6019c6348b5ea6e3094436a813508be1f7c003880f120222c49b4c15b0df6146c0c99368a6df156c2bf536783264d9a9b6c8b1102e056a9b5c6d5026a094418b890d11ae064c41e8843115223cc28d86fb26d3156c9b3c7390afd45be8b7910ca6cb1c543cf5363814e02a420a53618be617c4267847f26bf004425248538122194425a8853093109f609d836104fa09ba9aec28706a62194426535b909620fa9acc6130dae09b41af827d825a20f213dc25304f609f48b84c4b82761b7428e428398962382140c32304a6111c2258283050220dc3ef864f01160bc29abc65d0d214d5647988ec91030d8409688808127094c0498047000d4d4e2c1851c9453066451453518fbe203a9a7c5db19c94d364248286a697005c00680c8a69300440644cbd805a32f29a3c00d002e031a9a1c0170199440629d86d5220123fe33888fea67f1cfc37d533b836e020299cc31704d54cce329892aa65b160c24d5325a23a19f2991c33d173d34160298d048dc71b8c29753218ef632fa42bc65710ae45ca98cc0af0fbd4c3e1e58b34a473111c224844b19870bac66182e89a1f17e43444d0b8be217e43464d05805e06b40404cfd82f62cec669d0eb033d33262fc8690994f48e43264c5580120322627c66901520bc261fc847118d30ee45e88e0985f00944634c23895a19f2191c3231992308c303861f0c36185c22584490be20a64150829f00a6111c2f9801105e217d40098371185e00242328487194e343c6858cd30a9a332c01282ff1a0a129c3ba8cbf19f930d6982892e985f31546278c3f185e))) (q (q (ReplayFast.packedGroup 6 0x1a4e29a8033007a14742c1881087fb094412a8d870cbe35ca06ec04d0a6a00cc01e801f01ba09441fd40dd8c1e193c36a845f07fa037441c43fd803e013429a8033007a20f40be83fb9afe0a167aa881082fb0c5c46b40dd803e01342fc86d50a6a00cc004845f1152146c2ad848101ba1f7c23c8dd71bbe04e62a68dda81bb024423a8dd6809b193c36a8535006600f401d801f0012117c32e866907f60d6409c8d571b0e35cc09a860f060a0954047938b0d2645dc16f80dd009a20e206ec03d006623a4418404d88be22a43ef851d0a3605f406e828508f244bc43e804c82730fec1ac801f007600cc29a86690cba193c36a845f04a2184c3f78809026a04e441e88431856309c6b68d5910a220e44798317125a23ec8bb86fd0df61a6c3a987c50e36238c43e83fc87f700cc01d83fb0fde04ec09a8d5c8fdf14d43098009003e00cc36a865d0cd2202442188f30df61bf43e2884111d60944327845f107a20e445485f90a3a146c2ea855b0ea2120442a831712561c8c3d6c54d1b3d1c8e3918251011e23ec3ef84430d3605f406e828508f21fbc3d648559b42377404784790fbd2026886826f0fff0bf46d043fb8012007c01d803d006614d4334865d0c9e1b546188d57185a361c6b98d77026a183c1828255011e20241fd869305be1ffc4758831925620462a68d848fff04d436a845f1156204446d87e50a3643dc0be80dd050a11e40ef88308d2717e4327845f10aa1a4c45787eb11b6146c2ad84790ffd20261b0880927111ffe2408d7c8db700cc00f803b1ade04d401e8d8910ea14d436d8dfb1e6e381a36dc0331dee379c01e8d8904a200ec6b7813518a6315c43a853500c6007c005845f0a1a197425385811efe2144454851d189614642f685e91b7a19f46ea8c2f1d4e368c047917705be1f7c06e817d0ffe211440a815d03be076410f887f0db53dfe43a8033007635bc09a801f101e14d479b815c9def00cc01d8d6f10ea14d400f8ef71eab024409a81e70966160c0ae880f21b622a424d8f518bda147236dc6db0dba0ff279bc1e71def15346fc44f78122194427b4ea7862e0bf46fd8da30cbe308a33ec3130cf91fee40987fa9ac7358c0ae48318fde20c272ec40122f9381e878910c9bbf14ec36a813503ce160c87b8d638a3a3526454880e992312046b14c69862609ba617c65f13164b841774c2388020bba4c5c79b10d921d6031846290e3079487b486d8cbe1a42433c65f0d191ffe306826e8cfb0794878826e8a3f1974252451585da17e414d432784a214ec36a813503ce43dc40788131152210c28e88d70b02160c17e8de51b42024e33484a680c700e4019803d0076007c00580090a1a17c430385f30c36185c2308063064e14ec28a8dfb22d6445c6aa8317221a210447580930bda147c2ed8dee8a3f12ec35a867c8127443442088eb107a22a418b81350bb637bc0498de7094e160428f855b09021fb62428dde8a2b0024005801f064e145429d853926f51456004800b003e0c9c29c853b0a2a3e747cd90c10c0e1fb43ff8f8890b70af47a747ff9efe12247c847ed90b61ffc47880930fd9216e04891150fdb176c7c845158012002c00f83270a2a14ec29c93768a2b0024005801f064e0ae4303831704d621143fe85148bd717ac33d45df8ca212d431c84af21f619f228ac53b0a72177c24384890a2a1fb409386c92036213e35b89dc8fdb4d842ed908a8a2b040428a93612015177e2ef85db2136409408084ae8bbf14542578489212114560808103203512be04884b501790c9e1938d6d1aae35bc69d83170a6e35ac8868841107e23ac3f185df095e1ad428a45df8566356a257c607095e12ec28ac5db1acd06d60da81ab046912be2f3867d0dea17aa193c5f30c0e17c419384af0fda145478184a5090e3be4267859189123c2a28ac5f30c0e17c42c88ea909123aac9b085148b2316442ef84891df5177e29b884e8b23129c25282b9062e09ac41e84870b0222a429b86d50b22147c2ad84811dea176c2448ef28b230ae418b826b090e21143fe8537000a44542c88ef50bb63bca2c8c2b9062e09ac42287fd222a120426784dd19223c1c2c885690bbe08d23f6cf01094a121c77b84cf09123c22257c4af1e2e14dc78984890fd920d63e7879e8fdb176c784463f857230ba257c4af1d6614dc757863f21b623a43f680930bb63aaa3f6c3111d4118fe31c84c308fe14562438ea6895f12d4328809105720c5c135883d108a210486d87fd11d618e424d9115017a02fc33e8681098616042d380f903ae1acc3b5850b0ba63c1a193c6070be238446fe8e13095e14dc4208e0f11d60c9c2438e06864f145423f83271c12133c2448e0a864f1fb4049c6510d6a308a031c5f30c0e17c400f800b0012117c0318093064e38446fe8e1304a21b54257883d21b622a431f8e090ca220e43128e0708fe1204261855b0a2e146c2c180051c1e126425687ed8bb6382a31fc4a70b02145c243855b0902381a28ac30b1c0112be15c88c6864f17cc2f885151e2e3ac419384871ded0c9e15c86d508fe1204261855b118e12bc41e8f0111520c9c25344af81220ae4463883d21b61fb425784b30c7e3c223f6c4891e12125c2c1863f8bb63c4a28ac5f30c0e17c422f84890a2a3acc75586d5090e3a9c23f848126c2130c7548651096a) (ReplayFast.packedGroup 6 0x2212947c2ad251d01260c28048a4b7107c96e51878a8e461a916c24324b521a612a886891b3111446c48d784a2235a8a7c0eb229d460e3e89182a4070f8421d51f5844208ac094495392a60cec4af51e1807247823f5c53b0fd545de15d92c6a2e317dc2f8802d00aa03340648483023604548a142df811e194c16f516f8b16129a71fc09d009e014c71f916ba4360ba28aac71f074d449604e809921c144663de87b90dde46826ecc489090a376288bc05d08f944561148223040d43ee316847ea1eb016411a50f185220f02805c2bf258d1336070869d09993dfe11f80e704693d560998d8a9ea3189c1434f3781d608d277bc25b0c6a44f2753c8cf1155381e35386049bbf179411082250b3e1ee42724ddb8ce61f1c35f4dd7813a0bba6dec7b30f721e7209cc7d7027136ee12685090251036e06c80db0fee02f26d1c4ad098a2fe23f5c02b0fd50d7e36b835e9b3f04d49a94d9d92261d026ccc1e71b1700ac878826c9aef2cec45a890e8d37160c7a8869a9abb094446b915510d135661009202999314ec37d4c9180a606dc0424c8b836e205e019881698a707a43bc87ea98934c14136467991d619e2617c61f238930b6162918e984f17fc2fa8690981b027417649258daa1bea47dc313101123a6014860d06120acc13548e5a1b618e2456c62700860ab414348858c1a446243ec65f05dd21ae40c81a290ab208c472483180160bba40bc2c51023014c042446b807611aa404c60d005209ba3f7c2b7118d1fae36a83fb21ed1f9e2f992fe8fcb239c3f347ad8fca222c31c4767860a4c4a391c6d70df91c6e2c1877518191b6e32884b10b061252349c5f11991193e30b91c48c53003429644f78c2e11e62a6846288eb150c8d143fd860a4cca06fc03d10d5036e06d80df0fbd0fee8de86fc87e310e43d04327813a197c347842b05dd0a1623e847b04ff00242f8846684af0c74143417780aa11f209dc76703a6105209cc24707e244d206ec25b04b20b2a056c05f23e90136217918480930f741e0400790ea1b6c0038049007a00cc01d8d57026a1b5429a801f001602b46bf84a70b0214744588817009902b601e80330076355c29a801f0509013687b81e71021012600386db0daa21d429a801f04a2184c02680ad0cfa03741ac813900920bf446b883d108a210c42888a9102a23cc28e90f70dfa1bec0ec81e70f8a1d443c18925123a221443d8c8b0b0d04e630986d50a6a00cc00f800b221a381c18b883d108a21040f390db11521ff4475851d0b02129c2a68de3096a177c27b8dea8093007c02686db0c2621d429a80ad0cfa094436a803308be04e446b890d107a211442188a9102a23cc28e851b21ee1bf437d85d502f6077c0ec81e70f8a1d4438e87831246249445c88850ac2161c04887eb0092087c2a68c488273037400f804d0db6184c43a8535015a19f400386d500c600e4019803b001604ec09c881521ee1eb417784010a9a466209cc613108a242437e876b0d2220246118dd281bb007c02686db0c2621d429a80ad000e1b540318033001604e418b82fd01ba04ee18b86130daa079c193815d0d2220543b589090df9037629a80dd0f5a0bbc1fa8361025a240437e876b0d2215346fb4139803e184c29a867d04a21b5401988d7121a20f44228843109204b4454881511e6147428d90f70dfa1bec2ea817b03be07640f387510f8a1c7406e836106be10fc1e581a3103221bc43d88b50fe2237496c922d0ac20c7c31482a700960a1a06ec54d1b7502b602686db0c26001c36a88750a6a00cc01d801f001602b41848d5a815b09bc41e88a90a3a16042538d650b060372026c0070db621d4005803b006604d409d8d5d015a184c36a8535003e09bc42188f30dfa01343bc80dc809b14d436a8613003e002c01d8033026a04ec6ae80ad04de210c47986fb009a1cfc6af404d807600cc09a813b009a3572056c31305fa35846118d58809b0dcc6b040078db621d4019803d0076007c327804d000e04d46ab8d65015a20f486d869b01bb15346b540ad8c2602b2003c8750db6013436a8535006600f401d801f0012001c6ab8d6504a2184c04880dd107a02b206ec5f90c9e117c45488390fbe146c2ad8479192102b6886826f1ada0bf432f8d58800f21d436d804d0a6a00cc01e801f07f61b6c43a800704ae193c36a8535003e117c309867d015a4434703916f107a210c0ef812d115220e4479836106be147428d86fd0df61d540bf83cb0baa1dcc0d1872325762062056c6db0c2621d400382570c9e1b5429a845f01ba235c41e88a9015a20e206ec03305fa0c246da80330cbe365a003c535006600f400f80dd07fa1a4c309867d0272211c00388d71ba60bf432f8d9c82731a4c309803d006603741fe864f0daa14d422f88b1106e02b628d8475001217e42ad8481009a14d4019801f1bae3d5409c4007803e1a4c30985350cfa00f401980dd07fa193c36a845f102e211c87b815b11ae09b40ef81e705fa0c24056800702ee09fc2f788f311ce1bf437d851d0ea21f141e690f50f0509fe15085f900c600cc004827f0e361fbc42a865f106237da42acd9926fa362a418c98b1b691fbe6e38d9b1316372238dc6d50a6a00cc00f8009115a146c2ad8479090204e2349c03d0066013432786d51afe1a4c455888b10221a6e04884b32659)) (q (ReplayFast.packedGroup 6 0x224198527da4fa277a9b1cac106862c929a8c24101954d063258acc96932d2499fc22f024544ee89d932782564c7607586b0a4bb17343ce5257849644d28b9d0470e7e42a28b8ce91020237b2884c38306f14416592834513a540c610180ca9f6316ac7bac48d21313d5e0b5839e9e530a2c0244da3869a26a25a4c5f30be21f0443c81231e6e03a43584ae3849a048a456c34715ed1aee4e9834d1581137e568867115851166568834d13c10fde074833086f317cc1bc84590d6e137c18782f90d7618749b58f591e5e027415d82ed06560b2c1fb46bb88b20de426f82f9061e1adc2f987b90f661ef43cf874d0d764dac7ba8f591e5e027439f82bb05da2c6c19582ca8d7709cc3d986b708a61aec369c2bb15ed1aee17c830f0d6e3f5c9998fad05524e1226fc6b70f66114c5ab44598c3611643d9837908a61ef43a6861f1ee63d947ce82f505761cfc79c8af917de0b2c195833f174111663d9837908a6116430d8f650f661ef47ce874d264d116613987bd0f6618743a687b90f3e114c26f84590d761b4c42bcacd0ff7191456746d385520aec7d846bb8f661ee49998415039e072c9c082bb057a3724018925688b31164560864716b1137e83890310e7e0aec56743798be61f041bc86d30d6e137c18782f90d764dac797809d05da1abc195813f059a3dac4a691711eda368c7b446bb84e60de226fc6b704e6186c42b8b650be61ee43d9879f17121fec3bb84df115a3e2425a8e2b00721aec5a4809d129a0b3226fc7b91f2212b425d8f891c564d8c01c913909be1aea42bc61b0f721ecc3cf8b8908b21fee7ba877526f63dc42a68b7689bf1abc26f925c8da71b4c1bc85f30f7209cc7b9936b05ea00e479c8dd7013a2d2406480cd059a0454865811b038e4a7c0a184128da7186c36946f3813a0322369c37904e61fec16680331e4e189c1298f9d0f721ecc3cf8f730be6181c1f483d107ce0f843698f570d7a3e3c4568f291f0e38a457183771d620794379840910ae04841028a8090af142c04086af26a51bce1fa8f39253a215c54686f3151d3d5e5c4937b0ef22ddc2a68f988da700cc79382530f721ecc3cf8f730bea116435e8f8f0da6471c92f8f871efa14d422e804b1e5238a4048888f1d620e7401381e506e204bc9a8815c9e5304744a68cb5802202023fdc273058a361c2448f8f1ee617cc2f883d10ff60fd49a083771d62008c4568f87169238a408081e5012202e43fb885126ea45cc14f93531e712d263dc803926de1aea3fdcf9d0f721ecc3cf8f730bea17cc22c86bd1f1e2d24714802102024ce479c808f15c60dc41bb814b1d623e540f288710ff602e25a4c5f50be21ee43d987bd00722b8c1b880170026050c0a380c9053e047c1974ae3911e0e7243cc2210456048a369c5f30be213448be86b12212129235dc415253a073c06643798c3e0de435b83f705520af435d830f05f23c749998f2e8d7717cc35d861b0f721ecc3cf8b8908b21ddc7948d89267e4d0235dcf1d191635ea1fbc7b90f664d949c443798c3e1ee43d983f70d761af41bc931c87ef3dcc3dc87b305520af479393331e720bd41fb46bb8f721ecc3698379a6ca187c9b585f31ee60bd479c8dd70d7621e41bc937690f31ee43d98f57038e0de420946bb8c3e3dcc17a8f390be64dac04e82ed065a375c65c8cb5078a1ee43d986951f3a00e406680c9237e071c11f8af708264a7c35d8359075a062457d8ae315e61dc4392887924e91b4e3dc87b326ca1b4a4a6c11d129700b406448ad8f7213449b184a48da7187c7b987b90f662b449c0937f157e104c1bc87b30c3e3dcc9c087b915a24dfc55f841508264c7435d8f8f1f3a0ddc3698d87169200cc88246d395a23dcc3bc87710f664e043dc937f157e10543698e29115a04044da48ad9c523dcc75881e514ca212e11f82048da74ccc7938627129a252c5618cb9196a17cc30386950156027426082ed11260c6c35788dd115a2b1409f86d310963e1c247883aa7134e145665105813a44129c2caff0cee2c729c1c4d122714e06110845715814dfe20f8ac1237e29929bec05508fd4dee37a83e9170d4c767b987b90f662b3415482bd1e4e0fde98e83f70e161e7a9bbc7b90f66104c11081c708ae2fc42108aa486c31b5c0998360a6eb0c6c19588691e714dae9b5830f061a38a29b5ce1d06223dca8e3c4d5238d4cce2f985f126d53d5e1a58f5708ae092c4e58421134d3d5e57d842114d12d267148eb116920794532437586ea104a5a4d1bf15810fde2f985f11b0e014c900937d06564d047ab8f3907ee2d1c3238b48a63b17cc2f887b31b0e014c900937d06564d047ab8f3926664c729b9c15d000a02fa9b8c23f02450d7e099835ea6df0cac606484f8202213a22cc459237e2d5a9b5c32b05364d4e00882eca6831ee4208841306560294176533f875624d299cc32b05d54cce22b91bf08b20d3412589a913a2107c4f04459951611645c4427d8dba09f242bc45d10ad4be6305933e98a714e4629467d805219f2614c02b1851331615f8cc4a53708ec94d4935a5f224d2996c02926714c4e015826c9b3f14e46cf417d84a205f2438c02710e14b7621a9340a547091c951524381c2490a909c1c12425477e27991dea3b316a48ec4931867e24c216fc30505bd4aee3ed9134a1e3062c8784885804a) (q (ReplayFast.packedGroup 6 0x4f949c7823500724dda1b6c3790ff606ac30f8f5b115a2b749c685f3007224649ea811f27ca0db27adcadd115a17c46bc93ad0912121c7af8f5b023e4eba9eac8ad15ba03a409593ad0d9d4c766eb809d23fb10b406651c995f20d245f74c91a7aa4f7a1b6d38f07ee0db46eb41ab99220f840d549e78be617c48e48429a63a04a20d5c7fb06f206ac1c18c91058a47f44f384290be617c49f991c7235e4f8c9d48f51809603e4150831b1ea221344328354a7c74fcc21493e30be617c49d453e386f206ac1c187fb23fa4fcc35b8e2927c61abc32285db24be04fc7cc85791f0e12cc5e953f38356324421485f100e61fec1bc838323fa44ec24291af08fe47d43e093c7049a3cda9f8c04b1ea14ee62a68464a3fb0de40d583830852047408d8c9100f20b143fd85f30be21f048fe86b1181a3ccc24293ed278e4ee28fec3f7013a1ecc89085e4885306ac64883790ff647f421453ed9e620be47be51fd858a17cc1f0838323fa00cc0db8cb501024fa417693e326454fa63e0938f27c3178c8bd51fd8f8200b48fe81b1034e142c26c8235276b026c9da4429835632441bc84290ff549fe04f80c888530e0c16285f30be21ecc93f920d085247f424291af27b701549ccc033010147f665a802d276a47f293fc38327424c8c357927f227612149be91aea4ff4e3c0db91fd996a1f04016888724fd32469cc91fd19224f2e2f985f1066a4ea29dbc33f0692191456f53a98a0a1ac28d7ce1f06223df2648c7fb273206ac8fe811902420de456e80331921279e79383111c2926de4f3834b067e0d244db48ad915a46bc1a589bca73317cc1bc81ab23fa4edc9cc844d0be21ac40758129005a11343e081b7010a4e6c8bd5399a39200b4074844d27524e629dbd1fd06f206ac3fd8add01d24edc08d802d192332449cc53b795ba4ec60749353849a04a28fed1fd035510a679993db227602742149290a2773e3c1888e22a2134e543584adda7620cfc1a48ad483572b7488487fb03564d4c166913b0be24e742f993e1272630341888e770cfd44ee2f882cd22764d4e2f982cd0be24f2c35880eb276e017c1e8829ea2774e7419593d083574d4c56e91090ff60de42f985f1035611345a4913b27d20de43fd910915ba4d4c19a81ab83564ec69d88af6a7d7017c14d41ab8be21f0407493ad271e4c9c9f593ed046a06ac52e806f27df0aa46b853ed848a047c52e806f0cfd4fae12685db275e4e4c1c38dbd27114eb62f8933327c24c9a9d3c05b274d4d4e88493a10ff62b741bc85f30be24eb42268b4926a64fa63588c0d09aa4f429a9d10915ba0de43fd93ad089a2d249a985f307ee375c04e842927bb00e406653cf8ce619d458153ada6a60d2419f85f115aa09349d78aed0cea4e4a9a9d3e527412b7688487fb06f24f749e785f115ba0b349ce93ad059a17cc2f8932307ae4f449a9829e95bb4f7456e93cea7cf0f943258a18a7cb17c499993e1a73a4f469e8939305f2121c79853dda79e0cfc1a585f127c211349ee83ef275a19144f453e38d6e4f7e79c82f71c514f762f88349067e0d2c4db93df275e4f729efc5f127bd4f861a4834b137a0b349efd39d27bb1adc9c953db9f1e3ccc1888dd71c454dd60769374a7b310cc06553d7981a4f466c382f91ae54f3e9e883e1279d4f5618882f91c2d4f4e7c78f3306220cac6068e22a79f4f4422693a113ce1abc9e993cf068e13d458353d38be23604799848726664ebc7bb4f339f1e0be479953d1a7424c8c9e588aca79b4f349e7ca0d09da28129e6c4f517b14f2e35782cd051a0cac87d939305f23ccc2448d72a7931ee43d9925ca71f08ac9c7833095bb142c35789e795ba271c19d89e695bb0cf41a38adca78f01742b48480a50311bc844436d86da08bc940436d8f821ef411a836d07854c8e99189f8a75f4ebc24153b186762e7a456c8ad235e271a241c6af0f82120c8a5801127614eee35e93baa75f1abc3e0856921f6004407893aea7771adc78447fb8ff64eec9e153c5a26a495c1238086a787464c5ab53c187c22d5a9dfc427086a10cc1e78b4717122a2c59e843f037a1d4c3e293bd8e3e05e48ab53bb8ff64eec1f083e5277932860048ca0a77b4d045c353bb8ff62d5a9dcd39b1e6d4ede093812b09c608fc8f053b583f603129d2d3a506860d344e653b394720d0c512513b8be617c489d53b180ba4ebe90d910706614eb6357850aa7331f041fb93ab010a069c11a80a527314eae3e08011273245ea9d4c7b90f6624d402983d901094e669cc83f6a74f0ec414e53a5936a0d1455d53a380d601bc4da53a18d6e1af47c7539f8ade497a9cec4d500be11fa9cdc09b03f603329ccc40524354e5e0048464a7274e1c6c347fb8ff6464c9c94cb5801632d29c9c61f0ff64e4a9cac505264d4e4e9c6861b27262d6435b873f1f394e4e35b8f64a723176c3ce538d8f661ef4387874ca70b4e3456247fb8c3e4e141f083e5079e1ee43d99391126a1adc79382a90ff54e4635b8d87057a1fea9c2c61f27094c9e12685f30be209d4993538f880a029490d538d88de2b229c2c5f1270a4e2e3228b58a70b1adc3dc87b307d20f549b186af270a361c49a8ac105523c9a9c2c4871efa15d423d53818706464a9bfc57b14914dee4cd834d14494dde11790d526eb0274198536f8ade276a044c22503fe) (ReplayFast.packedGroup 6 0x4a7a197c3e92715070e27f84f313ad06960d281c309de0cba4f3c42705d513be12593cb13cd0cbe0e181a5006e1ee4197830b218a0c244568add26660cb4357938f1c6604fc1518e8909de2bfc583848d162e167c57185c324bd13be184830b218a2b74357813f1d120a8c3dc8aef15da13bc2468e91237e2bd2197cac1056600da157c5d10f4508462bc925e8387070c0d285f30be208420e1c03720760bcc1858307034a17cc2f887b315ba09340e182af05460ac4867802d023a17947ba931d04060cbc7ec4f759fba4ccc7da41c383862bda71fc1bf24d24a0a0e1c1a5207600dc183830b05e638fc56e86af0be62bbc89c8aed09de070c7ba802d023a033404e8fe09eeb29a457686af0be644e4577824d01d21ee4095905d271e176c2cf8af50b5a3dd282ec5f104ee4ccc9ce90cf0907121c7ef41c38d5e2bbc12680e90be21f043dc80c10186070c86481fb04062bec11a859f00b6062457a848315e616ac9404e3f849a2b7407486af0be61f043dc8fdd1bae38fc583913915fe41742468b1703a6167c2d08413046a170c2b28fb29c7f2b7435785f30f722bbc71f913915da41742468af503a646fe2ed859e9c7f2b743578e3f20c9433e6d093331b29084610883350d61084686787b30422495a197c0cd2736027419783f6a19f1ecc12584570be617c406081fb0406433c9d49270a19f092c3d9925701d20cbc86750c981d217c43e0823f0182030c0fd8431046a070c864503b806e0acc81d51b79112126a81dc1a50f6640ec92b8ac0a193016c90d4211a72a00b406681b7255507d60fa821103ed40ee0d28ac1207602ac8648a64a29700ac13550c98f66092c22b8419078a17cc2f883e3079e0cd42138a25157a1ac455f823702f206f49ca850500c217942d190c903e540ee3d9824b0866115a63cc5b709811fee3a888de88b315d456441c38f82435c94f82352436070c149801c874b1ee43d99364834b00dc3fd83a50546069418590c506124ccc71941a58356464c0d289dd06f21abc5b780d90bb206ac34a8c79151608e41f183e514922e1c9df9162834b0e941bc86af0356464c1a4834d13ae1764151869507c60f941e7937b24fa273c3e484410e3e4ae4439916311be109c21a89d10ea611620d0c1a50426068272dc3872325368e35b8e1098f306ac3d989b9886646fa1d2c1ab074a464a35dc0b315850e966d1903b06f21abc0d5869507c60f941e78427086a0dcc1d28acd160e29d458e8b1b15ca2ba417985d90f8a48ac220871f236d0e961bc86af0d2a1aec8a5830b05e64314184834b27aa31f463c93331cb6272c4dd89b90f9238cc1d2922b236f1d4c961514b936a2b1422c8abf144a2b3c55e82390bb203643e3843f037a1d4c9de503b9b4610cc0d54da3a2c606aa456c30706160c24739432f8f721ecc3de93a7065d1fee0d593d903561ecc8df80ca8d771aec1a48da28d77269c1a58a6486f326dc9d28acd13ba0d0459741ab915a1aec5ab40c5a36e452c198408988fe03c419840378be61ecc1bc87fb0356031401b903b24ae48341398089192232d421382ee81131ecc044503b8ff6031481d8379035600dc13991c900e632442f985f10f7a0b2c19593390d620a7c20080eb077e088c8b0c505025110a62f985f122c210a29bbc147073540ee06291c90236045408e803700e61fec0d58273005a17cc2f887c10f7a0b2c9e9903b181a0a7c24293ed278e08d404d92c4a0770b2c357832b207547263fd81ab018a00dc13991c8a6a30d2c4f951c9a6461abc28591c8a5b30d2c4fd51c9a6460b2c19580530d5e17cc2f8903b27a544b617c8f2ca07711fc24293ec86db072c8654037818a06ac3fd83790f6600dc9e2836c8da710041cd436d8f661ef41b693510c361d34860873f23910db63d987bd0c3a00c43a6837b23920db436983bd0c8a2bdc1e48bba8da71ef43d987b9126a014c902808486db00c44568add01d21f041b69333271e1b4c9d5823503520212369c24d115900de06281ab06f21ecc36980369c7f0d242798aee8da700b489a9257048e44b4443403786f21fec0d580c5006e22b456e811d022a046c9d086d3005a1f047b282f91e5a4ccc04e8e3f271e007411a8181010900de2f887b30f7a40ec89a9257086600dc4db503b86f61ef43d9861d0e9a00b42f887c1115a2b748e4811d022a046c357903b275a026c04e823507ee016c902937706922bbc96c8aeca75b1f043de93ad271e0ef411a90d512314eb63dc87b30f7a24d402992c4a5b319d42779172a07722b408d8115023a1ef456e837b005a01842f987c1208e40ec1fb938f077a375c04e8235085a05d486a818914ba2bdc5f28aa5177608dc0d18819055221bc96c503b915a04748238add0d5e1ef43d9861d06f600b42fa87b9266624d402983bf21fa4b1411480c1013e105c21d87b90f661e745ec8bd10b8a4f245f4852b2336123481d40c583561fec062919327594f564e4834b16354eb69d693d486db0db473382f71fb14f5645693af849a2d229a8d2b71ec90db618882f91c6d03160d587b306da022689a925726a100de1118037018a02241bd8011077e0a721b6c1ab275a0db2991d32306960cfc4f153ad84e60b4a823c6bd0d6e411a9bbcaf71eb70f3452e405b80b60a721b6c7fb115a2b7407483790f82187c1b682450256))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c95e8a32a2bb0f8c8ae520da57a477a1a4d3b306920cfc51351dfa6f60d241a58998a39305fc2af51c7a6ea486a8dfc179103a0af40d1519d8f661ef41f2874c9e773cec17b8e2a938327041a58ac4a30b49f41a493d4960f2c6c1a38a1890ab0f3c1e29185068e2c1c58e8ae515d217643e2844125361c7c3a98854a30b4f9c4e34f2d886a1a3a71bcf2d1c360bcc71b4f2d86120bdc79649b193620cf454a5173a54e1a3a889d11324e1448e91084caa21308fc79b50eb83760d648c2508182f6218483cd11b034540de1e8839e9f7f4c8c8824fb589e613e45ae482382f211bc3928561117622fc450882323be08540d14f518ade2f82744c28b07a20b2a01bc617006d21860bd88609c670d8c0264de5857a0acc6c04da382f24552456c35922a92186237871d0ac11fd60bc819e87e317441f844efa64644145ab448395ba4d8c5ab4429834e0d3e1f09256834f297419f8a4c834b4e3c11a40718fea01c201bc5f108521abc2fb8037034a069c1a7830b05e60c2424184ef10c24df416288ad1c663d4473f48ad858a0fdc03c80e90bee17cc3e087b9023602746eb90cb039608d40a184130be64c72430c261059a0cac6d144298bee13bc0d385f30be21ac4282834f0bee00dc0d281a7060e0c2c17985f30be21ac4456842901d64d4a214c07900e603ac2fb85f30be21f043dc87b3023a046c60688611fba12147ef861b277210a424093c70f3a432c8a18f370396480a6d1c5f11b42121c2448fdf273a3f82277c5f7006e0d3c179830b04c2069c0d285f109de1ecc2fb81a7006e0d3c179830b060e09840d285f30be21f0435880eb05a6093428285e500f204a4606842922423f72277c6af05a64df4165832b218a3f7c08e84851fc1120e2fb81a509de0fa427785f7034a0f8424149e7827a0642430c11d181a3f82241c4ef069e0cfc2fb803706120c2c18381a5054209840d386070be2120c166807310c21abc07483f726fa368c35e89e69b4738cc7398e7f070a4fc46d188490056448a4f3c607023a046c83c8fbf210200ac8ce48618c760d3a241c34f0bee00dc179830b034e069413085f104ee0b144f38e8906563ed49ce848289df4e341a785f7006e0bcc1858261034e069416982cb10c20cac862811d09dd21863d992570c770cfc3228ba088e706f4933819e869f0d3c2fb81a5278217dc0d3834f0f66495c5ab4471828e08d2214c0eb0c750d3e23985f7034a379416281a700e60a8401b903707de09341a786bd08510d3e07c86070be20c6c35780e907ee0d3c9be8b4f10c2218c424883f04d600ac01490790d6e11c283cc7c1023a44c49dd44298bee069c12685f30be21ac459285050d6e10a47df8c0d063a3f8281bc5f71bca4e2c1f081a49bcb4e342fb81a708e6379482391c70a0a1adc322903716e211bc9cf8b809bcb17dc0d2803704c20b2c3d981a724ae11cc03c807d00e617cc2f887c10f7a28f45ac83cb049a2cd414592c50d62039428284290c77026c04f8f37278e138a239c4730bee18ea239c5f7034e22b4074847315c5279e2f985f1221122b62f985f10bee44240d34473806e069423981a690d30f4459a44738be617c4239831b221111ce13082cd054217cc2f89327273a4e0c4348c0d0d6e181c2398da11bca186c4478dfb1aba35b2434c5f1273a09dc19586b70be64e0c30384731f6a37944348851261511ce012826b107a21442398869090511ce24390788387068c8758740834f00dc0d281a70be611cc35781c3218a4c8c4f388ac8387070c95e8b5688e700dc0d281a704c217cc2f886b108e60c2c8628309115a0cac8b9519da7e24d6c13651738be617c435882cd05964df473f84851d2200cc9f4933aa0bb063c1e044738a1611ca326cd41090e38ea239c037034a069c23981c313ba2dbc27a863b0c9a41728b8c54308c9417613093c1059519362f885f30d620c6c1508607058a19349968841207721941a8464d8f661ef4730861b0e9a3a4c39f8b868c77069401b826127820b4a239c1c313ba2dbc27a85f30be21ac418d82a10a16181c2f88e9122e223a49be883d107e420442487e30c4a4fc43268fbf0c36322c8b941c3a57a40ec0e193230d5e0d2c4f88309061617c49be8e7f08de27d4322857525b1070e35b81c288e338cc2388e7e838717c481d91050d5e4df40e18b4f06360a8430d905d058a142c7488fbf210223a431d8473219f4d3441e50c98026020282ec7b30f7a1d349c5447188e611c4143503b84c24174862903b2645417688286af03861adc3578261059a0a3487d850b1bdb37b42439080865f354c2438e7e834f0cbc0d34fb59b420cac6ca4e89859a0cac277c6bd1fc10cbe3d989b9019506c69988840834f0cbc99186af0a1600dc0d2832f034e13bc1309323060e0c2c1798f751d1201d47da86af279a06c2277c2f30616098499186af0a164c8c35793cd20b9069e19793230d5e00dc179830b060e0694130834b13e213cc86481a71d1201d47da850b036300b43e090651fc20274196888721b9069e35787c1058a13bc03a81b1034e3ed411a850b065a3f82864c6af13e213cc285905d9fc240ee19582cc865f0cbc5ab4f75836e0b14277432f834a0cbc7ba4fb5805a026c8ce92909eeb4e349c54e89805a020414682ca89df00b40408cb5009e0144948921b0486) (ReplayFast.packedGroup 6 0x26d48df89cea7571ee4209825f06d64682900d201165549f69418a24891f49f424748a18f7210b494e88b30409123e9c5848f07521ecc92b864507c222829bfc6590d1549660e3842d06c6104a8ecc71727913efe12d825f077922ce3318c0c8a7f4b5429f88b3116d381e2eb87b90d2a16d44718b551c0e2d0c1b192589c0f4bdc3a9841f12cf24743c048e38bae47643a888c311c5258e2ed8edc9177196434648a196620d0c567483b8d56381a263c1bd1001123e1d483db8d660de495e8fbe875300dc18d83db05424eac1d480f906a6218c7f085790d4a25948bc86d10d5e2dbc34a8b8716ca15bc5bf937f08de13b44b3896310c222ec321863d114220ec24784c6a77b064c2bf53bb8aee2922985c579170d40ee11d930a87531a949d583a913b93ca63e286f50e810ea635786a527562dbc06c803712ca45e41ed86950f7a3ca452483a90aea2dfc27a882f274a2cf2794c6af0d4a2dbc06c86950f7a3ca42bb8b3d16fe213627a882e87531a949d583a9170d132e1e293c287531abc35293ab16de036401b83db05420c6c34a84f527762cf41e5871f02f24a6c40c886f11360ea426593f1207621329ddc6a512ca45e43de93a4a75749f49d553b38a4a434a8a0d0d522814eb62e1875ea5d34ba49e453aba7164af41ed53a587a24e92489c91308b21bc459d53a585164e92291c7b90f7a148c38486ee86eb0e0c1ba53a9806a05ca9d2c367077927063d987bd07d227029d1d30f16b149ae12f86ed0c092e162d08b848d9f0f5c935828b0d9d4e7e21a8452a72b00dc98041fd83fa0332902c367077d41ce1e9920487b71a941ed907316ad4e4e2bc8b76a6df00b404250738c9241ca9b2c56f08c549f62bc8fe0a0e70f6c5604fe1806e118a4e0c7030e991166392817f0f721ef445c887320e50f6e9b283350d4a1abc34a8fe12746464c1e2927d07b611642ba89c113ba2dbc5bf8b3d268313d406c882e93830d344eb89db1046273a22cd3a3159a270455e882308b149f652392758c8a4d028efc25d04b60fda839c55f24ea14341ac86ee9fc3477c5244a47a4fa2e1a1d2d073174500de01b8a470c3e17c401b83a50d4a4dbc533857b24be119416982cd00120f7414f4f339fc23cca523c509148d4e363d987b927214e0e2bd925ea6f703dc11a536f874a4d963d9915c93d34d941a3833b13d14d9656f833d13914cc61a089d4a4870d0455f5221a4422992900c9d906822b1a4f0c9e115a1477628486c8a387028417651af96b62e8c19d8afa913b484c44e92429fc30c2c7f04ad381c220be0bf8ad283e320bc0f851238ade170c23d84a1172e2e545cd91dd173941ce5d086f517313f867f082f31f1d2b4e23787252245291e56980369487290451f8a430ade170c52284a120e6291a862ca4109da28fa818c1351b150e9601b83a515a7185c36443a5874a142401b49bb879e2af2389d2012385187615982a91e410e9699883a5006e2b4c4fe86870d921c4c30e8037137640c435285f3218a0c2c8d7925f27ae19fa8d7c0370d921a942f985f100c20b349ce93d1181a121c8d7533193762b4c1d2903113de19dc30b8273218b00dc4dd86c920621a942f990c5266232d4176933b929a3242998c67f1b0e30341798da0a18b018401b86c90d4a17cc2f882cd273a4e4c1798309266230341974785816e10840aa87848c3b1ee43d9861ca0630e9456989d28e2b42049b743a5806e26ec56986a50be61ee43d9933b067a2934139933317424d945d186870e2a0e94217879d20620bac648d0c519214d963528b95016a1a8c5cb84f101b208ec33b935b80d6042c4038805117222544308b9b26b613062d884c0a6b715bc5cc533b806e2b4c3dc87b326762d6c343871526b54cee4dd8ad3006e28f4139933b169a1a8c5a7806b26ca11849bd83c505960b4c0298080a6f708ec2b7931ca6eb2d3c278823b0ade11ec98e8b5308de1cfc841536595a600dc5a886f50b62185c364861b24be4d8e2ed8df8a6b74e4436447138e264f229a6c15503e94cee5ac933387d24e3256cc3d115b14c765a9930b80d6420291ec3e111b120ae2ed8e9a833720ac0cd461d8c3a4e42669ccd30e8136761f791929247367449147858cee16dc0fa882f0f092b8600b801301ed2b5e1f788d895a74af44ddc0370d4a26ec533ca6715a6274c19d89e295a726f4533ca67068e0d045924a6795820cf456a49bb806e1a9498e930b14ce26ec19d864b13d126ee01b86a5263a299c985923d134e27244cc8237137e032c05b8ad315ae2b848b186770b6e1f14213892713752b4e985923d0d461a9433586870d822b4a56cc36321f9299e01b923d263a021c35186a5067a0d1c5138ad914ce01ac27a80b101963534360861f0cfd4cc635185f10c2e121c7ef847b08fe15bc9cb5327831e0f0a98ec0370d4a48f498592810c96032c04386a3144a26d45628ac314ca4e8c27a80b31a9a1b042ed8ad71aa216dc568530b8e1e467256bc43507492b4e5708ad3133226fc4e489a70b6e1f1411b80b7124e4b3c4dd4ad3867a289c56c8ad715be299c11d84f1016a16dc3e28421124e39b42138ad2a58746fc0de87f2a47b10cc91e4ae195c20cf44e552ab85663aca941c99b068228e2940cacf13be0d04598522193520d0453d49e193c20d045994a5394a60cec51949a5934a)) (q (ReplayFast.packedGroup 6 0x477c45d92e91fc10d5601b804d10aa0dac352937f08b2477c07c86a50d5a1abc18d869517de261c5ec898317e217648bc87c50da2118c2b78bd117ca11ec33b871d10c211bc45c8d0911be192c31e86430e9e0d5443288da88b31ef402686a510aa0dac5f781ab006e14348bc84590d5e2f644fc8fe10ade40ec5f24459a74a4c521b5c6a5006e0dac45d91d91fc10dae02688550d4a00dc9bf836b08b2477c7f085230c8a2fca291c6ad0d5e15bc23d85cf0f7219cc3228bdb17a62f9c8bc846f0aba42242d58bea88b3013442a864525b10dae02688550d5e00dc1b591df1fc219145ed8bf3154e2f4c8bc86730f8e08dc21080b70b6e47c44938beb139e2f12220c5af179d0dae01b86a526fe01341a588550d5e1ee434a87bd25b206ac28689f113fa26ac3e491790bb219cc210878526a21c249d289eb08821c7c1e58179115a1dbc21d836b0dde148c29289f508b227da3b7d0710ede41b2456c5c313ee47c44f7476f8e3e11043dc86950f7a16bc3b789f711be149443988ad0ddd1e163e486f50f0a27ba42ac33510aa1a9402689a5241a215635288552326013419a83e1098d29060288190947730ec4304855866a464c8b186a50c8a1abc0268695086a109c1f0885493b71f144ed49e186160c2470849db846e05544e8c6f519a5273e2e1852525c126ee1e7919292cf1bd43c2495f846e482a4a9c0c91921244e17c8f2e916b4adc95a482f86e60dec169455d8b964eca286c985069624fa266c25d04b6097c94644c7a30a2c1a247c3e5232501367f08579009911ce316939c809b3f842bd804c8753471409342c98f721ecc360939083770f8c8c941a382c206e20bac25b04b20b22026c04d1fc228f429a848f14921a8c52086a10d3e0ea434a856f148a11ec0ba92eb0a1243145214175947203844cd927d09ea4a844178a3a809b01347f08b5907522cc42478b870d462dc407087b90d2a464c2b78b8102ea2a342e78b6725d613b4940882f25422cfa0bac46f02f60f1411b81751032068c03783e1159d05d607085d90886226c45a87f1099a15740dd81bf091614345c2404d891e0ea43d98695009a090c7f0856f0b9e1794960816f11422d5c35186c123b22d6c3e28b4f0bb22c945a98b4310c2110c38e8753187505269988b2681ff17ec2ff86b0809b123c1d480370f7a03fc0268149078a132c9878fbf164a2a043518443234208dc5a78953240a17640708175031e1fcc5a988b910c1052601b81490d3e11cc97585090b9a1622239c149006e2a0423983a914ce00dc5ad87c5046e1a8c592895f169e274c22191a101c2254c3518b4f0bb2257c8d084c712262cd40bc87f292a706ec0df93ad16a9131e1e8836721fa4c72239c6a10d46257c4e991a10e0a4f2436093751699013607f83a9006e1ee43de81490d4611cc4a983c5261e3efc5928a81169e468422180e1046e17643838367240a43f4377817504522d4c286804d25aa2d0c26388be92a711cc07f81490752254c4b38a80843f10bc10f49678d462d440aa89ce92a703fc0a4847313762a042848b510f7a0ea44a992eb0b8a093401b823702aa1a843dc87bd12ce46841e8870706ce1c4c37783c3031e4f2a4ddc1490d460ea45a88a8102aa26ec4e7c237164a2d3c59a844301c217640bc819f103221bc3f89155037606f41ac804d168526ee1d48a6707a21ef44a98b51006e08dc0aa89678f721ef48d08707240a0d9c0ba818f0dde067c5a9850d27a5238e5a78b4d091a2d5229fcb6b16be12345ba447381fe052435183a9006e1ee434a87bd08e60f149878b2512be2a045a88b5b088646840aa85b50dea1f1490283670452063c5a9871d11c614fc7038b550a1a10ec2d0813f082d11ce07f8a8112ce03fc0a484730f7a0ea44a98237006e2d6c5a887c502aa1bd467e8b53278a46824b3c0ff15020ea407f814912ce093428489bb08e711cc0aa8b5088e72d6c5a887c5046e11ca4ddc3a912ce08dc35080370f7a254c1e891af0e261f145a886f523420d9c1e1815519fa063c5a94967846e299c1e88b5b0f8a2d440aa84738dea334c59a421f8d3e1ee41b593aa8293123c5ab40ffa2c610d42399193078a458c1d480370d2a0f841e7842724ea1a7c4b3922113c208dc3e289d1087e1d4c0de856f137605242eb871d25ee238446f8819043e273c07f81a293a327449218b229377276c56483411659259e28485898d221b22239d163086a162435086a322c610648c983c5075200dc34a83e1079e46fc1c3838507060a6490092eb0b4611cc5428a8f150e29f453f85d90f8a1bd438f875325ee259a239c3c5046e26ec5998b7316f62d045a584430bb203840aa817908e526ee11b83c50f8a2ce437a8155078a334c9df89ba967308dc5958b6b16722d1456384430bb24b0a900d2212402278411b81550f8a1bd49df8abd19a705e438f8cd28b13464c1d483e106f24a9c247919322c62ddc1f08acd151605545c486f5070e0e141c192aa838312340e08755225e1624286835922314f4e88d92d4a79b17243af53cb830e14b29e2c18f240922860e388a092a725747df83d112a54eae9d58411039e0bb29e0c22f02554efe75982a31d754b0e0bc80e125851fee117812888b311643fd491390e6257c59a91a102f2244c8aa8b5306b2148a8dfc7b3084e4eac1108456939f) (q (ReplayFast.packedGroup 6 0xacc9f74bf3855a3c7a5f5c2ad1e4d2f3e1cf83ab07392f166d68d5d1ab52f0e30990268a8f2f0c2a38d71055635e22a3c2b70a8d2f0e15f82b9055a3c6a2a3c2a71b1d05062a38140974f2f0c5d38d7497870ae41568f1897670adc6ba4bb1801a4d0a5d3c2b9054e36325cec6d50df92e6e5cd8d7b054e36425cdc2b9055a3c725cbcdb51aea0bfc6cb4b9381d61414126812a9723406417f8fcc87530ea43dc87b325da497490e43a993da1b0434383a8949b0d0c5264b858d4e44cc3b74b738b9a17925b5c64b0c92303a5a5cd4105fe34f23ffcd530ffe361a41dc31723d91bb6376883a968b023c17e932e8ff31fe41334b419b360bfc6bc4b39a2760c2c748830922752a567a383171c990bee17d8a94966732440264b2d9e860bfc7e44b078af2118a17dd0b31fa60bec7a64ad99f8e0c147ff4301860242d47e94a959f8e3ffc17f8f40950f4e8c51e4a7f84b209c400e4a53885e1052522c7c1148705142964a3b801e00640664a278c26079c3f549fd87060b424f6c659139d278e39f8e5493b704cc9ac49cf8c2e1a324dcc68725fd26c645c8828934b1ecc3de899d8e1a1d320f8c1f10f051d561b8839c85e31f0433182f10eaa028411a49878b921e724c1ce610202370a4b3c04b0511124e2498cce927f05bc10649278b9a1e8246ec5c723ed11062208bd4915b0b4c1d882cc914308dc4d5487f85a60b2c03a829e90ab13d45e4483b829614c2419c5c50f390ffe1b183ff082520b60168080904b27ec4cf83cb13d51fee0078019018d11c60a1847086db073c1b647a3849a03ac8b04755814a1d523c2c25f028e432a0a0c14102e51dbe07584e28ebf43c496247558cc60bc23a7c62d08f51c1e111933e8da317c436846ef84464f02368c5f30d61190e3e087b90f66087a31ec661094918ee04d8099046913c60db9134834b1f04195832d034911663e0836b2386441a07bc009001603da214c05908fd0fc601b91c483fb026c0fe43db8cc60bb21aad3d105e60c2c7ef84871b410cee09180e909050abe0528234843f463414f41a3a1aa068c00e41c1a72a07020fcc1b3046907de0fc80cc838301341aa81f709e207041a48a52838301341aa81f709e21ecc21481c083ef07041aa804d0f660f6c1f8833b09e207dc2418b1b0496115c22c8427254e106411b8ae9163a1f1410f85b715fd07de27880370f721ecc0fb863b087222ec157463b838207dc11f84f1009a0fc41ed87b3069e2fbc2218355006e2fc43e2863b02de22845e18753047e1ecc34a85cf0ade17945f285050bae1c7451d8bd88c771ecc1a7937f17de2fc45ef86f50f8a1ee434a8bd10cee16c431e8be90baa1d443be891d0c76237420e871f178649645dd463d8b8e434c99e90b08c7721ec3e287b90d2a17543a888dd0e3a1c7c5f28bbb24b20f4487e8bc306b244ba0fbc4f107e20f6c3d981c1069e2fbc1aa81f68a4b088493043ff84520efa0fbc04d0f660d3c5528237006e1ee412681f711762f448ec80b717e21f1421085b70cee38fc10f8be91786170c0e985e51d36167c2828661227107de02687b3069e2a9411b8985088600dc3dc8bdf02aa14945f888bb17a202dc2d981f70f461e7c2e2870717d220ec2ea81bf17b207bc0708825104e20cc460817b02f2484c5f28bbb15b22f0a0fbc04d154a2f7c5e885b3016e055411b8419085e07dc1b58bc3104a0b540de887b0c760ffc2c487551d8217145f445258a4a2f42286c56f032113c60e0850d09e23f822c4c035019a157600b81728a530f2c4ed421fa55206f410f887f062220b21f8c35507e20f6c2948a950f6626e45cf452987e20f6c1aa8529176607049538b9e8a5308dc1ed835507e22ec402687c5174e19dc2db80b7124e2e4c9678b9e8a4b1f144b343f183820fc4953850d8382142434f80370b1113c62e692ea87e307041aa80370d3e1a84351850925d6448c23141ed84461fea0e0c3f10382013419e833b13320d5495e81ec87e30d540e0804d03da26741a392bd144d07b64cf833d149907061aa81c10a1a07b210fc4212552433497741ed809a00dc99181ed067a24fc8d089fd0d4627c434f87b913de1a4433b84ed043e26ac23189ef13e215742e789f709423ec210fc67703ae02dc2db80cb1d36176c74841ed93c6013499186a30a4a2e5c06c8ba304762e542788677016a4d6a0e0c355009a00dc29193230c7a190c4b791a10d462e5c06c823b0f721ecc3838b9509e202d40e083f1152107064b791a1043e2e4421f8707172a1a8c5cb85d90f721a540eb841b037a032c3688b9902aa07b4412887b113623043f881c1099205ec5ce848b1736171429485988da32e543d985cd23b21b042f28e8f044216b43af8b9c8c8718f41aa852313c518f602683550a464c8c01b87b90f660cf449f91a10e0e087c4f6836b05aa18f41f889aa8c7b00dc49f91a113de01343d981d70836032c05b8e390c7627cc2e691d91c7a1b042d685e513ee08843af463b816e05542d98dff1c7a0e3c3cd8c908a4b2e8419e89fa8a4710d48b1450d809a0d548c9850d0d3e458c01b87b3137246fc1c1836b0d22032c648450d87c20de222cc9b913620d3c53a43db87b601341aa863a87b71ecc1aa83db24ae01341f093b686d7198c17543558d4a21541aa8a5d06aa21543228a5e86ab1a9401b835508b2) (ReplayFast.packedGroup 6 0x49c47df85d713ea13ec5e649f589d649c42eb89f494271794124857e94170f3c8b246cb8716018a0e6c1cd0039137697f812688c308ac2d041d383a6483a031cc3f09ba018c50586cb0baa175c60285d70baa176460a84f909f630742308a12941730fc2ea85d71416301427c84fb183a4bac5094a0b89ba13ac505926f1bbd282e61f8a0a89bb018c9b284dc982f184c29b87791739137627584dd24e2305c2eb84f909f6453c7df89f4a29f175c3ec8be4982f175c5e64a0b8bb2175c5fb85d70bb213e427d8c1725d6282a273c0eb09cd36ee01d846889bb30fc2ec85d50bae13746dd8c05182a13e427d8c1d229e284a26ecc3f0baa175c26e8dbb1809137626e8dbb80c61b2e2e1846289bb30fc2ec85d50bae13ac60a84db0bba13e427d8c1d1426137432e86ca89bb175c2ea85d9182a13748998dba993f029c2534c41801e006c0b9455d8016157261fc06326c9232e0d4863a915f00e404f80c68b774ce40f3888d11a216ea453c63f1965229697d85168caf150c8ff4501915e242204bc5d90baa025c32b849c88c31a8c8b34063993e17c430f861700c632e424284891a1a31445da803300aa2a5c696925f0a6a154c2b9851719360214458802b054230fa10ec49511961ae2031c6b50912121430f86070be2140403188a5188211849ba821d0a86340a10ec53500aa2a5c2a18c73062e12ec01493b9114e087446886b8a6eb150c6234c4188ca497c0048c4118c2311a452cc3119522ed4657421d8ac634aa031c61f0c0e018c232821d2721140624484850c3e181c01c921d2722140410ed3b90439140690e85430a6a00e49dc85f1188e34ac68184b700aa2a5c35c88a50a01087629a86d50a2e22c4454884712024dd410e855319310876015821ca7234ee42a18cb3195e4dd625b8ea6a6b701540425359a30e34b29a8c4dd08514d0e423910ca67317642ea93388d73175435c45178baa175c36a85169a93352487b4f3782363cda753c5d50bae1b5429b93431d4e145a9a1c5d50eea14dc2dc4ce9813e007235cc7750b71140601685010aee0202280c5d901f2140435c8ce8993f327c9a186171a7212ec25b8c8114ae34da9a1cc9f08c647142a68c81097234da24ac5d90baa194424a533f8a6a497a99ec2b726254ce60488496993f327c2448c56993f223c64f8033250234e423385f10c0e187c65d84850d6a00ac6888055152e158c697933911ce229c1858cf0a6734cb4998c53508c9229e2ec8843114e09ac28082a101f2020a997c1e70b754cb62ea85d7026a146298ec4971197436c46547d18fb243a2235c55308d5114e3e884528937194424d53158eee183c33d530f8b8a49c2983c4490e5a1f0a97bc7d90a121b32049c0a90125141e28380e90d064ad602f92b4a5df10e43d252e98e561d3279dc7d90d46179411284e69c833cec18482f31c814b66007801901914b3e85d829ea58b193c961c88f040d4ad631a847ea53b1f6c35291c122c6464c1e783e1086a109c349928d10fa4a72370c6a50d061b8419952ab8bea1cda954c613260d4a7619990e101e20a72946c01101da0a743415261827e4984252528ba046403c25a8e508dcb1ba437287c2a50f101c94352818c2e119a93ec13f24c303b4870525d8a9247fa370c0ed05dd1b7e37086df0f85490e8ff91c0a4431d7420b416d82c605b48d951cf81c2473a88dc155033e446c2af52138e521c9c30247d78fae0f948c050ed895e43b431c52118a061a8c906c7d90d99482e3eb9256a40b08ec945520189d61b328fcc7d107ca4e7a466c7cb0f39229645288cca3ef10b494e4ad595aa2bda7e9cfd3056e0aac78c51f18c621f0a56acad5068a26f28f6c0ad066e1abc3a751d9a5ea00748d98053066d46fe8be833880b3016423e51af830a06e20abc02b04da43bc0ab518596b24b645f751618bf610a2687c5f11a1d3f4e7e98f3ea2ab1a5c9a0514d961e1914586513b847210840588e3ea25f00ec23251238f721ebc363415f8fa61b320acc15f00020562667cccf04cd44060f381eb1d8d43c630b8688a19b3d1c2428f42a18f29a457d841f15cd1fae30987eaa18b183c8804d939922364a4f6c6c113d92dce3e78b7294a71d7452948a18476228285ac7312749368e1e58da2a1671a74908507d8cc64ce2838c6112659417639a905c9e3b18d49f540db811a036a1e4caed17a60f245db43a99e3a0ea48ec925e9f9b00b408e8fcc9fc3135487d4fd3854e3e827e6d1f901993f265768bd3079a296a7d7cfaf054e3d7a7dfc24d0bc93cae00680130109364e7958d93218e0bf47294b4980664ee230ec61d16913ec60528409028e07527d3c00f002a021278fc05521f5381e0188e069e3b0ea4730c61725fd38f624290069c2b079c0ae80050175381e30c80ce96933d1c1538fa687530ea45a48dff8a12049a6eccdd920fa121c6f44da1849a14148a64d7181d2048a67ecd71057233f261dc62f05312e9e61d8ba69b2b15249944d8d8a8611a25a4cd8d23b209341d48b4908c5364e79582ff218d36466da82b91e992d2e5a58305062e35ca5f5cbeb1b0e0a9c6ca4beb85722faa6c7c6d1117536361d493af1175306e3258649183535c66c982a71b0935760a2852e9a83386475081e71e9534fe1538d3e9a130ab470a4cfd855a3c92669cf931d5e14ec7cd4c3b857a)))) (q (q (ReplayFast.packedGroup 6 0x96c12e82631f3e0a8c7e3426384c6099449b840f12da0e641de896b03e20b6416b82f3086e115c1ae835b04f5115e12f8fe4886f0e6412d8fa28823097c12c825b04ba3d648148fd708223eb20f8c1f1070e10da0f8c39712860e6421a843312f607c44a343bd879e097c12d83bd07761ec44fa439784be096c1cb93f112d50e5e09c83e3072e251c207896d230625ec3a98979048e4aec4bb87c9073203f412c85f70c02096c4ae868b0ce61dfc48e887b24b6115c79383a31ec9115e1cc8979048e0f8c95d89770f9203f4207896d230625ec3a9895d0ce61dfc48e887b0bee1804345839712ea115a1cbc25f04b2059c219839692eb2574207896d04b6251c92d922b07460bcc7d5445784ba3f641798ff6886f096412d82a888230b6416b835d06b60994131827a81fb03f41ccc40f12da257420e841b12f610dc4a3407f80fe01a46bd40fd81fa251c378825f04b21f5c2198979073a05bc4b986f5086e25ea07ec6f104be0964208897b08ae250c21a8399073a0f141f083cf029e25ac0bc915f129e250c207896d002a003c49e807f00d230f407e8da88f07253c4bc864712ed115e208918312f510460eb841108ae1e0c2bc897292e3097c12c839a8f071bc412f82590a6a31041f2839a88af04e4208c6f104be09644bc86f512e607c44a1816b07c60e6a0f8c1f10b6e25c20f8c23712f21f14207896d0ea606f412f82590822253c1f0839b029e25740f8867712e1104611b89790f8a103c4b6825f04b2096c1e6895d0822115c4b59327079e25d41cd817b24a1115e207896d12f21f1411b895d08220f34037924c88231d4c0de8819103621ec4138907245607cc1828782833708dc0cd91a8881f097c12e8427081e088422b8410a3030f3c8c0540f8f6e1ec4213940f08251eae23787aaa807158c05647478e861d1c3e151c98d821b0c36f51b1a3fe1b1a87cc033010540b6a018e95096a424a791c2ad1e451b7685186dd20592b5687c91b0922b245456a411383ca044a5a0cb411b912d2e39291c8933b1f2c4ce47ff96961ffaa17c7b90f4150b62ed8e8ca8571edc3d05429878a464a674d1c9118633a2141c5d90505499e0bc83cb24ce4a6aa13c56b0e6d472628791c8a8471a8c3634e379c6e508aa12cfc51e7e0bfc7fb54239f8a3cfc17e8e449c7f03a471f54218fb64602085c803021549de2169276a353107c8d442838d3a0a0aa0fc75d0f4142ce23790b2a83b0f8c8b253af80524eba7edcf671fb60bf4734541b8e5a0ef2918c2510052024491852cd84a2184432892cd04dd4c960128611264a09aa4b3c3a923cd18ae31589669fa702d408642a985523f4aa0cc7170f49505e35292f6a43710b490d5415885a0bbaa09c3b305394f9e12383d9030a4f9c1df4d0985723422a08c3831b25503e110845488a710d422944578f5e115aa06c3e522c9502e11482230411502635184e08f4f03d43d354078f961b2416486c6a80b17c42fd9228a80747fc85546e98dd214aaa00d21d225e081a9ffc24108660822369c6d3073d4ff63ec91c082ef02b493c8176a7f70f4c8c94791a4f243ec19b478b8f221e2c3e153f98c2a4f92278c08706f2299c3ed84f0a7ef1b9429853f58aee2a5a9f9c78d0d254fc61ec919ea7df1f7427853ed8ae62a5a9f5cb2715860d0c5b253e98c621cac54b42a985760aa232cc6590cb61f0a9e9d3d309054dee31d937aa7a706ac0e093c0948f1a949e944c7898e291a9f3c7b122694f968bc86050cbe43829f1d24f047e08d409480c121ad1c2e93c863d0e154f7e943844f0f850b9e17386a923cd1c2e09f83328e031c043858604a7af49e409f53c5806e4dfa78dc65f2789245648a8b9f068227e2228c43308a10aa615982a91e354f5636481c10d224f4e3e686cca7a34494066413183b604c40ae53cb8f621ef436653c590fa0bac0508336a0f305ec83c92e2a78303a419b487590ea1192499c65f1bad0c0620c830312660c0248fc419123e0c1c9b5491f923e3d341898e52a77f0134363499ba77e26d4037899aa77f01b40358a24a64f1cd499353b7848e46ba9d9c121036632d22c7c6650b1e129a9b0c4cf25694c0e9b084cf08ce0024005930308fd4ebe36a92a8a75b162c2984e3f85160cda21ec5af1c7d0816104843d040913c612384f0a7571b9c1b853178bb6081a47fc7c711fd358e36a8135262d15562aa92248807100c1b84c698c2631a219ec00b2501085611f8208822704d433e85e91ac5043608682150225043e19e80d7021d4e9612592ca869f1f741a7539f85d24e7605082aea72b0f3c82e4c1f8cba129a4f3c9e70469258612e8d9312c12e2e5c58b870cee307a344c6010bee1a229c8c5f109014d9622587d90d4a1f0a97dc365077548a68d086c68fc3140c91442878fc20a1a05fc02703ca02fa880c611264a41c2569c69d15a51a063298680a1f3440470081e91c8d095612a808f0fbd31262f990f8973b184c6248b9ca4df04d429d92698daa1472907d29d0a15433e867826aa29f1f6c3634ddf8392090c2e3820899d3169c4904c3f81ae492a4fac2232269230e46188b68e33468436641d187c245920e6c1d103991b2e0168ce88a9f49a43c040638d96153c03187d50f9e154430d87188d97018c1c5870900c5153e4fa80630a9e1b2a4fac06313ea15bc1c549f589d6) (ReplayFast.packedGroup 6 0x3dcc34387cd03e21a941848307089605fc85c8d47090e39ac05686351dee49148dc47878d0e1f348e487871c75430619e90bf8cbe40a285cc05321f140a630b8690a03314ec5ce500b80f24a027bfd21322a13dce19e8f398cbe273a19ec3071efd0be65e8833f17290bd601c86f283e307c419e936b05f20bd41878fa31e713cbe2448f8e85f307c419e936b1ee60be47d18f2e9fcb12147b44fdf853e4b3c0e392a49fb70bd41878f389faf008c6294e178ad211f2131c26305ea0c3470b433d8c9e07c47eb82f5061a0cf470b4fd783e2387417b833d1e5d3f1e7b684891af507c60f8830b05e60c1c3278fa31fb907c61838309061639cc19e81f09f5b0f446634fab8756331a7d1cc0d0be6471219ec33d25293e7e65a81f9835207e27bfc64f03e13d664b289489e7706a4744c63b019139fe5d0833f17dd38ee8c686049c734ecc65a8e15835208d269fd24f04691dee3ba877b200134a630686091c51349e7a790bf204d34967a28f4b1e9225a470c4d21a04640447298969203d2a5659c8a952031344e0f38d0999ee2112680ce27255e3d2a0c4c1890ad933de01388150ffa4dca3c2c0a50f0933d60a1819099d34cac52e4b2d965a402266acf4b1fa20bfc8114c93916a324a667d04b03ce398a656c6132625324e95b8ff691df234c4774c6fa23a179a634c6110c263c5a622c7751739310686d88a90936001428c4c3d828608d24bbc31712ed2ece32891b697470d0c5d143979e660e5a5c8c7db22b90d761ae843a968b2d145c88e7f05fa3f7a5c8c2ff062e38ea4b4c13503ce009c34d880f02b9236e04889768bdf183c328845d0b061b5446d85ef1116239c4b44b859c363d8c0f38ea2968b387c7be83051e612cce09491f5029a4b7a0e7c1cf225127d67bf92a489bb1b24327861709b9265e1129214932b112486c416182c205a422a449f848a03a411a4461893e1d8c23084e880ff0d8c213807e93270b8c0e7922f21c1263e30b93e492ff0984159897e931b109ca0e4989804e079c87b49878a86497a384c70927f10abe22283b307620abc9ef497f9e9e0ae46db475f87a21d7a4bec4a5094619942ce497b823e44c2390c3c5057e45dc5d9454f837a1d4c2a7455f80ba11fa288c5110e42157a4bcd31f101125de8868029263d25d636b83a306be439497c49738a9a21d24b8c01705dd25be004829a8d37436c454869a92db0c2c158932492d700a495449698936001493447238c261c8a460c31504d2210c42088f311d61bf42f69158912719143248a768f5305bc9ff45878bfe17d434644c980124d2225fc46508c60024888448d837e123425f88931136230426487a90b0d042e11d810a87ff17147df41879d120a2c85a827104e6061c8bc927a80ff0f3ca0783ff077e1ebc03f49658e1e1c0c30249618332358a192c3250f52488a02ec05d21e925762d7913a92af493c1034955815219a4176495181e600722e5c613056e4be49828268842b44e42f990b9228e1d8c04f803923c203248a285cb042a152c869494f826a14720fbc035013607da0e9d13903a525263de87b30e99251e1288cce821703640bd806b0f56042a316c62d23e124f649e90c09287112c89291412521179e3ba85e692830cac599493d86120c2c74f493b80561b5c954493984be096c1ea941a926f1ee43664921845a1f0a12cc25912c124763ad8986877b018480541a5834a0ef2201c1470805244e0148c6887b30f649db48ff8c1a4cf2464c5510715061e0c392fa913b140c79d484d813a4a1a031c06319251fee0318c448f07018c692477f80c633d2392c06319a91c2e0318cac8d13018c637460380c6349a300c0631a2513360318d2088b3018c694445780c6340222ac31b002a46ca21bc0271c2910460148b44881f2e1427343bd8cc611621ccc3cb253503168e980c4872f2e447a3435d82de081a1adc5ad11390b6612485e485af1f3c919427b80c633da0bfc5f7001e119a03fc22308a900666848d3f1a79005603f825b04ba477c97a927922060cc413d8015003209642e8868925b2258200cc2250f664a1200ac07f04b60064385807f23be4bd412d927904ba440c19882250f664a1403f91df25ea096c93c825d22060cc406887bd099a09ec00a822b0f72168c0bf42a38e4a33a20bfc25f04ba105c4c4894912fe25044ca897d0bb206f411c817f131e15d4322899682ff097c12e841712fe10fc4c686030036156c0bf852f1002168446489211325005634a801504b2096c007857b0ade02045d382cd12ae255449c884d12a109ee12e825b00fe0cc497a822501a21ecc34a910324f2477c12c827b0ff64a1415185cd0d12364c4b28945127601344b480b3047213f447f42a3801e17dc234427b8f66142c2fb800f0bca173c234407f80fe25ba132c9131ee5098e70e82f71e5d07c617983091c71068603481a083371d6c3d040fd8ace120203fc95d00fe4af44a7407f872e250c1de896b073203f4207896d126e006c12c825d078e01fc0f884110fae066c4b88fdb0af24ea20cdc3bd12d60e5c4a183c704c61f5c4a3843512f605e4207896d04b60e4c388897302aa16d475b82a50335098e3eb8947072e250c07e82591ece0e4c3888ea302aa25ca0f8c3e500ff0a841cb89430732005412c800f03e2098c3c1915b00fe24f2131c1f10732)) (q (ReplayFast.packedGroup 6 0x32d40409287001a00bc3a382e50736278617785ff06e121de1f4830c88570c34173817308560b2c146857d10591e169a580c9032218ea332c6650f8510ae0b98f7505cd0c361738173064e4614186842b116a15c639f9309127910ae0b981c105ce0b1419b80f1036e4e62186c1c105ce05cc18642e785a60fa416682d302e60a2c13b83e7061d05ce19a8877064e10ac03c807d13c20b2c1458c91065605cc126807301d20c6c00a844b00be0b9c92a842d046a0cf400b81910ae2119219ec7e705dd0b9e165832b05160a3c039807d00f203a418d801508960cf48ec82e705c602944b2843b046a1f2c9748190867b03a4225813d0f0a0b941cd870d087505ce45a8c9100e601f403c80e9089633a435e8645167204844f591d9014a08d40c88173067a4ee488a433d82de44ba0b9ca5f154e05cc19e81551ea105ce2a9817293d7324409e878512f74c241cd4877885601cc074831b002a112c08d887722620274865878512f6278616293c1006e4bfa4bdd2ed07351e163c28c3c90ef0c6c00a81f123cd0b9618d801508020b944b2839a88570b4c1f4842a8e03474c95a8354889f00e495f442b859a03a402f81c115c6479c14680e90896449401c8275023e25ec8e280cd0be6080c93b8dd687db17fc39b433f8e024e3219ec9e11bfa0c4475843279cc20c9a187d185067a0c3c43b432780be0b34169828f05160a3419f83ef089e11341f681c1064e185c21591d3241e3df2215c31b002a112c32f92e70c0a1e3421592451f8d0c9e193820e867f0b3414782d313d6185c45d831b002a112c19f865b0e9527ae16983c5059a0a2c13b8f1f230a21dc1f3833c90ef27ac32292b902f227e443b882124093c7e02f81c123ce3c7c79d4fdb8cbe18127e3c44b06523da443e82351eff005c0c849eb93d60d2c5dd4f7da226017a7b9c56b0f853da620280a510f93cee0748ae29e3f3c7c4994327864e479a79cc78d0f261f0a3a5c7450e961f0a78fc42f0d1d3bde0528e14893f112c86a849e8bfb08a41b6939e8ad311f49be85690bfa08d2735c6590d2138569d98e149c7745ec79d8080971b1ed43e086c687f70fec0ae49b98f9e1e8220ac17f06da10524a5c2732389250e3ec86c6909709c494048258fa62594909874c80bf037c02f479f82c64b7a3c8c8791095098e13187b713391a2e3ae82628b2b1cdc32c450792924bc21a3c347016229a21f8c63328250cfe7bf868a867b267c1a58a5c861f33a41a58824860f1964302426584ee0c8c11a90d7259d098e38687cb0f3d07c601b8176834f1b240d38ce9067e411c5d083cb171905de0e089c122f1017e131850704ca0bd413181f101d20fc4131817703e203a42838265013a0c1c225830f023a35ec08f817f090e3da401c805e861f098c0bb81f101d2141c132809d060e112c0bf830f0679131628292b4867b04746c3811f090e00e47be805f819a02b402f925282ef098c2838265013a165401681770191074e00991d882ef07c40bb92790b2a1e4418380e9066e3c7c7f283070a0e05dc0f880e9066e00dc8d686ad04c6099404e8595274249e43dc81d31e3e1e44187833d1efa13147c3417784c61654016850704ca02740f8817f06520cac029817712864a420bbc2630b2a046c2ca80530a0e09940f8832904c600b43c8809d060e112c0bf894b061e12140bb8f689297014c016844b090a3df40bbc177256a450c8f090e28f23141c1838f6d061e3e3a2cac507060e16541878fc68b2b3cbc6c345078c9e098a254c22b044a0822209c7b70f5e1d320e9c6690952074c2ca866922fa074c935841284cb0c1c7ed8264867b0cd45ec41d3813a19a48be81d309510c36892894a84c70c1c0f8833d0f22098c283830d1c3e39ac2438d3c861b0c1c3c8936b04c607c419e8507061a26e2131c30726d63ce41314791860e0cf471d81268dbf015495a879088531b7c373839c867b0c1c9b582630cbe0cf430b928120522324231868d00161534361941f10f90cf61838429061a4dac0f88e23090a122470f8d3d0c2e00cc8d18055067a05da31aca0714021bd4504442983e218d493c830726d6098c32f844b1dee39ac6bd84871ed2185c4f69029066e3c6c3ae868d08521b0c3164ef7860e07c431a927926d63db47e384851ed2185c01991a300aa0cf423e4635860e4dac31a89b99ed2121c7308d7a8c6b0c1c4dc826303e20cac194936b0cbe112c0bf8635015a185c814898f227a1a3436192449cd70c1c71dce6126d526e6183936b1eda3f1c24280531ed2185c01991a3015a0cf62b98080860f0c2c183833d061239cc0f88e3b137203a41f8c3f1066d38ee183833d06160bcc7ee83091ce602740f8844b06520cac4dc80391c76047408f91c51ba603342f885f3090e375c82b93c7253d38ee01c817f20ca121424490571ba6017c31a8a97256a046c8a191e109c9250e416823d128526e6185830705e60cf47ee830905ea39ca3c3c19104690cf6327830706121e1c0f88f730d0603c493c833d0cbe26e46a384871cd611f42b791fe937326e481447879ee60cf432f8309060e07c43c38e3b0a0e39ac8148687090e4bfc6a34e3b9ee613743c3c30706120acc0f88f730d4a0cf432f844b02fe43043b587cd0d0e291c3c38e751c760a3c8dc913d0dca1e8473792ff239642dc80c8e049c77) (q (ReplayFast.packedGroup 6 0x33e1ea89650e9901de18d80152596089419890e10c5e1aa44b2919c80b70cac06793fb00b60cac06781390382058406290f90656033c09c81c1048e016c062844b00be03a403b830d066e463c2fc8dd705de3bdc09441618022074a067c0c50656016c19a808680b70cac02f817700b64f9c1be83d880b70cac02d816d02ee04e40e08247018a017c06780c50896017c0f890d124f24e3c02e857708f9033e1c78161084e4a8c19b8183053a17c42fc8831019d016e1958177018a017c04e833d1ab20f8c21392a3132e375c02d91c682ef0cac4dd832b068e083c0b680c502ee45b419580c502da112c02f81f121a249e49c7824f069715d402e847c82ef07048a784c7069619fc325864502ee0d7603589c686974e0402f42af889a0aba1a3c32b067a0cfe065843300bd0cf619a832a80b717e402d432f87820dcc1e1416182c20e0c4cb432b865605b49fe432b818a017c0d580e906560914197920700ee0c341a3833f132a029419e4347818a06ac074844b00be4e3c0fc433fa31e17c497f432f818a06ac195805f013a4f7418d801503f6030c24f432b818a06ac074844b00be0cac11f832f26e20cfc06281ab01d20cac197937100a64ac219fd38f06f50cbe04e80c503560cac074805f2436027406281ab0656030c18d8015047e112c074805f03f608d486b805b0bf25052195c0c5035603a40b6805f068e113c197836f06961f2c9569287067e0cac9838934867f0c6c00a83370d5a1aa419f434b865e03140b6844f03820d7494992b0865f0314227832e868f03141a3834b06de017c21d8405089606ac090837ba2f64ac21b7d3b103550d769e983f3123246ac45a434b868e0314197cf3b035507c633f81f1090e0cbc1858e1e868f017c21d82e327b90c4639683d5133907c6184831122da4e1c33f417793320d2c519416d80be197c0628177085e1e4c3c6843510fa00440b681f1035505b618d801508961a94343816d0dc107c602f842f10fa03b40088f690f1a1e4c22583a91e361f0c8c6829d0772093411a41778d1e4a74349868f00be3da4062817703e210b411e887d01da265494641f182ee197c34885f50d1e1a9402f86931ed2112c21d8401080e0dbc36187c3049215f42bb873707a62654194919e82ef197c348861500be1a4c3478f69018a05dc216887d12661b84076928d04e61b0c062844b00be090c11a93a70772063c2ed874d06ba15fa0bbc177018a021c02f843b080e1a3c352844b06de1b0c3e1865f0d221864062834703e22e9a1a3c36f02ee031457d80cb15da26f45348a2b0b6e0d1c03585db1aa10dbe34782738d4a48320f8d17707661d2c1f94177a82e1a3a0b9d18d053905b63e1918d05ce0a72068ce1f05ee3cc2062c173253a05cc9fe817302ee440c14791d501da08bc11586a50636005422580c501a201ec8ec816d0f9a46e437286e7035a0532068c17302ee440c1b780c582e605dc881828f23aa015c076822f045603448f291d30d4a0c6c00a844b00be20bc0b68a470f9a1a143c6879b0f2e46e421c84eb24c2032c2cf86e5248a03140f8814d08aa29fc139836906120bdc08080071e690da632682f3061f39dc69e427393de26ac4f889f7016e16b424641f1871e0e14169416d863600540b9817723aa017c0f8843b02da017c0f8843b02e605dc8ea822504561a9413986cd0c9e4c5a139c7d902e507c60b9817722060a3c8ea822b0d4a0c6c00a844b03e21f3491091c10dce46e20f8c17302ee475407682730d920c3c0f8933a861f05cc0bb91d5045609cc8e087af082e20bc02f427382e605dc881828b051e475407686a5061e07c4616837b00f64764115831b002a05841b4827286f70c3c0b9817722060dbe8f291d500ae4e62139c41707361854139430f82e605dc881828f23aa015c076822b0636005402f830f0c320dec1b78a7e861f017c0b9817723aa08ac1698373082e196c81442738cb61d843024177863600540b982730f9a4704343865f0d4a112c02f878d0f860b9c7b48a4702ee0c3c37090c310fa0a3c14693e5248a385443e800b010204847e3430f80be10bc13941d38012074a139c173217e4ff20bbc0df02e64ff40bb805f085a24cc16983851ed205cc35287d904864c5c366417782e64ff416982cd02e61a940bb87d90bc61b320bbc28f06360054194898f0c2e017c0bb865f07ce0a3414581730d4a112c13983e927aa05ca139c6c3205249142178fc684e315fc2f1856b046905de3c68407240505ce0b9830f0636005402f838f06f609cc1388177085507c618d8015058607c41994765a3ce1ecc92b436f86de105c3b2860487db17e41f6430fa57a0c3a4f5ce671cbe12c473247958f2a1f0a4a5c7cf0f390c3e02f817306360054139817704e20dec1c7830f05864e3c93d8337045e11d40a6430f82e60c3c2bd9328861f017c0b98383063600540c3894b05a209dc18785792651252e02f817307060b441948ae3129605ca4a0c40503f610ea43bc62d08fd10ae870822b045e11546c6814c864f370c243903285cf1ccc398860482e705cc1739192861b0c6c00a844b05c6101486e42e787c205ca172c1cd0b3d05ce0b9832705ce0c342158c9110ee0b2c147828b051a2504194831b002a112c02f82e500f606b40d481b3046a0294943801d0e8e4dda172c44b00be) (ReplayFast.packedGroup 6 0x9fc14b416b82d644ba174c2eb18920ba2180c301006e2b6418143e3806e2e5a1ecc42108362f1a1c8cd251d410c2698d830882531a14343913d02510dee01b891f1e82391c18b8ffe86d31e3432d869086ab1cac0c843478a12137219fc03728490c2e3e686870e310c2601b8cd1252e319217cc27706460a7c9f9821e85ef00dc88742f3806e3f147fb83051c89091e30681331b3107c606f82d283a718445e141cb844a17920e0c06b134d068e03589c882d3074c21d40cf82d2068a03ec3630875017e04e91fd2621016e1b292de806f017c02d803700fa033c01681c1010e299c9da8445048e476a0e0c03700fa016c0e581c127de2b720e0c1cb006e033c08e87d90afa070436641cb80fa00dc067805b023a00b402f92ad2242072c9388adc8397017c0678037005a01f4956912125d5033e01b807d00b6033c278415fa20e4e7a067c1cb00fa016c0678add27de00da067c15f019e017c02d8037039609146488b8d0d9204640d481f9080a4e7a0e5c03700fa4ab402d80cf02be32443f382ec82bf01f48b640cf819e091403e80371c0e016c02f81a902be4a547b4931b234d033e03e805b006e381c956929502bd01f601b805f00fa033c0e581f1171a00b406580c903fe232c65a41f18c9e072a0f6c7cd06f61f0a0e5c0cf00fa00dc02d805f03961b245c681ed1922250c34f836b07b6470c2028e3883db01f40e5803700be0b1c1c885070771074e1b98416819f01f406781c125ed033e1f480ce82bf072c64840cf80fa037402d803700e61f4c0af82cb019e09dc19187430fa61c3c381870d1cd648a20afc07d006e017c1638391129214240af407d80fa15e492f8036819f46ec3a6872d053d01f602d807d09de033c8c941a7884e0ba2067c05b03e201f60d39193034e037c02d807d039600dc45a80cf0ae22fba0d3c03700f201f40e5805f07060f441c2837300be016c648816d038200dc0d385e125fe497c2f885f30bea15bc39b82eb088e1f0a0d3c24d1922097401b805b03da4d4c59991c30be611d20b6c66706d1033e3228e7e80fb016c01b80cf00fa0cfc27740cf81be074c0d3816d006e070402f82cb04ee0c8c06741d3834e05b401b802d0396017c0e987b50f760e1c9dc879c83a700dc02f81a702da0704067c11d02363f343e78b730c763efc2bf856b019d069e01b802d00b6017c27793b5196a20b4222888722f505b606f82f32326072c179805b006e037416581d302da09dc1918115023a01cc016805f034e4f8c21d83630611074e13b8323022a046c01685fd181a02740e942f387c2016c01b8115023a046c0e581c100be0dcc17982f71e662614185920324aa030410182f9219613b47df87af0f6a05142ce91c50be62f648999166861700dc08e81cb05ee2614016830986da105c3d793b91f7d0bce02d803700be097404e82e9219610b45d841f187c213ba0e5ce61006d05b60b68fd905e63d920b6c30b2259050e0ff878481a318ec0664077839608d40a18416806f01dc068817f00be05b41ec87d3280a1b1c01b83830d3e20920b6c07701a21b241a3805b07b21f4c363869f02da07c41aa83091fc107c602d807701a21b2445983db03e200447f0416d80ee03443e986c70d3e1ee40bf94050d92016c166816d08e60044176835487b301dc06883b98382250a0b6c2cd05a605b414f430980120044176895281a30d1c02d805f0612299c21a8309068e016c533848f01a103f60088f7e81a3016c1a3830914ce017c72d80df00b60d1c1848a6700ee1f6c06891350482032c1ec40d180ee016c1a3830914ce07043ed844500be0e0c34983b90c9e185c23390290012196407e80d087731a4c22684451ed2197c43691c306d20ee42fa8235284e1f0a1ecc9e900be109c9138e410e7e38da1dccf6923860da41dac235072f0ed43e1437d83f618ec62a937a86f718b4240872f23710da620382ea861b1b94297430981be017c32782d307a20c342178308861b016c169805f061a0f44663864f06d10d1e03b834723b90dbe113823302450da685f80d0868f193c6ff8076867b0a7c195c5f123890c364fe82cc84cb1ebc49b407780ee016c13292bd136d099603b805f086a1a3c2138265088a016c1258707273e4e04648430980b60b346638cc301a1099602f826501be017c03b84330c9e092c01c8445238a4e6c51d8bb1019a17c496f809d02560d54282855e85ef1af41cb4265a7b201da107c05d090101de06f807700b62b741e882d280ef037c02d9323041e21e456e82cd198e034403b8ae2841f037c02d8add059a0b4c1e8805b198e193c7d1835483a717e413241838be6119a0bbc543265105b613b832307660f7c0e087c2827315342e940cf8f1e1e5203bd239044a01da062c11f022e08d203bd1c30bf24b3a02dc0c500ee033c02d91e50d4a058487c40cf818a01dc02d80cf02724fbc04340cf818a01dc02d831b002a06ac8f383f70f7a1ecc3dc81c10d5a1aa4067893482af18340ab4139a3ce0fdc125876503821ab489b8c2c80ef01dc02f843502da016c06281ab23ce0fdc01b86a90d1a04e203bc07702db03148b6805b220604e48e992b50c9e03461b4830905ee03442438d7280ef016c0b6868f02720ccc03b81c08273016c062813882db016c06281ab23ce0fdc9e28139a2da1c02094c2e70f85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fce8008fff0eea3ff2182c0371da63af41828e0097df028c11a4bc7950202cc4e9452b8dca14aa46dc8db133d2f0e0048480972f1844637826a836306c41354b8d8c922e1a26fc4df15992ab66a180071b6126be55680b7016a26ba556caad016228025c0c677146d18c695a863096d72dac6a24b719e6a38941828f9496d70ae470d4b618d5e1e9c07a91be930745d44c18ff085cf0b9c1e04631a0ba11ec88b863107812d7605b80b5134d2cfe35780f50671181691a86049673109c19a93108dff36d46ba83171a851be623883708bd31bfc2f486f89277186c9a247699b8e1dd46e444f1a79e4e22141c23705050336066848089bb14f449d429989e2137418b83191ed903363b4862c810b021c1a3808505320332042c0cd010a4dbc02a8087023a2cde672848519c10a662228299010903360428087023a046c0668aa78faa295c2f248118056311214ccaa726dd07f652b9270819b0334042802d010e0474938811b26de07f48bd40cd810e0d1c042811b26de45ec0288055022a04740168811255a2a9c1a380cd27364a7c0e4916b081e193c90e80df05f615bc3328b370532400a59bc4ed169d167e1a3859f09052cce0ff81fb04692cb68fb837095b310b4102839c957300ac3874a4d9456293452e4349806e0d2452449fb93f62ae24e8c5fd094117fe8b785ff275919965b5866195fe1914580461d8bfa129a200cd9308020dea2fec6610cc90d3602691e709050a6630e9384842300dc9f541a785663d7a0b0c0370699021604387a3053213ac0198811010a497c0d389d1042215bc01b804d27a605848c983cf0bfa19145978b3d16fe2b4c5b74aa7890601340b041a7810e398401981a725fe497c95685f30a6a223c9dc8543154e4a2c56c8add897a12c47254ad99a423b4a52aca5512a924fe2e7893e93f7192c4fd8bee957327ec57b4aa78f46129251dd16307e50d0e1a18aa48b1f0ea43c542a98b1e1f0a0d3c1a723260aa22cfc04d27810aa610882a88823474c8be87a6855326ec0d38e61010e03e42cf80332562204401f8fc91fee39147f68fa10c12189406f8f3f192628ec1548029219e104418d895485333cac7d3808700660a6254acaf71eb62fba548cff70d6a3fc252ad299027d01f61cf807d0735069e0d38a9114a920c6333928710620bba548c3e5137529560d383d5078a39844e88061010e45b452a837b0aea1e8c51f8b65166e2d744118b6094ab021c7d38f2b00664b7c408808522da167c95681a707ca398452a8b4c94ff3b3429e901a82d31ee41d4816894ab01446c9830322d610143f38a95219a121472483172011069e0d38e6122da0dec8b18b4c85334b7c9a941a7a55a29541c18e6113a20a641e781a71b260cbe5b3864516c90a6601980871f4e3cac96f83f3065e1ec43de8b4d049a0a646c941a7834e0fca52ac087066a0fcc0198a5494bf0cd44dd4a559e564ab40bf91d90f7a0cba1a6c9d515860d345b24a3b9c8a3cfc7f7878581221e124fec8931572192c53a44119c8a3cfc7e282a9082127ee324864515f10d0e5348343152127de7f98e451fde3fd42068ec493d3191c50349d1868e021a4ddc0371699263e0bf898e927b24f469349b7806e33524d5c0371659107629d841c830f0f440c3410b89ea042a4bcc7c512f1258611b89608f2b19743ca499d806e4efa17dc03705f5265601b9104932700dc6ed492982fe2952375c03712510d5e01b835686a700dc1a94351806e0d42230c6a708c103b6076899287ff1f3c1ff41478dd6051a2c5c58b0a9217cc25380170bea14c2390c2770e410a1e1298286930b1174918428388860a0a4bcc3cb13a125a629d8d6292c305ec88d4953806e4d72089c02b022524de18b9100926b3a8475e82fd1c01013601b804c829300dc0a4491f97a62f5437a8bca91b70f344fd48cb806e3a8476983171c011d963b28ac088070e6c201839e8cf74d5433d48b580220a6a257c4af248e442a459c7d30e99221e25a903c9063102c1ce482f896a236a412cbb7172a2f345698bc88fcf048408c82348bfb2cfc5988b7116ce17f45c043c380b60f0a3d7c1e91b15128e05384a28f2f0304061801c8f2b185c34884670eb6002c60f47878aa615445e74785805225e231bc2e70c6d1d965ac83cd1479073e92781ce8ec339a425e90528e871a7c3508f588e430c8c8c64515a22e1c8220bc3ab0a2a105a397c62d041d1c8678e92db08f51c462a191188e1f117496646c58f5e1ee43624703890e3602092c24d02491c060e6859a8dcf3dc415c8dd0881b14e44b44147881a051c1b846e19c3a3db425c8f708d7b073464f467f994e231a326d17b0f0d18be21d836320e517f62768ad28ba71c8496345a19b66121c803459f80664d6a2a0c59f0b42150429745719caa3d3c17e8fd48abf06dc1544071804a01c2284c43b06c6105a283cbf31afd13c67488f8f06264192197c811065d073e0e7843a89bb388c18a8e6c893f12246be448d9bda12142448ddc883b008c4b0432fa55a435c19743d987b22a6c20e8aa888e7399418b8f6288ab35146bc83171b9111363e9940525ca1b1c3a6869f12c910ae30d846687ef004414b43b580ba385c11a418383060bb21cbc71107150c0e01b8c6519da0c5c6524299853211240b6840507690a6622482eb273e199c1cb427f8532) (ReplayFast.packedGroup 6 0x93406f82f91ae20d1c166887905760ecc96742f981da0d1c34780df059a13143c983d108724a9417c44c581da0d1c347842f075224cc8f34285897e15bc142432b9716304c3398c0e851b2a2c2d98b7683232a0c5af85a916c503b61f080df059a13145cf811f022e037c0c8839d08e20f441668039238a096c2fa8cf506e20a34076801c83230f445cf811f01be0b34736832b07d20f445cf80df059a0a8418d828d051e3c6c1b980392736141401c84670be644e406285f5243a14d45dd811f019e176c2f0856f0a86064439b812f17621f0c56c907d106225061f18487135520c6625868486570f445cf80df12820e7402682cd10620caa67ac5f10bea391c1b8432b823e045c238804d0bc24eac1958e469063047c08b839d059a033c146912523ce20c41dd80c519ea17847b9494187d20f445cf80df059a250408f8e6da38a00e42f8939b259d250606782cd009a045c14791e71e36176c2f0879d0f862504138856f25564712625cdff0b423cac7988c4b0046362c2d78b9d1cd9312e7958269107a22a47988c4b21e63faa798c48720093cae2438f429e47121c7bd4f1f9b6a121c8044f1b8f7221348f34ef78c8a2d5a5cfcf3b173d3b2635b8352973f0fa41e880df049a21e416692cf0be21414275834708c615bc5cf4e1f8b9a1e926bdc03d25011dee3bc877b204d2d6e811877720490e361c68b5a983700dc0678a3c907700dc5a8462d8c2220ec83844d18c5a1202204c4d1081124862748409814e1024490449b8122126a5f3cc1b22990d361a3834c819f4e0c0ba80ce848b4ca416941758af64872067c57d048a048c0738347019e03a42bd916d23fe118c2f885f30536470c5d38d9310ad033e122812301ce039438383e7037205d40674bdb9c3e37aa5c6d36d21e5278618c8d7a8b2f029c25244098b2e129a1ddc0a508e210244f0425f81e233a202dc05b07760efc319871280b7097c02d474f90ae49d45c64339815a0ce459f874e977b2b4c5a94ba18c3e4bfa5a2c55303711ffe3ff848716892e7e5cf864517b62ef45f38ad31741365e306860b0c123e725ddc1d30c123d323b1d2e122fa0bbc3b18598918b185c34688bb1a164a0432e800911892e7e5ec8b9f17762b4c5f24c6f8d1e342c637433b868e0cea5e2c1e70b811a166cb8d75178a36da180d4110601110e11d84428c6f00dc5ac41298d0e1a1431b81289d7b0134277844b0f8539fe685858711761cdc79c4e77a39e246c4ff4e6da02640942c190209cd73c8c6c14e5f806e29ec1a08a64860f10a439b83068b2b11141e785948d63354415c8e268293052456142bb8cb21ac20d3ce5f0576069a72fcf47056e3fc26ebc721053d349e7a59025203a3b443059030820b349c0828dd69aaf0acc15e8d56998f358415c8ea493eb04d429c8d8a926b00dc49a4129889204a2493c9f5099117be25885ee91831ddc460482f9942331a331c7cf124d0c2618b882e830f05fc0c3430386120c0a196c66306590f4e1e883d29cb709747ed456980aa15a220bc417052d391e2238fde9c8311249f141298f9a04a22f7c5370bdd1c260bf87089183183c460430b86161b220d0c3cd034138e67078e9d0a763a52105d24f0415041e01b8a7b068a2a2a082c107020a354271bc0b313b138d620587c297df013419984ee8b8b2fbc07e8c1e83371f3c2e2819a98cb4f5c4aa432d865a470a5f7cc6517de307a6f6d17921c12fb67c690a71d1e4ebc84f45078e7e4092152c0330a0e0a9415c80068397138427187b303951d56006803b0ea911062208a9c95532fb46f68aa89c3f121c83f43af88920ebc32c4e1789ca138c35584809afb35f429e85371e09254686887a712a129fe53f90169c2b185c9804e0793fa16dc5814dff9ab6121c7644bed8b5a16dc5f64d778e3a05ec6bb85609bdb16ac5514de59bca009c0158e229bcb3aac0148e0a9bbb3af47e58e351f9e10347e84ddb9afa427c29d8f069baf36cc0818e509b1b4074768853b204935f678590a30a72429a178c2f109d135ce00690c8941b13e427684fb14190a1e048828683871c7c0bc81c29ac706dc6b146f78dee09a26b1c3e9010919f6306867c998f05fc9a386ca8a2b06dc04243318f9e3efa044c089198d03d699385148113474c04440f1a3da03c407a847c81130cc495a85f1011125fe9eb8c4e90b725fc42d8d889a4b34947684d5990f24b3a693d0171d1e04046f54d259ad6040470742a98bba0aa2690d2792782142a674d1d301261e9a672c3b1053d24a67d68f1c8663474c95a892922c20cc2145c28b0599338614f83df0535335613b8322987737947a382b91b5d254678e82971876015c27446b18d621f0a077c0ef12a1330e3d9942e993f11c49d54c918f6250aa358c7210d610a966f082a51f7131be89e87a08dd31d6c3744b03a5662c7253cca790b6a16cc5814a7994f216c45354c3f8392166a0a3c1470e41110e2218c3e821b02cc0864c658cba327a1e9c3d3010931567b88ea503ce38724b8c2bf1a79102e333840b12e24eaa624ca69016626f2622c6770df930f612491ae8c0b48fc30246798cf22102616c73f0c16107223dc47b08fa17e49af4c0d8e9e18c42ba891891b7236c4de4acb937e01ac51642a3957a2b4455f8ac715960a8c564414381960324008814296bb2d7453580b1137d)) (q (ReplayFast.packedGroup 6 0x4a74545824f2592192453240e181c215d454640e185d215bc07087d923fe2672070c0e1069a0d1c4d484fb1505084e1e288d881c3064c0708213135201ac11d8a810c8a2a2c94e8a7b01ae1a740888a85100e140c40e839914fa4a845328087079e0f346e140e181c226a4109c34705d10386035823b1502038453e864507322a2c40f929d031a462453d40e19502038413b939481c32a0439c80e101ae29ec94e86cf0e9d0386540823b00d619140888a8b10064a7442c82e280931a5402680e1151a0a4c1b48a8b068e1a8c35289a9150a29ec0248a1f00d608ec89588071006207445c88590732218448d8a7d151209dc9ca8a8080930da454586a514f61a8c542834713520a4c0708a8d009a1a543de857715121c7423790b32682227c4518a7d1172217c40685611236084c13b912b009201b4532436981c20d463228a8c81c30384149c293150a1a8c1a6ca8b09f22a0a149c4f509e60a4a070c57d01c10d26037830f94ca4b5c540430781b244ac3d5880281c3287c1a486a914f61a9c54280e1061e2a2c0268695060d0d2650f830f1516013434a83490d5a1aac53d8a8501c20c1e1998575134a2a24547817b0f561f1c47a83070d7d0d264a289650f661ef43a6833387ca2a02187c04d068e1a8c35289a9150a29ec2be8a1f00d608ec8958803113642cc2ba8a88860f19c454142e98c8a2a2a171c91b14f50a4e5458347135109fe04281268257033c042812a84cb033c0424247888a112448c421f8c261bda0c4c72b031107de5a78b25177a2cd20b2c0290ff202e2041c085019e020a0a3c02904d504f61328374825304a4191827708921114730861701be118c166821e82533984091c8c90113193c44781f7011204a41e883e907c20b040918373216e0a8428192b50d82176c36186b30c2e4a04231854306d2002400585350ade1c843e180ed0a3e1cdc18d8c270ed610bc43e813d006e051c133824713a6059418742479e46066a0a3c31b108221941a8413da16e0e446ee824705fa37fc342860d189604d479841238d821b0c0bf839d0852185c9408463024600342b7813d028e0c1a094c1f70112223c0bf8128843f15e42bd83f282531b042f186c30c2e4a0400483f10f860da491d8128811307dc447821f07a20fa416080890d1e185c231856f1cfd02262f085db0bc60e740bf868f1a16142c6378cc30f4232442f9840b0111087e0fb85e1139e4a0432c800907e107de0fb884b059907de0fb86c10d86223c281821f04fe0e0c1b98ba7216e176c30b928108c60a141b4800b0a6a15e42b7857b0a861f0c28f83f30e661cc41d08e5b0666299c6ee8391050624d417e8e5513b6390a141c99b270a36aa13fc21f03ee223c0bf81298a06185c06f8463050a15e42bd812907e5087e0fb85e30d8648ec21a8c270d260f9430b902908c615bc2ca41f783ee05fc2ed85e1059a0e0c30c8c6e83ef38542ed888f043e07dc1c183731e5a0f5499390b7174e06ac2bf874f0a6a273c2a1868f0cbe19741c88ddd0ed60bf4123ce55173a393a0fbc21f0bc23cb40fb421f8bb6223c106916303562b5410f83d513f9087e2f081f787e61d1432c89ce83df33a41fb84a6833737c40038d5082d32aa422041658202001c6dc8d69048e360a09ec39d08520dc4302917f0d2504a61ce86c10d862f3c1d781292051048e72d86331c6903d670c82b91a85022616691d301120a7c96780571241039e11c80b303dd0316383812301d24e7a061c4f109bd017e02f80e70f22039c0bf805f047e00d40618117018203d486b80c5253e493c09e939f068e45b417d874e827b0a4c8e340f581ce00d40678a3a81cf017c01a823f0866033c1f980e710f24c5a073c0c3022e0304599817f21ad017e02f916300be00d406783f30a0a0d1c8b6839d179e0d8c5d3859f01ce387c0cd8875097e1bb47988db081cf431c7ff9389279e1d3a02fc03500be10d41a389fa80bf00d402f40d19e96408c80783091ca1017e1b98383019e0d1c1268505027a03440b283f308761014203816901ea017c09180e501ce105c0fb405f8072017a0b4c0e905c64f7409140d1868e05a41e7827f049a033c01c92a517620344286921c82d30934282813d06e60e0c067834707e605a407a821f04ff0c043a7421f849a0d1c01c80d1076207de5d386611c0e05c62ed85a082d33cec8f38039273605a209ec347009a04f40b2833b090600e49e84165866a109c174413d809a00dc1c180cf068e479c1a68349079e109c13f8ba7159e2afc55e8ad114ca2aec5668ac50f921c7c3a981bd02f20a0a07acf1d01e9047e1268b7281db1f0c1d9821e806b03b401a912f02fe05940b892df15c500d6076811f02fe093401a86ef02561e7c068411f81da0e241e881f7022e047c09e817f006a033c16690bb003a1e5c4f3856f0ab9198e3e392d2898b3ed42768b6e87774e4423341a582da06943e1433d89121fb217ccdef090e420a15dcd7d1bb509c62438e7881db09c406f80ed0dde14940938927024e0b341e8833c84eb36bc243900284e309d4076c34701da141406f82bb04e2363c34787cf1a1609341e8839d05f2356416642f9822e0b347238c9e84e3037c0768347057603a4126828b0d1e1f3c06783e9073a0ea423891e7236a0eec71a866304e10aee07683470a0a1a3c3c9878d1a16) (ReplayFast.packedGroup 6 0x22a44238901188a235a152c4e30e25095e49c85908467184412b40a18466028203bc44700ed0a763e78614852f1f64a1140a5868e029212dc29d0bf6096c2f88ded052d00f601e82a48cdf0f14606462d807a1d52105c17f041518563ad88328b231cb43af458f8d9a04a4363458796ba012435d89b4867b08dc11c899e85f30cf417c449f8b0e121424f45878e063dda2b5c485091236fa257ce39095e022429c8e98895f14dc29e8e0c85db334c1768eb30a723e5a176c5370a7a3ab2052c0a51a1603a42c3898e814b1a3c913842f095e0294913875d137102962b5865f05da029471992268ad7033c32f931b05da15ac12680fc8ad74c6c32f82ed0b1e15ac126939c895f185443344a38a9a49c218ec3e101090b0630b935684ff033c13f42b1804a00ac6b342898ca212b431c90ed21b613fc87f413d8f9e1e2c2f24089827a35bc1448e130112047490e857b196a2532044cf0b0512384c3278f1705623c0c25686b5027a35bc019808924be05fc2428ef900aa295c2a187011e2a3c442c18c0a85630a24709813d1ade00cc64e91c524be17c42f985f72272121477c805507764f1c36586bd0ae63cdc6b94289827a35bc5d08eb31cc23c5c18b82891e2a12f478b80891daa1adc5b24289827a2d246b74257896a02448388bb30ca212d418b81470b5e18b209eced5027a384c2438ef90c9e3c5c35b848905123c2c9b08f0314ae037c3288f151d6612c44b6413d806e008408082571e2e0ac409e8f03012202f43fe8845110a35ec75942b184ae3c5c30b813d0df23c0a09ec13d0b21095e2438ef904ae12ec25a86f71e15095e2438ef90d6e18240808021015600dc0308089095e3c0c981812714090226359866f1ade022478b8ed5006e095c709802102021b2430484871df24c0c78184b5095d095e12b8c2f1d65095e1588f03011219bc12b8d6e856300e43378d6f1daa0ac401b808918d20094135884111d63c5c359910b09621c1a12bc6c9027b121c9818ef881133b54044866f057a35ba044c0890c9e384a044c66f1ade0d1c12b8eb31daa00dc08089b501120b0476a803711b20d1c4e94089868e3b5401b89b50cde35bc3598c9d1d760b44021862712a60c6c18e8ec3252a489c05280890279095e3378d6f04ae09841a386b31daa00dc08088e9090e26d44208ef905a6219425183528cdf39843374707a7723c5237cc4b308f23c5237bd3031e051afe02980828cdf3b5402689428587014c1618082855b00b493f428984ae037c75942579d760ab40218627004a18342c884eb0d7e099c867883d1092436c144866f04ae384c01c930308ca193c78185351e2e4ee42a18f151e2212c436d858315a6310212bcebb0d7e19bc01282ad04ce210447588450ffa20f486d85910c1a095c78b93030bbe3c0a12bcebb0d7e1834940800b004a0ab4133883d1092189c02190cf06364a5476182571da91afe01b8ed484e309c46a646ad8336121c84246ab8ac63a52354c0df0d0e4bfc1a382d30252037c97f82cd05a6119c00487cd02fe1b3438c8a470e0a190c1d587108d4f0b2c390887e867308340244059815a2cfc02c83388d0b2fcc3bd8b5a8c7718ec3f34661806e34047288317204518ee66a83ae8c67154c92f4619905a181602983ae8ba316dc74d44e381d204aa1a8c03924fd0286050835089c303c494c432d89c20cb427145c5819e0d322d4c03505a50dc623886f906e20edc31d459f8cba273a07ec0fd273916560678a6717220de22c2c6d51991143693c8bc885d305ec11b85a905d205548f444f1819e0eba26fc613004a0ad413641ad8046050615c8b9c805f00bc0d6814089470c6c494448380a600b40414441a1de056221cc0a71f3d10a62cf8a66882f187400b93f686e300741488370881706b404243b18762174446492ee836318440d843fb88c611942f88bc287ef2f4c3228bd087e32c9c5b2834513a90f562b3872e878f175c2ea8c0486d31c5c1b443b38bc600b408e8e3a8763223c2e884390c9e08321d7c2cb01090e268e984d901d90dd6209879c86d31c342bf4147805230cc0a34355805200946a14351a50e0cb43e1434d854202142e94349a28e128c10343339c6e2d7a187c23901624732174c1bf0b090b8e02692f109dd0a4e98383548093012450f82930092287c1718a8b15024bcc3258a6485c70d44024857d143d0a4e2be8a8c84271cb493141078dae04cc1fd40e182f64812024ca81049e1f748b19135070e038410993bd020e26a41a38a8b0faa0384544804906660a4c209874d260e29f41718823150a141427393e90a0a09345538da085c729f41e3830e8527041c1a489a8820f0384544829314f605ec11d80d7020e0b8c1e282e9151601ac90284ff24910ba617183e905c60f14149810714f6035c11d87d501c22a240248a6500d247ec40f818d24020442171c293020e29ec06b823b01c22a240bd806b069a1f540248413260e29f41e38a811b3a2992109c21305c5041e0838e5f15ae2a02109c2e9135201ac11d829301c22a240c9864515161f641b48e5f15024a84222824f0426420483c8a8508da140c44e940921d2170c2e24369852629ec17489a90c8a2a2c03580d704760384544817b1502084c1a6d2051506207c27d91e285d30d1c545857906a10b8e2bc8a8c85272a0494e8a8b06a2))) (q (q (ReplayFast.packedGroup 6 0x4b40fc41ed825a07b2361c12d10ed05ce09681728d4f04b485d4569825a15a202ec12d00b9196609687468ad704b49bd455f825a19622a8c12d27ed06d609681b48a4b04b49d544ad825a290a0a2c12d028911ee096917a889704b48a14449825a1f0a11ac12d04690c9e2b58326888f14bc07fc12d01fe1b921ecc23b243d0e361ec838c827704ec16b922d071b0e34024444597462bea214c2370fe90fc62b7891e874b04b43a543a38472296c06789ee82930e8c0a483e113750e8e8c989ba873b04b411e8d3e82c313fc27989fe82930e740a48a5f02c10e760a4929d1375084612490de829326ec108923d04220d1c01b81488423084401b83f0842308441a789ba870308ec933433986f62b5419c436f899e11ea196c2a1065a02141b7855e810700cc041436f97420cb2178cc4f05e10d860968e8886bf0a8428a432d81be2e9a18cc31922b10bfe06f839c842b4a644aa832c83eb037c752833d1dde0d7c663836f1dda0e0477481f51c0a08cc1b08ee683eb0e04774836f1dda037c752835f1ac20094663833d1dde184410a8267108223ac97680890eea439c0fa8ee6842b037c7528215067a0bfc777438186be12246b0436f86be35841b784891dd10dbe19e8eef06de037c1af8cc71d4a0cf477783611dce194452b8e05096a24da17fc2ff05ea3afa1b0c35f1ac207d698181f486bf4bfc30d80890066037c752833d1dde4ee477687a50eea0d7c70284bd062e2da21afc12d01be3a94128833d1dde0d7c97f861b01120d84772862500664ee4776925f0a863bac2f78ee70be618521b7c6b71d8d0d8697f925f042a4f6c2f893ec86bf00cc10a8ee908ce17c42428ee527ea4f6a10ac35f042a35821afc35f019e0cf4777808500f20d8477484bb095a12dc7028ee71dda497c2e791e086c30cf4777811d1c0a12f49dc8eec842b0d7c0308361025a0d7c19e8eef1dd2049c3778525095a3b9c8f0910904290d860fa833d1dde4c0c77384b50962381452b8eec86bf0d1c763803716ca3b1c19e86b71ddd0cf68b1833d13763b1a19ec64f1c0a185c23185510a9a3bb425c84b31dd23b9c3ca859f05821b0c3d041f5890e3b92084c239021207d2199c6d50a7604d49b4432394ea02c45664309935e0ccc02443039422283c3388a0085b736d4813901f185a3b4a153c8ff108623cc39f853d0eea17a2140c73f0111091e42188f30b0908c66dd85f5230d089e2b78464837306640f381588273117404887ac825b089c0dc84eb088a112c0968139006e1eec3da84490f7e3af4281856f03ed08b619e88a1144106e611692ff045a04e42f98ccb0a9a089c730811d01be03e409680370a0a12840dc8c7b1a3634c42598718837304e41168ccb0be6089c0dc85050942037c2a185530aa2153408e80f9054214d4118824718fe316462e881118e1091e113822d023a04e42a68ccb088a037c07c85f30a0a1284118812d097a26ea118cd1719620c2463b422d8372037c19182770599089e09c87b5044e33320dcc44b064609dc2228429025904e609c812d089611140dc822d122a021490e836e845b037c191827724be0b320dcc7c10f6a46c209cc44b025a111409c832304ee10a209cc3e7019e08c41138139168a037c096832304ee1f043da844b088a0b2c48a8e610d8d04e6067812d0f821ed42258445027246c448a413981be1eec3da844908961a9a096c0df06463294153812d19de4c2409c87390372337419182770f821ed42248445059a0fcc067858f040b191457b4139864606e466e812d19de09dc22293090e920b3457c412d994a223c643802b0646184c31382a7118e210c479813919ce4cdc66d86d7025a1bec29e8ceb24ba295c67683030e1e1644671412d911e321c0dc8cdd025a14f46758205036e30e4244934e840b223c643812d0a7a33ac39c813919ce0c8c0dc8cdd04ee112422283f3059a11d42ed8b36825b1ce44478c8706463294153802b118e20f4096813919ce4cdc66d835f06c21b5c0998543108623cc42386270c26094c22584450e461dac4c083a5106e0a0416d8cd082730c8c65282a7111e321c01588c7108a205441e88a90daa14ec5ce894f21ee1dac2c085af03ae04e467541b9878a0c8c13b8231088e089c116844505560e8c66d888f0e560e041bf82cb19be0814863870d048e4c240dc472b8746336c4478c87266e339c677860b0e7e1614485884711fe037c65243a3911e0c8c1d18359078a321c395930919de25d429a932907351cae643832305560f1413b8231044e11241688c39037228a238ccc7b196e1e1468d4713868e163a383c07500f60072371c7070091058e2b186e28037033c072808501ba432a009c01b0026058c4ab47078e0e3bbc70881eb1e251c46036806f134102fe25a80be8173040405c40c79726031a05fc3190ca202448ac9247017d1c1e38381e903ca3a6a383ce7303ce41b2381c13517191be636b91528847220421146f783d2079474e46bf940a27a44df467b8c1e19ec37e408380aa020a35ec2b11d56008c6c046bb9a7a27846c345ff8bfe037c7504615a27200cc08e84d3115e42f40fc93e1010117fe15082b9054e356c75a85fb80661afa23ac4750be22ed22c8c58b0a9211a4005800d0bfd0276000826e80e302748904003a61a000c03844e38c1e1b5429d926f1162) (ReplayFast.packedGroup 6 0x436c31c8d192606497c68384871899125e68a930308b7121c68144598a6a044c29e83b502261dd430785d908b64ca44478c8d19064c0c22c402f897a175401781d70b7e1256156910c88b7223c92f848718551166647831710a50ed60078113076a14d422c8d330a7a223c64d4459801e11e49dc8b4910ea17d40068c511a5a14bc2b184871a190ed600784591a1a4c0c68e83b50122003c08985d90baa12cc0f684971936223401d855311ce11a428b85f526b11166007811308b634cc4478c9b004e079c21c8d2d0a86497c22c445b969211662438c5083db02442ec85d509664c740f644399a92145a1dac5db1a650ece25e86b886df33fc2c88d0685830c5c44241ed8baa12cc997400f8c2e0b04327846b001e323c62d81ed096611e464c41ed82923222007c1130c9e0b041d991ff0a6a4a04007800b0012037c30b92ff13da175427b81ed08720dbc65583b5196510e62ea8c43189a0ed625985ba86df175431f883d115249bc1b785d5107a22a493790db267212cc2a18d2a83db31b462f8c250c7e20f486d8487012e31ac631865f10ce0bbc348875d03d90ece30b86890c020ecc27b8782876717542599339111a239c46883b300c614f499743b39b76152c29a851709990b0630b859f05821e548ff84670012002c0078c1f0a3e172435181ed11390df62a18c7286df150c68a42c38a861332156c84711a9044e1568d390226193c64041138586044c68f83b318ae11641b78cd91842121c688436f811e09440898d1f0766315c01082ad1a72116423591ff2606022429a8d1108b601141da932d026a1f92089c2ad1a721754235861723fe037c044853519760df42598d3724ba34bc9968113115633ec445898b06dd0ece1568e611a710dbe04b8cd8855b0ab4161c0df197500c601882c2855b0ab401286110766320415c8439107a0dbc135443988b217642ea85d721b622a42438d112606347c90e8651092a127429a84b1000a34dc28c85491a5d0ed62a18d2e87670c5c15684590bb2221441e90db090e18e468893031a3d0ab61568c56873b028c21c42ad855a32046788149097a2d2469b42ad855a347c52b8d3709620df2156c459023a0ab21bec14919e10dbe01b8cf0869301ac1ec921903390bc633a82da85470f1422842119b92370c25d8d44838f37846fa8df31ad2353c05f8dce82bf1b1488f405d847a033c1d8857b0aee059c02e836f09d6176c2f0839d0302057c281921d24be037c464846508c647fca009115041a002c2f9822b038e106425384e900f61a5402687470ffe0bc20afc0cf06de057c2bd85e12486142a0afc3b3036e059c1b785db047a05d410381c7041a44541be839d0692033c2bd85770bc206041d8812904220e1c1f3859502be0c043a3853f13b20a8c0368dac8767059c1b785db02ea08f4103857b24be46521bec36f0bb6059c11e80cf045608bc254820706fa059c1b785db047a08ac103822f019e142c2f083b323161a94067858e830312b429584d90a161a940c0439d86de176c2bd823d07390dbe9c1857b047a0dbc2e3839d839250021b7c05d0aee15ec186c1c5041f18a423241c590ea37620c0ca4515c214b2066c73f194e1fba02ec57b047a15dc02e820f0be2118a02ec05d0bba15dc1d885c7038e033400493b880bb15dc11e81c500ba08ac26b871880bb15dc0e2836f0bc2059c2bd83b1047a0e7411a83b500ba060426a830d0b3649dc066439d838a17842bb83b1038e0724066857b272d07162bb857b047a0a14a00846508c608ac0e281c9001217cc2538e1685e32d7c5ba8b7b11ee2dda03dc7a705e101d60bf807b00ea0e7238cc05d08f901663c58b9928522e943c28a5100b2279438c806b09f615d45d580e1103e06343bd4719975e1c643228bac8e332ebc3c28a5100b2279438c8ba901b213d45cc878b07b2201c40e8399171e4a843258ada8f1700dc595478583762e623bdcfd316551c6638c921117591c663228bae8d2f48746b846598cce1962323c4490eb61c62237c7c725a10ffe6ad8ed3227e030a02cc6470ef64e945cc8b51068e2f7c02c8be307fe2f5c34b84f3132623e445c846f0aea2f72237c34717be4824324878487ff15d428284e080b300dc1a38bdf07522f2c33a846f0aea14148b3929907fe024c02c446f875203a45eb857517ba11bc87080f1014a40223c2cbb9030e2bc2323c785066a4af456d83470c8e2eb23c2c3470c8a2f7a3bdcbe1066a2eba206d051209a399c81f840d1dc51d1e6c687471d9e14dc044475f809a438427747559c56079c7cd47539f26079c756474b9b4e121c7f6456d9dee2d622a8c5510ad91d1e6c685390a7a408230ac2cd12520b4a155cfaf056e0aac790412d825a185207ec12d01f91d160968f9e86e304b41b845a9825a16a209ec12d027910e609684388e6704b49ce437d825a0df21eac12d07a90d2e096834a871304b41c443b3825a0eca20bc12d082d048e0968122806b04b401a41a5825a0692268c12d09a1031609680c481db04b4076405f825a017a0a1c12d02850aa609682a88e6304b464f452b825a14aa066c12d01990c36096830c8c3b04b430e4471825a11c2397c12d1ab91cae0968b328bfb04b42fe4719825a2742387c12d1e711b9609687e682bf04b40af464d825a19321dac12d0769083e096820e83f3)) (q (ReplayFast.packedGroup 6 0x49641178683010a1d948b68943242219bc1b5894080af0f14a10832502de45b4115912324b21d943ec86c7087241f40c5805708a108ae1d8816f20524a042fc896e82df45b4352816f21c208ac112894304e6176c962416f8d4a250c1e2832506520a541b390fd0afe05bc384839a86cf0d9c4c744519b261cac17d4325878a114448c42d5837a0b54192430782f608ec03583068a9315242a5864b14d515162a285488a97152c54e45718af6164a2a5c5490a8a152439c854b14464a842b88a988b2744bc61e45718a9215142a48347135a0e6440f818d02922a7494e8a9301ae48441ec84f51555105e2c984168aaf485c8954549956615240a48347135a15f4511823b00d615d4557817b060e4844555430789ea0c1a2a4cab31562152454e454b95664bcc2a24549849e4b243248a6a8a8b1914558437d887e06f41be453f814a479a29cc5371249027630986d5182e160c480890b1152211c04e851c84b7096c1964459a60e0e946eb82ce80a3328402884588a5b15e490e452ba1f61b1a292cd531a7a0c546a345218c2232b43ba86788a3300dc10686e28a2f1dd40d844d9908617b43f444d5a0c6419c83084611ed913361cd842d0a4911860158460872b1a6c3fb839489833b4c250d01f0046125a24ece291c223a7c85b84611d2d125e2d187471da6409c2308f4c892b3e1c2308f0088d338347128e99195a210c4798e4f1d2e1dd449785ed006e06c2230ccad108a205441e88a9173a49bc2d790f688b740740808e9488b3013c3954457868e00b204cc0370dfd00b60168098888713ec1ec8899098110e6390829a802b0c6c00a917887fb3d247fd901f203a403401283c7862a32fa1c0c2cb05a6014c6eb400f801e0e021dac00f08850ece007915686fb003c925436f801e237a18cc00f0fe50b0e00787f0855b003c400427b801e2382103c2cb1a0a0b4a03ac23d040e44541158075232908767a38fe71d9a29fc0e98f54840700dc2b841ed8cba05fc34386cd0d464684250863d0b2e4f34005846882ef18947d2416383921ea2096c74d08261cb4596411383ce3b3a083c4b102923d2438d8f4e8193426c8498cf31dfd02e62a281628137066409a85392619015608e8097023a015402e929080ab015441640998192025e04c809b0e8901c62598148804300dc01080b880c7171c0e48243040d00be25e8148801f23242ea8113005e018c4478c5b001e4ca492f8c5f184a18fc41e88a9090e31ac2328463001217c4240926f0ac631ca007c02f00c60df40178063111e316c089800f18fa175406f8c5f09c60524633406380e2018c007811314ae487406f8543025a05dc0838d2d1a56025c24b41078226145c458884703da041c45341ed801e18fc65c41078226018c08380971956121c9818ca882ef04b40318a57111e003c0898c9b1932025c2438c8f26063232096c063243a150c52b888f001e044c2ea812d1856326c64a8c99023a145c3ba8097115607b4647412d80c6487406f8a5702ee0474096921d0a86037c52b800f022617546578cb91966145c3ba8097115632ac0f6c8cf115e075c2de412d80c6047490e854314ae003c08981ed1a5a04b469541ed8056175421c870303ae064c65e412d80c648742a191c50be6044c04b8107025a3452083c5d5020d05de00781130baa4dd46288c31189a041e2718ea6812f12c410e4063805e1a2403180718a6a4872031c107005e1a240078603022600e40bb84cd0a2e22ac454888b120248742ab8063218a09ec03882030e4a025c8f0860082ef041c01786890072152423241078f06003c3018113005e1a2401c810700c611942ea91c50c3e1c2c0bb84e3058505de75382c2820f154c43a845b099900be0bb8113001e180c15684cd06de1e0c08380630a9600bc385861f1b75041e29e81ed0c021dd425e8bc511a223b41fe8725015219a4469890903ce009c307892f020e17b43bf8319184609ea017c4bd062e00bc031853d0463079c684817c805f0ab4266854b005e08c422b402f855a13343ba802f090e1fea1b7c1770226003c301836f0e160ab4266859109aa18021b7c1770226003c30182ad1b2a1332156c2ad12e61e0a156c4bd1d4d05de1e3817708b20ed408980df06de116c1568c83193212541d942ad82260ed422c817701be0f1c1b7845b055a11842a1849c88c311641da800f0226175c3ba84bd07662354468884711da05f41fe84d919450ab66558d19191e0ecc156817c88b7152c897436f8b4616442a4846324be11942fa8c43001a14bc243856306dd0f1e0bb8459076a044c1e38d150a2e22c44558847119e0ecc68c8c8501be323c0be8caa878f11641da811326060f1c22d856f08c1116e92f887508b6311a230c00f053a11641da81130bb2175c2308bf7183219dc5b6446181be4c0c05585d708c2140c28285190a42280c50b8671142914862eb852118122ff460387750b8619246958cb3114a41c2290c0b3156e19c455a45198b8e42f412192c2878f17642ea85d70a320f1c60a8503183a19d45be45198126147c66b851907fa23bc1d9451f8ade21d228cc5db1a551366049829d18061484604417788b2044c1da84b50bb218e444688d10d72239c28b85db1a5613540bb8cb289ab1764256c6392686224222cc4590a6a0ed499485db093b1764659910d107a) (q (ReplayFast.packedGroup 6 0x3ef49818fba852b117c85b8e8f1aa2383c74e8e271c624c0c31f813504a2138c02184931d0d0a4625884bd04d20a4411f8e212606388a11fc23f08c10a4674993031d1509a670593031c1108fe00c82b9256a35342678d4a82bf3e349818f84824b4f6c2b98272820b08fc4ab40eb82be09a4275856f050a0414075812504e74bfc2f88a96820b09a42b780ad0af6037c9ed82cd04d21534275857b27b615bc33582910af20a14251815f09d6138448a8105096e1992082c4eb020a394425d86be82bf09cc134854d0aa613ac33580df119200e48e285f1278e057c364856f09460a140568a97077613841668b9301e6328448a81d70e563d2c8128ed10d0a1faa148c29705090a263d984e48407128c5e8415f896e05248e285f1007209cc134854d0aa614d433588c90d6a0a4414a815f18220ec42448dbd051236dc6ad846105420cb49e88202852b12dc0a491c50be209a4464877509120a246db4291a38a17c413480df096e052424482891ae9057e275834702be282427a87d117f509ce134854d0a8609cc1488295029212dc2448df0852b12246d84291a38a17c4144c56f152d09ce134854d0a8609cc74a84b70292393a139c0df04d2150c25d81491e9212ec0a482690a86153480e8029062e232413485430aa6122435a84bb029240845cb85e7054223c4041884711ae35a2118c317046109a6232800908c617c4240856301be44bc92f921d216e21d4464827305220a24134429185720acc556428981be21d492f84650012118c2f884810ac609cc2b384bf0016181c897921d216e130c2448d4f062e0a246f084db055109ce2448d8284d3122435a8d4f1be237d418b84bb172d08f646490a9214a08f429a85430aa642842308f08847b118c23288750be2002463090a0845337cc6b68dfb08c237da0a3c60f0bd21bec3ba86d5213d044618d8614812f2e045124081861a07149dc84630b16163400685f50a8101c606b811123ae4902028c611062e051a017c02f26120142017cb490de2025c730805100aa037c92f8c930a8602040388193121a3d8c70d8f3f005e3d920d5d05108c23d92040cff31cc64134017904a80e300cc06f83af00a60204090834d010a497c2a192ff0bee17cc30385f10a6a025c730805100aa4de428281ab025e005c25289f7081a01c40a48d8b13d6079c44341ab875e014c4ab8081069a324c865808b00aa01245c28251005609a441e88a9199e117c23081350daa40d43ef84770a3501c67b18e1b1eba01c479f4097823a2e840ba861880a3025c6e5805117420e7a028c0971b96398482a81ab20a62e840198ff903f2410492f92ff029217cc2fb8761227244cc08e8619013e20bc02886cb09a6073486a823d08e2149a0fcc4b10291025e04b80df1ecd025e0d5905300aa183415c8097260641040fc864f20aa12c40a48ff883f339a40fc81e70966051a0fcc0371ff106ae0d58b491b9506ee15085fb065906ae2a693b908f221d400685f5209e14bc2b18097890e40e202ac055012e258a02acec500aa380c77081bb00aa380c7628ee1029212cc0d58eda837700bc77141ab9cc2357c04b8edd2606121c76c4055812e3b7490e92ed0c9e02242a18054812f025c30b81ba812f025c7018ee3035612dc52b8ee08377025c8e28e02812f025c6af8e611d8a3b8c25d8148812f13ac0dd40559dbe1bc477182291abe4bfc08e8ba10be63a8c12880551db2189404b8a5725223b842f78edb2272134c85e81f90c3108a604484871db230bc7518229107a18fa114cc2f1d4609449818edb0ca2487476f86d508be182486d88390c4e3adc95a84c30db6153477041bb89123b720d5c1491d8901a60d5848f006e01a4359874e80d306ac8c98069006e2b341a387db009a163a034c1ab00d2109c8b181aa80d306ac01b806925820122034c22903ae032c11481bb03562e442478037253a4844148827300d2277a148c037250509ce11b81ab2326458c1c183c5172200dc03489d704e6266c38a4273806e02144ec838502aa355a034c2370356464c1e2929d006e0d040348b291646036421f81bd052a05e41e78b20837700dc1398a49037606aa139c0370452277411c8b47037a06ac24784c706f2064c1e68069010a0a44939898316de036401b8b47087e09cc14ac2c310d50a461bc81ab009a0a44870833722fa464c8b182af12a2142a148d28906f108a60d5848f006e08a2139c179079e2cf2117c42f0d1506ae11781ab019e02142bc824d243a0cea117c037035608a61a3874e835706ac41d8579045206ae29a81ab14ce1f64921422b80ba0122114c2290af620ea114c0370eca20ec11481ab045626d45678a250a0615bc562903b159108ae3258636845306ac1398a6683df07bc4a84203a54a47142f8829a831708ec51e412d8e7e409a02bc057025a0f141a380df05960b4c1489398825b062c1e2805701be04b20c5c3c500ae4b9489187d926ca05be06f8380825b39841694057878a05fc02b844d078a015c1d8916d0c2e1f4c4479029184e0e5c32f8467073600340964057810a0f14a10834702fe0c9446d805720ba05bc30b876522da00dc0c582e70cbe15fc44791c5126a3f24464854308ce080c05a8e4f185a2ab20c5c3c5064a015c0b7905d0452088c2bf854d258905be19283c500ae508497291230782) (ReplayFast.packedGroup 6 0x9cc7e08cfd1bee010c656883d115209543ef926f1fc602442c08093213102362b1854307f5011e023925f0ade09ca032cadd2515011e075866b01be2324023921d08c6119443a84bf225e42dc2f88009098612042b1808d012a01941bd809d1cde3a346a78e4f0eee4c0c15c86b703621944742409d88c6181c06f912f243a42dc335837b10ea019425f84c304de210443284ad013a4c0c6f481270d92213c80a409d8cd640340e38101056601a40888ec8812b232406f80eb008e487443a84bf0986118c2f88465001212042b1808d001617cc303912f0cd602547128f8b26063e0c2ed84b505da1d4c7c985490eea214c6018b7108620bba04ac8c901be03ac023921d10ea12fc26184630be2119400484810ac6159c005912f012a3a34256908d09b60aa47468295057608c484f40959192037c0758047243a21d425f84c308c617c423280090902158c046912f2606176c14a8095062e12b46f08efd21260b0429e8d12812b0a5435584af052d02367cb90a31d3237d41609303107a239484b40659c4a3e5c7568f8b1ede4c0c05f8f82808f03ac06f88c90a9a01940238f911f364c0c7c484b102923d3a023c0df01d61534032809d02be19442a1808d0daa14d47a580370d6e011c7b887770cf5011e2a680df00ca03ac7c6828509ae011c8e285f10072025204ec5430a9a011c032808d238a17c49e385f30c0e154c07580df013a4c0c9a8913901921cac5c988ae813b019407580df013a3d1c0fc8f80813b011c01c91c50be2027414284d7012902762a1854d008e019404691c50c0e154c29a80df050a130c04e8d7f1d523f5c7b540c98d7a3aac6298f6c811b03ac06f8f931f164c0c7c184b102923d22032c047238a17c401c854d0aa6150c29a80eb1192019414284d7011a02569cd8094813b12c413d4095a78e178c11a408d9192154c04a808d05fd0256464855301be0e7a046c8c901d614d42a185530a9a011c8e280652606181c06f808d012a032406d81f5062a305c04e890b1aca211c89340db8056314c23082a122922e6a064d303238a181c04481350192379c82f82b90f5d032625881490192400204ac45f078a0d64128853508da036c0448df9213634d483781350056194415c8315261a362c1378197032a076c41e884901c61b64020831910e60e9c9478fc30ade02b2020c041012a251a071c8a908be20e428d86270ab602b47e140db88be094436a80db03ea374482d86e719f204d431f8651035a20f442188390ee61db445488f30c42188c28d836f11724c34971858481b70c54496890b108e449c46b8d6a811b19ac29a808d1e1a42b46f8909320d20ae40158651062a1ddc0d886b707f902360468089212e41ac064c02b062a4c82046c775011a37846b48dcf00560f1a046c63f108223ac15c80250eea09b442188f30dfa17a42f6808d1dd6416425886450a41023618a86452629019606f80651e0a428c6f4909f0eea18fc15c82a71086410c47988830e4640ac1b984d5062a07a42124065856247142f98607015611b4032808d011237bc09a82b9198a41241368d8b107a07a4454906706e61b746cf894f21221604899408d88da037c05591c50c0e01941588775011a05046b3408d98761182032c2b11bd6429c78382b904da06b436a81351b1620f44218777261a08dc45488f324de146c2c281bf25c626c40f940478a9a154c2a1853501d619ac06f88c908da42dc148823308be01940648f8d1bd6429c7478f071a46365c16082b904a20c5c0d686d5026a20f46c5890d17da1dcc3b688a903b2077c0ca873b0a3615842ad88bf117202b4156836f1f7a03ec046804701b60c8407140c98192388c6a68e931c160ae423040c98292406c7a387750292289c766406584660a4406f8553216e15342a1853501d6232498182850986032411f8269011204d40f38549187e0b0c0488583072a1a6c4c883170fee04e46c4806501750b0e0a4901284d3052429a877504f63d145138eca847f037c11f8e2104f638aa11fc14901be395413d823f04d109ee3ba85830db6223446885b88193117c85b866b08da03246948d511c1e3a7463a86b11c4e3a1c31f81ad026a1b541288651107a211c3b9876d261a20dc45481950c42188c28d8561117a09ea064c45f0cd603246cb8eaf1b0a3e6c7c281350daa19440488639111a239c28d855b015a3c94157c25324c903260648df9213618e444482c08193443436a831708da20f442290db1152205431c80c91bc63bfc0d6890d129e43dc4b591f311864b8a119c54d0aa6150c07580df119208cc74a8f0d215a427c7c9817d26060a1441e909309862392119c8c901be14d42a18553052203ac14b823304624c0c7c18de11dfa0c5c68982c084633c147c58231214508ce46485350a86154c14880df0a9a0a5c048865104663e5c3a98775050a130c24c888d11a21702119c14904660ae46d8429781be389474c8e0d1a9e1dd415382b90c7e398c46088431cde23cc39183731cb10a462a6854301d60a4414ac295096212f474293031d190a5674a909f096a4c0c84942918cd6232406f8d970aa642dc2a6853501d6117c148856f015a33f414a84b502be0944838883d108a211c40a82970c4e0abc9818deb214e3c1c87b8043026a4c62157c25108be3bfc6f1909b035a1b543368836852f))))) (q (q (q (ReplayFast.packedGroup 6 0x10c06f85d305a6000c06180691e3d011e02d805d0086037c169800300ae011a02dc0210195011e034874a8043193c01c842b01be16a40219193049a14b4067800300fa0084377812b064e016c48c402180fa023402180df0ba600e421585a9232614b41a3888f238a487452b81170bee14d42a1839f0042174c2d480cf068e00e40558919152a3f241cd804706c6024416d8a4d088a0d0c3318ae6812319c4581407d811a010c06f85d3007210ac2d491930a5a033c0bf80e9111e487452b85350a860e7c0488919008e01f2048c3470043030c010904c811b00e4215864f0f9e010c06f85d30b52464c29680cf068e223c90e8a570a86387c3ce884d011a2a547e4806905e21d92046c347067e215a033c59d0b361ee404f84e712f9010e01c842b008600d4067852d00ce1bbc0fe83f3049a04ac01c8a57238a3efc2f885f70f620a941e14067808600e4215888f2502017a023c0c121ae1caa021c0392772032c023921d0086037c16681ff03f61a9c02e820102fe00e42a1856f028622b414583ab0e560534077856a808f032c121804302fe00e421580df111e4714166940b095217d494f837105fd010e01c888f14ae010c065940b04860d82021d21d0af215ec2b791c50be2150c3278a57111e037c01c842b0006032c1d8804300d21bcc9d3832d008e1f844a08282808f0cb4034874f07fe030c1f184a1136d010e0ff83608083421c2438df280433b8c0d590548007000c8e285f1243a15bc1428481004214142644021850a000c8e285f1243a15bc24080f3002209cc9e385f314ae00e444780c70e56090c6ef85e522660a22001c08d008e000c2a68b4910ea47fc6f985db09124282001c0950c2e119c004800300421e4c3c684d10d86159c38786a31175008604a861708ce00248ff869323a1001632f886d0d521a32001c003012a037c4478e61216e47fc29a808d008e232400280210082010c3098c170ef2314c4858b9d108e244c15c8d3a8087022437b813502ba204c42188c711f60ae46aa40419192037c44780951cc2000c023808d000a00848ff8535067a04d40208e751baa079c30682b91b15010629a80df08c20a845cd878721a1008610680410042387462a854909661b849818f6a808302243aa8e2b0a9212e42598f9126063e22010d0b7004237f430581eb0a9212e425980c926063aa2010c60b18a50016106845f0c2e119c00580df216e47fc29a819b000a389c7b88eaf1f3621c40f281350daa182c4078549115249bc28d85810ab6307c0568f851e4a024424882ae800b42dc2368005067a1b9c8378135195a2e7436a8613107a210c98688a911e649bc28d85850ea24b8c39e91a5116d001600280891d3a04d433e4005a16e11b400280211026210c31f40058daa083485b8e0f06260ae44b585cb0e7a1cec02a8049173a1dc43b58e0f12262104432883d115221441898c970c26078c0ee841f04fa3b5c0208005026e010c76082e105ba195418d83b31f560c7c75c4043a5ce1acc56a8d2506ad010670786130daa147428d85810ab6307c0568eff1d72010c4c240218daa117c09a90f710e204c40ad81e118ea1ac40ca863f035a20f421088a9255249bc28d858125c6307c45f8e8700820ab2001c08d013a232404a8e610c2e119c0cd80030912427a001c08d013a3a544478f0d119242b406f8f93012a47fc29a8e610c2e119c0cd863f108a1ff415c860b2606424c22d901d0122000c01b802102a2019c4c2409d812a3984046809d1a9e02ec2448e8c8177023404e80df1c4a02547308d4f111e383431f8845102a47fc29a828509ae02ec0eb815903324dc40948e628177027404688c91d32037c71280951cc2353c447863f108623cc8ff85350176393c0a480bf0b6e1c8c2f48e590e7e0dcc73140bf9c9e00dc02440bb9d3238946a78e0d0c7e210c47985351cde1de40f485e90e721cfc7318129068e00d44fe409d812a037c4478e61216e47fc29a808d013a12e425980bf26063bf40f380ba817f3e2c6f48f050c1a0ae40f3863f1b16211400287fd0042405205dd1ff0a6a3984447808d01be23249818de11f063bf480680bb0c1a00dc0808d8b000a059204ec09d011a223c0a480bf0226152205fc0bf029202548ff8535111e02340eb8ecf076218fc85f88451f9e0bf467b40bf8292023406f8f4881770a8415c82bf1f2e3ab43a98e6b1ec243448a483a10df23d4a04ec149012a185c2338e61011a23245564095911e023402380df1192025404e8e97215e3e54787853d017637cc04182a1195a211440a87fd017e497c09280f9086d02fe25c84b321424c0c84a40bb81be3e5415c80df1f2a184c74b80291e1e14f40f38cad1b1621140028133102a1ff481781b9209a02ec8509303212a12cc2a48373041902ee08184b90175027604a808d008e037c46488750a6a154c28f80ad04e62fac85b849d013a3ac46c38f9d1e4e1b541298043017e3e1c9818f2e817f04d422f80910fca367a04ec8750aa6037c29a80471192025428f8273011a02b45f5849d216e08a404e81490981027643a85530a6a011c06f88c9097212cc11e9303213a0ae424a4095811a011c06f88c91d363e6485890ab10ea1b5429a85531e2604d404a855b0a3622c4423863f11fe32b46fb835f20a1025609a845f01be3e640148251015a) (ReplayFast.packedGroup 6 0x2be402e83b1146a2c7c33b80d516360d1c94e89c915be02d406b8443161e173c2b787e1162a0c1c58440d58d660174069c00f15f1030651a80870346350a007d163232605840608b1b02be10cc00740c182c203bc0438433001e0e140348d5b0c8a068a007c16101de021c4fe83cf01be10d41c38427160601a43a7815302a2055400781a313922c6c6db8d7509fe19cc32080c1025236d2007c06901de021c322895912b6271c0ad8ae515d230dc6ba81bd118e003c41e80d501a61f7a0b0ca330c8a28d20afc0ef032619140ad80ef0326021c03483851ab5056e1ae8a32822b0454530815b0c9228b20adca5b049e4b2408a815b14c1057608a8a610af2056e3228a6282b303bc92b4115868e268452d929d149e035c91e8149013a05643eb940d0a9210642138a3f14b21bac08a880282b3296c91e8a2d0c96298a0a1c149005e01f2091c1491ced022e0408149005e024403e4081805e00840178149008f01f4023925e805f223c06f80410292000c01780812326022c169874b187a0f22045c02f27060206464800301be010408f814905a6020404e874b0e7e36da017c0df00820d1c01782d30cc900be06f80cf069a03e4002814911922eec01682590066497c5a4802f010a0464090854300e6255c2a48d410116278c14081e70a0d022e1cd8471003a022c0918e4f1caa031c7004123805225dc80f84972045020616985d31601010646480030af215d492f84130082176c04040418af215d4232800d08c617d429788c90faa1d343968413129221d492f802d01be223c00180050286010409186ad073e100c266859d0321050e7bc84871b05048e18b80ed9cf6121c6a740058286398406f861708c6119c46480050292150c0168aad068e15ec04e812305a50016464861708c6037c73080050b5215e4332400588d6050c30b8479005a05640a4846708c6150c73088c9155a002406f850b0bc215ec2b7809d05a60b3400291d302b643c49bf865b01d9056e285861708ce00243c68389118905660a48ad5041a15120a6c4871de5008601081268287052403e8617008e118a0a0c5250d760c5c1898dd2827319c4237413797a213fc4f7413187c201a2095c20708150496092802b0052383a092ce27004e3aba08fc6052731046e08c812109e211c47d8863b076e193208bc6a50d421a8c45a863c822b216443d82d4822705246d3411182c22fe427a8a04820f00dc59a4103911e00ba07dc33500d203ec0818035049a4bb46b8410381f607c403440fb80d2013429f93c101f6040c01b8e3f2746033c40b8347111e00bc8238b5682070cd460d410181de464a07dc579049a497c34b40f3969a274c27e8b5681df037c02140c58f8a248c3c0404387ca010c1a383e10e9d010e8b180431672033c1f0808500860294125837b084e0312021c0ef01e6010c6c940f3868e45ca077c0cf063903ae6b183d30e6d03a6275804680a715ec043939900a62e8416540e381c64bfc30d80df24be06dc7ab40e3805a398406f837b1692021415092ff0c36181c06f8e6124be223c29a81f5041a0ce402485430292146435b8c550056038c738846908c239d2071d14b1082219435b809f06ad036e0268338819301a403e40c7848e32b203ec00304ea00cc998803322e2031c1af86331d9a06dc04282c71e8e4c2480d8cad108623cc4228815107a22a4306802b202a01f4199854d202d031e984901b17423d1c30986331d9a3fc401988ff0e7e210c479858522e24052060c8c7108623cc97e83731fcd02fe13b80bb85962e8416840ab841a46642a4409f816602d4024409d8e222b2a04ac5151c92037c70c80332502394c15082c51c5a4c2472a8b491ca2025472186d7013a18cc700409d986a32b204ace530eea38641bb8e01195a20f4421884911e618ac1d0853d012a19142f440959c3232b442188f30056394c29e892f08c217b4727851708024cd2048c04724be000c4648465038a118c8ff82f9001a17d4246852f0a621b242ba829d0122025437a809d09f613e450c409d8c6a13fc6074095860613fc27d8bfe8123024431a84ff1821024627d84f91435011e02d83470122128c023885513dd011e27d80468123016c2a680031139023621c832c80cf39947318e6908c2386a02dc54d0006128c02d8fbf0f66139c048820309e62f2202dc00300b615340e584a301be00b410a859f1b26019c10184ff13a9019e27d84f913f1016e50681610405011e27689f0805b011c016811d24be000c01c8b490a8647142f985f700b6019c3b7842b0c6639845d08265054201cc380808d023e128c1a38091029205a471e409189f213b45ec408d811a427c83f9017211e42947c690a71e0e1b5431280371571023629a807d0292047c0468f81020e3e3a046c08d0962423477d84612121023678490a908c2428203ed01520363d1c2308ecc80cf20bc8998265023a019c03981cc80b7011c22b8047238a17dc5d08633007210ac01682650236045406090cb08e20e6c0238c8b005a045408d91c50bee099492a8b490c660824001811d24be150c033840f0be644cc06090cb08e200e40398e4108960a840eb85351742398421592c10a5a3efc3d9842d066e4c4402d821d1a4e01f41978485135501f625b84ab2021016e01b8149098a07da016c02d008f193c023805b0762)) (q (ReplayFast.packedGroup 6 0x3407b872f094a06d42cc81d5080a01343178d93037e40141f39384818706cc399870680af030c02b8a0b15ed030e06180b515ee015ca0640c395ca015c0b1876b01ce28cc0ad8b0d0f8a1bd4294871f079629d43a0818912222c5c48385a70ea2030c3be418982c606244e380e7146608ec0ad8b0d12f2053c6ef405795ee10cc02b416382c62bda0cfc5db1be1058e58e83b100af015c53a40e781ce017453a415b82c606f40c4857b02b6067a0dec5cf0379067e2bd8085033d06f60738a74833f01a46d940e795ee015e0eb8189138e01fc191848f016a015c0738b1d0f8a2bfc065868f0186003c4ae8e9b0b862c5a073c189138e0c8c2bd85cd15fe032c042815b001e354202bc48f016a01fc0c489c7161a015c20c841b084245945748b1d078a282ca0e8ae514662bfc0bc815512be003c40c881b10de209c6d190eb01cd015e586848f016a075c0c489c7064608e402b8b1d0f8a16d437a854f15d2067c4c68a32833f2c7424780b50a52109c5058ae480af2c3403f806915fe003c0c489c700ae460c519405782aa015a0c4c10115ed058e0078afe82b3017408a410b89060aaa07dc037068e01fc07d920b04ae06245a784f303ed038635b80c5806e0422060d2f1077101de1b680770c99025e15b897080ff2d5c04b8b65018201fc2d98159149205540858b7f046e05eca0691f9084e2e245a391a9105220740ce80c513ba4b5c0378acc818b042c5bf8159149205ec060807f02aa08dc04b91f917122d942d9940d084e2d1c8d48829103a01ac0ce4097970e0564524807f02162dfc5ab871d0182055411b817b099625840cf850f10422e0c48b8f29171210d4987916505ae0404094407f8182075c5b2810b16fe0564524817b0212031407089dd012e4e4c5c383cb079a2d5c59e8acd00fe1b3c5a38b2f037a13ec1da40e1818a2ddc985815914920f345ab834f159903160608b6502b229240858b7f021203144ee806b01c213ec40f818d021903160808b56818301240608b870fae2d5a060cb5700920ec45c48b65054603042d185b10b562ddc0b18b828183012406285c70181031602483b117122e0c21980c50dea2ddc016893e818b012421981d1159a1f748c08b3d07622e243a887c502162dfc0ac8a490e3a05ec59d8d77018a245c487846d117a21bc96a8b4b0a224ae46d1851316ee09dc13c84230b9e2cbc1fa927102022d84907415982b2033c4ee84fb16c9056611581591712033c4ee81d70386032c04b81090bb639320e1c57b03ae2d9414680cf0196277404b8b770afa2e1c37a88c91d390566085857b03ae033c4ee809701962d9414687cf02b22ddc5bf8b830a1e070c107942c8387092406782d903023a520acc57b0389042e9dd810b16ae1f742b783b10aea070c0ac89dc83872ddc5c48b870dea1f1411d806b0262460459e41318796070a085cb57232604c45c48049079e0f9459e8b870a52042a0e0c3cb085104c62918b56821715bc5bb410996ae04c49e14097813e02c45b240879716025a02bc0b100d60422007c00f0762003c2d18057010e07241219400818310cc060408780ae021c58885a51631021e2d885ab1615015e00792c10af202d4102800f00ba021c02b89bd001e017451585a30fc22bbc2b78579016a40ec57940c1848207244478208810f021c08080c10b622bc2060c10115f5021e2bc81010181003e007808702022bec04381010b6e29a2043c10b001e168c0e08a6924e215e404341c18216003c2db85790b4607049388afa8383021c57d410b801e29e453785b71621003e0078101038216cc5788579018302d4322834715ed003e0e085ad0b66168c00780c1261e464c09481ca818307042d98af10382168c2d985ad0182042a0e5c8c90539042e2bc89fa8183003c57889bd189215ec2b78a2b15e6042c57785030181003e58589c50166003c9388af4801f15ec0e5850315ea15e400741cb938a15ec5188b05021615bc58941c785ae0e1c14e41c1838229bc2d28a73038b23248ff829c8383168c2bc81c1068e27f20e0c57b143a269c0e08a690ade49c453881c5078a114a0e2c23b016a224c8408a750a0629b20dfc2a104b506e66c882bd0566361a0d8c6250c4e3eda0d6c12f1ae6064c98641ab919200d20d1c73f1f210246275809080a312d4028419b8a6e1182009c00d002505463db8150832f08dc1d1419584c2364a0c8c0850505059601c86ac82c305fc637415f852611220aec037061d054e019819a82a31ec41ea41398f960dd2087c5fd0811035615b8eaa81a7278c72240c18eb61a8c93680c102fe1c1418540c18f9a07b43ce40b7813e277c05b89b2812f0cac5b340878b0e15ec04380b5133228dc50e8a2504721f142108097087a28c42e18a2d019603042e84097812e0572043c0690326021c06580c101aa350c0c9899b013a01ac33b89ca8183030406987dd0d82163c8c940d580d2394a069c0870d1e030c0ad8d528183021c359868f0186354c04e8b0313fa16dc41540b5816a030406940b595f202d48c18b1e816b02d453b80cf139208e45808acf01822c6c05b8af90272263457540c196022b3c05a8a77016e2be41a3929d13922b7c11c84fb021e201444a80c1163e19dc63c40c18182460c57c40c1959e02d453b8347160202dc0658069018102d65808acf00d2) (q (ReplayFast.packedGroup 6 0x211440a8613108623cc1998e8d01c603ac2b180e481d732b442188f30c263ecc72b8c2926ce4bf2072c88f1c16038407240e38096223c7058cad107a22a401180e1108a2054309884311e60ccc74682510a7a3a3c2c891ff1d063a4422e865101c6039692f827081c7500c2b18e2f1f66189c91b8e5681c3012c2a6854302c63a3a011c14f1bca008c5d08d4c81bb13ac06ac0b90d91033e447814d1acd031e0f3853d088232b203cc60d0cfd01ce30980c68037040401b834700fe004c016827f00360fa403a401b805a00dc1a3807f009a004c13f812700e647d4067824d0f46006c1a5847f02a218c45439047027a343a00dc013005a049c9a9801b01ca1e8c0bf8037068e01fc13f8079019e2e84984888f000a411c1cd8365029603ec54340a5a652497c1694087822a05542a440818b0a1404934405f9e8a0ae46d640199fea1adc828401380260d1c02f80190aea037c06a80868033037c040805f014a00b428280130bb6178446480dd0af225243a6841308ca21d423187290e4e1cb4004800b001a17cc297829f08b2129400c40dd81be035402f8013068e021e169808681ab017c2e2408180be0202068c64517a502e6464800480bf004c0d5805f0faa0294016850500260d1c2ed85750af21d2406f888f08c621d423285f10be60024005800d19c212942238019029202be3a380f680330064007902c80bf223c464805e814b00b412680131ae1017e009803500bd021e02b8645016901de03e80370d6e17aa025c0df0095019e06a8054809730ec1af81a6806304bc05c402fa08e2a42009c11900624c24017826507d22524870841300260c443e5816e80274c24017826507d2104c06e92d7006201cc03c81190242033c02581cf002610ec284857500ed004e1328079005e0fa406e92d700e6012c0e786e52612104c4a4811d0242033c2ed87d50026057a025c26500e601e408e81210096176c105404b84ca00bc1f493090062104c20a92d7071a038a017c02f00ce464c1a38037009501d6322863680cf00dc1a380ef00972d6401b8645021100be018811d068e012c347802f01de0c042b6402f868e012c347802f00624c2408e8ff700ea04b48c98b58809700c408e804b00ce01d606f8d9280cb00d4180404b868e01fc953938a805f19ac025811d006200bc180817f010e01d2017c04b075219ac984811d068e02943e785db232e191c017866b01c20192052c11d0f4501d602592a70762012401889670cd64c2408e87a309d60a7403a4087806209941b68a5280eb2c945a68b55169e0d6c5a1404b8cd600c408e83471742364c03f8645010d00c6025888f0061012e090811904ca01e4282813f0bc2176c12e8073019e0d1c0a290cb0e661594520804b0a6642d407f404b84ba47ac17287b90cce38fc17540318bb6047412e826500e601e40828505027e046409080cf0e0211942b78ba1006211c47d8811b0c9a0eb43724031a612176c13280790a0a04fc232846704ba01cc3808031009645a420382fe8097176c282813f04ca01e412e80730e020474090811900ea178405282a1019e0d1c29a856f08ce2e842f886070bea25ec40b83d101d603f4224801d0da204bc18d804b006e198446580951b320e42025c5db023a0974132807300f20414282813f020200c405280f9009605240b480d080970974132807900e6048406780fd003a04bc2ed811d020a04642828075027e040401880a5054203e4554812501a2012c1a98863107e099c04bcf851f3212d4713404b8362025c35b908921323a6c02580248063176c05293090f4a00c40b6894a80634c2405287a5085e0ea413281190242033c1a38d21030e205c01887cf0e62223c1cd40978d6e3f0203ac6df0ad1019e8058264808b059c03a402588ba0a1a002c4f7000a3984016803501be47fc940854302a6058404b80071b060adc6e2400581be47fc0128e6108d6001400180350a8615340228f63077a0502022c035015e01140338f9a815f00d47578067857e0502022cc2d090e3de2012c0251cc211ac0028003005a00d415c860d0312195c8ff85350a9a04a49408165008a1b5403384df260a4be2033c26100aa019c057903083130ae41308e6102c3001401a814185a6003a094c487211501160b28045090e3bd2022c251195a20f422f8135185a1f7c0229034812f025c5b5405b81960502021c0071b8900f601e8be7091e2f7a01ed2bd17bd00569998014806b00d401e80430d5247fa021c035068e04a401a93cb0fb2157c81440358c2e232434780350f9e13dc0b040358d1e1a3443388bb0f9e1e6c32e8035066249c42f282250ebe139403e8a0d022100d61c3803d0252398401a403d808604a401e80c900b647fa01ec7d900861c4c03480910079058e0cd8e8c807b1b0403e401999fa0064259803c80870d1c021864f04fd010e06f804313f627b44e7865b0749056e39f84871aa903de5e5824f02b62ffc07b92c90c8a30020adc0f702b64bcc5e5415b97960d1c5008115047601ac07b814911b24a8490883c5177e2fd494d84f5243244aa07bc0f7091e2f2a07bcafd0c963002037c0f700de01b44d140f7938601ac51740e79c2a1b2412487d900ba037c5c883471c2a250c972912323821a7c0d785db0006232401685770af60b2406d846308ca21d42fa80090016) (ReplayFast.packedGroup 6 0x32a000c987169218cc984925f01d2012c000401f8206001e00380b91b91001e00380df1af1001e3358261003e174c003401f88aa05045a04007800e00b46a24007803e366c838884510821ff4475800701a2194c25e892b018a019c6e54007a0e221143fe801f1b3600ec02a80071b8e12f40624007a0e2210447588450ffa20f486d80290c2202b46e1893b000e03746e2401f803e03940168d45007200ec02a81e500a237040558dc71276164402140ab8b4612f405540398072351200fc01f01c604bc6a240e3803e00e2068d3b91b8d00e605680390aaa371c25e81428073372c33593b9111e371c3b48055097a032a00fc61104c2007c01d803904d6351441e90db1192001c0688dc481bb16442ef8dc081a3150c1cd86ed0b02034472e8dc081a312d424d40cb8a7a04d2062c1e7004e1d9a058c2d30ba603ba056c113017213ac0168210815312f404540778c3a0fb4253405d80fe13fc0654041808204540268aed0afa02c2020c04100ba2f3407f814924220c1c5e4404d80ba2f3407f814900821f640bf921117920c1c27a8825022a0f74045404197a203442be80ff009a2f5402e8bcd029204541838bc924222f4409b804100ee2e52020c0ff029201745e68115060e2f243ea86af018a02b43d3929900821edc2bc85db082e02a48e9404181fe052402e8bcd022a0c1c5e486af074a0102062c0ff029201745e68115060e143203bc0d707b2202c47e8931169901762ba8577018a01742a4819700ee063c39a80ff0292045403583f70fb248440bf8bc9172a13d407140c58aea031202ec57507ee031406e80ff00ba045411d8077031e1cd40a4809f24222e545e4806b01c71a74895880310b2048c13b83d10781037607f813724222152062caed0163192c5e940778aea03fc03b815900d608ec1d88bd5176e2f4c3e283f1026101de2b780f700ee152407f80b1172a035c5db8149018901de03b80dd17a101de35981370d6601dc1fb804d01fd01de2a480ff01622e5406b8bb700ee15e42a4814901ee03162bb811502f205540a3407797aa2edc5e9856f01ee14a403b40b1813e2f442ba80d0813f1f640bf40778aee045202cc04902aa16cc0b283c5023a052c9a68829103a46445a9857516b206840e088691581013602683b10aea15e42be887524be04540e2801b0006027c10780ec809b03141d880350aea15e405884eb009a2a9454f8aa10a9210bc96e8a9b013e19d444b81c51545013603b80d701b2086c10c80b109d615e42ba804d00d60ec40938035083210bc02c819d02ba207c0c6810d169901660aa8bd701e2016203bc0b109d615e42ba804d0762049c01a8419085e038c0aa810517ba2f0403b817b06f9038e0358147042e05ec0ae8b52816303141d8801b01c6008c04f854901622d32071c4fb026d031638680e2809b1c340718069006e00d402680c50256066c083842f0aea2d4c0789155169d00d658380350c2e098a01ac5f506221c3401a87a5045e18b49dc40cd856e03320cdc3df0425030e0d480c2832700d40e34189817226720bfc0b92381057e05c9122829f01a40a7414784760d2209dc419027504f686881ee819b182c066409b856a026a09ac611221a13648f740f181e2104208cc06907ce01a4088c57b0149042e32c813c818304ac02680b9018104162478b50816f06ac0884081816e15245b380b1020901de058811880cf156402a4001974200040bf819b0345000615d8ba10002019c7c68f911f16182c2c281351212240c4828081102a1f8c47585810b0626247c0802319823e3c3ba807717420a84085406797420004015860d00ce0a8415b8085208641240c9896880cf18345d080010576057c01588c7108623cc03981471cc24282000c2bb01123c1c7828eab00ce182c29c8901121622a442388c70002379493481890b063bea0cdc2bb0c1a057c39f9043033641120afcba12146429c4fa813503ce4c34011819302bd068e140805482ff068c7af40e184de20f486d80e10eea16bc7ea83f920250386137884111d632fc3408fca8027004c070411f8026047a02dc01300b5030e0bf80c2835b05fc3834137802604da0d5c0131419069e00981ac8323004c17141238026048a05bc013016d03ce00980f28313004c1a84091802602420c0c01317dd05be009820682db004c0c0416980261d7a037c01300dd059e009830882cb004c1164111802604420b1c0130e890586009939882bf004c30c415380260e720a8c01327b5053e0098190829b004c6b9414b80262f1a04ec013013905160bf87428283004c17a413d82fe2592097c0130de504ae00984ee8253004c4cd412780262282092c013132904860098cb4803b05fc00e411d8026274a08dc0131399046600989f28213004c4fc41058026281a080c0130a1503fe00989ee8197004c4ea40218026282200dc0cb0027004c00d8020810f021c07b40fb8cea03da054c0a901f503f65d0801b025503ee3b1809281f302e44a140eb815a0b2a072c0eb005a351c0728da9029212f42ed8dd081cb03ac6e6802d01c903be06a805681d702e46e940e59a8e12ec0a48da8811b02e4891808c81c702e4a03404781724b9200dc01b0026011a029c34700a6497a070c9d500da2b0a011c8c90046037c71140239d26012c4478e0b195a20f4454802301c2)))) (q (q (ReplayFast.packedGroup 6 0x1742ed8661070e24f43ba8021022900960a8802b01be00dc40b8059010a0a846c98013012a0e140b08121062e232c01f804f1e32009c8b584011e7a04cc6328f45004a0c6c0214065806e007a02ec05d265202e41d8808300ca0e1c015c03700550196032805d011200dc05c8013005a1984465893d0a7a0232032c05d01720ec401b858906f60e141c9801880bb15bc04480b9006e017438b87cf0f3a1d64a0c842f076200dc00d806505d603c4018807c80cb01946c9838f0115023e009808d81f600f2045c2f3060a06645d082f6811300dc2e6801d01ee04541d8854902aa0ec400d80b9006e4ca41bd88cb070a1e6400c408385f6113c1bd407d807601f203fcba1023d017600e8114800f001c02e403d800e00f203dc007065d01e6003807e80e7001c0794071800e0602037c0070ad901ae003816880cf001c4fd4061800e1d3a02fc0072335015e003810880a7001c5524051800e2f42024c00717d1011e0038a5c808b001c5f2403b800e0402019c00717e1007600e80b9002500ae4648018803b0074014c5db003f024403e401d805a232400e8e51096e01f42588e4b2606392400c8095090e350a00ec0df097a3d2c4648047003200744478ed0803b12f425d807d02fa20f400388490cd64a2c9819007020217842f184871b66322c1af81b702c2497c97f803b0c5611ec2b785790be217d41d08737021d006600c8e610026014c13080fd0376007404481a3005a232c7008809108223ac0358b491da1007601680070052014c1308019023e06cc0d480fd037600cc00f8733018600742fd808300ae013c02f86d300fa25fc03d8100803f001c0148053003239840e981bb00c200049898261023e15f4009819500fe1d3c02f82cb035a01f413b81530bb60114024801f25160a9c023401f805603847288fd1201e077c00f402980a600640dd8e6103a64cfc0d34019800e014c13085d305a6015c02f807d005a176c03380b90026223c037873f01a6068c00c8051005101be003805304c2174c169805700be01f403385db005a223c0378e451ca20a9c700406f800e014c30682610ba60b4c02b805f00fa00b41aa826d108223ac03385db00d6000c2d0406b862e1dd449585ed043d019e029826105a6174c2ed9025001e022a02fc0b90d6a004a029c0df000e014c03e80b900261ad47a780b101fa06ec08f8ea1219a015c23a80eb1e9215cc29d803c80a7037c01685db1c323d2c0298f490a8647fc054801280a7001c06f85db1e9600b470c8f3f1e9e1cfc305853700a605bc2a980fd17ce35d42be806e80a73d3c7508585237a2622028ce45097a3fd2023ce55097a409201dce2d097a3ea2018c007016d004e44780df002636d4018848900f900c676985db204600b472981e7067200c401d853d070e409a01dc01303723d34306803100763b4a018c0df1da6004c6da8ff703323d3415a860d090e1224804807d005a176c72990230136031c0f3901f204e00c40ab401397423d343068013010a0a847699309023e2d24016902720460ce4729853d03ce00ee7aa83731fd1004e7698ba11e9a06ec0db8ff72612409c096857d00e602d480f85430149001e0298007007601a406f800301aa004c023800f02e1011e01680b90372017c07a401381aa2324023888f000600ec06f8069005a02e45618013037203d442d85ff0bb635d401485a0808f1f6406a815f008e02e4028803b01be00b404c8d93089205fc35180430bb6039c0468661001e027202fc4b500bd0146045800700ce00b405c803b00d20142033c0df00ce0354003802d007602e415f800f00d6176c04b406b8076019c15f800f0172000c06a806b090e176c844406b8006232402980df005a223c85b8067057e02e46cb803b001e01ac00384b5090e41ec77890770e7e10749dc854d08f202d483a800d0bea1f4c974852e80d7014c06a802d00d618942ed8e7c80d700b435980cd00f2056c7404067808e001c029806b056e037c01680b900ce361a035c0530076003c06a88c9116602d439f9362800f4844003808f0146029c0da806b007601c4047801100161f6405c852b011a089c0a7408f8fb2023a038c7d900e2023e25280470bf901c6352927c800f00ec03880d50fb2014c047803b0a8e176c44788c9073602ac00380b50aea15e40a288b308264c1c39384651f66100c04f40ab8aee15ec8ca84651f66027a003c7392326014c035803b0eca001a04fc00b12f9001e094800680e3045c07c406b807645b4035807100062952035c02d017201ac6c9808f807645b2038c02d0172364a035c503027d014e01d851500a500ee016803a80cf34f425a8d7e8077027c01d40598c4e05da028cff71c8a12d47f7403b81be02e40288d93007648f408e403ba422019c06a80df017201446c9803b01ce1f640c4815f09d648f451e8b4f031601ac183807116a6122c4718041027623742b7805916a1019e3ec818901aa484427580b901be014401d8d9301ce2ca408d8a3901b20f644038b25103a0fbc1eb8b3107322c82028d21101aa037c01d80e70fb203e402380b907b6010c005812108ca0b342a9854d0c86178c06d88ad0349010e00480110305008603580208077014c169403988e6414200fc08f107a211442890db0ffa0b7c31c80bd0d3a155c48d4001800e007c00040298eea) (ReplayFast.packedGroup 5 0x43248006800300040038057006601b40058049001a0144007803d0b62012c00480850bb6014402b802d111e018c6a880b300a5003600680568017002c01e800f8af2019a005c00b00cd003627d8040801700240238085000200cc2d385350ea2160402b800700da1f542ba804500be0ba4029824300a213ec025816d033d00262be8066800f004c560400593820052001c3450d32217405f891a8003001c2ed8001000623243d240018002000e00291fe8003000400183e7000615f400840038002003c002800b0afe001400387cf08c6119400181c5001a00ec2f8800919d23392005c001070a123c3868575000a2334374829d000e00ec005825f0321003e3e7843500020e1c8cb8dbd003a1e741c280050026003c2bb83e70dd20cb43a38ac6801f00041c3838506e61f3c0078435232e36f400e81930026001400d8016803b007c0508070803700143e787470afe1594006401780f219145bc400f8026037c39c83eb07d2358c03481291b4a36cc6ad8db709ba35d2005c01d015d000600087cf0aee15f4002800724be44bc464800308ca071401d8571132e36f4005807709d1000600b80050002497c99482cf004a10d4034801d1f91000600b80050762008400d925f265200042a382cf0252003c01c4021810e44bc02a40178046008400b8789000a1f3c0b980092449005e3e7879d0eb20a74010813d002d00860028021031e06142bf80258e1a04e2010c021077e0dfc3e78005053a001c0118463007611942f8800900160a6c30e80030f4d008e00280a4804323248cb40058e2e173400387cf000a1e9448e85790ade00ec010825f086a0302010c013003a01ea00fc3370181005e01d80068023004c03040078172004400385cd0715001e1d8801b000e20d421a8017009a004c00f814b0045007e27c8078802f03240098072800f00443c780170762173489782ff000e02145d0814d206e46d2003c03501be007c010807909f2001a010c48900b5007e00d8023053202043228078802f046400f40118f9e17941118021002215bc006c38b08ca000c8cb8dbd001a1542008c7cf0bca089493880250042024c01383b100361f3c2f2822504420b643b58a1306d250649e4879d09ca1d5c94380310022005c0b1802308fa14cc06f849f1bb20be45ed8a27019d009e1d8801b0f9e179411282d924e21c342bc822f0f3a36f43748759004a45f417784e50aba00c401182bb02cd0096035801e804302e40e54013817200b406f802100260dea010c57b02ea05ac06f8037004202e446588c9127a14f40148660804300dc05c808e8027019401580df004a026401b801d0026)) (q (ReplayFast.packedGroup 2 0xba003c0090026001c00c4015802601ba005c003002e004c0048a868007000c004c57900fe0912001c01300f2005408e800301ae202c322800b149500160028008802f061c004401586360492007d1d3001100361478008801713fc1ec40098012123c00980790c8a2cc2004c0131649001e03a80788003) (q (ReplayFast.packedGroup 1 0x141f08010800b464c0004003891e0006000800307ce0442001c00300260fa403740038006002c0038015017600340098079000a042c05c800f0076) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32560 : (runProg 6 (evenMask 217) (s32560,get4 s32560 0) p32560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h52 h86 h88 h90 h98 h100 h102 h108 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32560 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7521 u88 88),(R u1 Z5 1)⟩,⟨Z714,(R Z4869 u102 102),Z714,Z714⟩,⟨Z1478,(R Z5800 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R Z6887 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3598,Z7780,(R Z189 u100 100)⟩,⟨Z934,(R (R Z5077 u32 32) u86 86),Z934,Z934⟩,⟨(R (R Z1815 u97 97) u100 100),Z6099,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2778,Z7008,Z2778,Z2778⟩⟩,⟨⟨Z365,Z3842,Z365,Z365⟩,⟨Z1084,(R Z5283 u102 102),Z1084,Z1084⟩,⟨(R Z2054 u48 48),Z6575,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2992,Z7150,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z539 79),(R Z4527 u32 32),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1323 90),(R Z5406 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨Z3200,Z7265,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7556 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R Z4910 u32 32),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,Z5891,Z1520,Z1520⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6909,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7821,(R u65 Z232 65)⟩,⟨Z970,(R Z5142 u32 32),Z970,Z970⟩,⟨(R (R Z1918 u97 97) u102 102),Z6170,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),(R Z7039 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z397,Z3875,Z397,Z397⟩,⟨Z1148,(R Z5314 u86 86),Z1148,Z1148⟩,⟨Z2110,Z6631,Z2110,Z2110⟩,⟨(R u63 Z3030 63),Z7181,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4742 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1341,(R Z5462 u32 32),Z1341,Z1341⟩,⟨(R Z2347 u111 111),Z6791,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3226,(R Z7308 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7666,(R u1 Z89 1)⟩,⟨(R u79 Z787 79),(R Z4944 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5995,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u36 Z2659 36) 52),Z6945,(R u52 (R u36 Z2659 36) 52),(R u52 (R u36 Z2659 36) 52)⟩⟩,⟨⟨Z275,Z3733,Z275,Z275⟩,⟨Z998,(R (R Z5197 u32 32) u86 86),Z998,Z998⟩,⟨(R Z1950 u34 34),Z6242,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2888,Z7078,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z441 65),(R Z4014 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1188,(R Z5351 u86 86),Z1188,Z1188⟩,⟨(R u108 Z2163 108),Z6716,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3094 u44 44),(R Z7204 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4776,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1392,(R Z5656 u32 32),Z1392,Z1392⟩,⟨(R Z2374 u48 48),Z6821,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3261 127),Z7393,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z7712,Z141⟩,⟨Z864,(R Z5026 u102 102),Z864,Z864⟩,⟨(R u98 Z1758 98),Z6038,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2738 113),Z6975,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1048,Z5221,Z1048,Z1048⟩,⟨(R Z2024 u111 111),(R Z6366 u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2943 113),Z7114,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4278 u86 86) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1260 u26 26),(R (R Z5384 u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2214 u44 44),Z6737,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z7232,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z683,(R Z4798 u86 86),Z683,Z683⟩,⟨(R u90 Z1431 90),(R Z5736 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6857,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3319,Z7472,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7537 u88 88),(R u65 Z19 65)⟩,⟨Z720,(R Z4875 u102 102),Z720,Z720⟩,⟨Z1490,(R Z5806 u102 102),Z1490,Z1490⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6893,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩⟩,⟨⟨(R Z193 u100 100),Z3661,Z7792,(R Z193 u100 100)⟩,⟨Z941,(R Z5082 u86 86),Z941,Z941⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6115 u88 88),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2800 u102 102),Z7014,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z374,Z3848,Z374,Z374⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨(R u112 Z2076 112),Z6593,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u90 Z3001 90),Z7156,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4590 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1328 90),(R Z5416 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2321,Z6763,Z2321,Z2321⟩,⟨Z3210,Z7271,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z7567,(R u1 Z41 1)⟩,⟨(R u79 Z747 79),Z4924,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1529,Z5958,Z1529,Z1529⟩,⟨(R u49 Z2607 49),Z6915,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,Z7832,(R u65 Z239 65)⟩,⟨(R u52 Z977 52),(R Z5147 u32 32),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1923 u97 97),Z6199,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2847 127),Z7045,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1167,(R Z5319 u86 86),Z1167,Z1167⟩,⟨Z2121,Z6651,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7187,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4752 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1366,Z5481,Z1366,Z1366⟩,⟨Z2355,(R Z6795 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z7316 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z7672,(R u1 Z101 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z4949 u86 86),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6013,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u36 Z2666 36) 52),(R Z6950 u88 88),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3741,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1017 u88 88),(R Z5202 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2001,Z6270,Z2001,Z2001⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7086 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4154 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1195,(R Z5361 u86 86),Z1195,Z1195⟩,⟨(R u98 Z2167 98),Z6722,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u108 Z3113 108),(R Z7209 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4782,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1403,(R (R Z5717 u32 32) u102 102),Z1403,Z1403⟩,⟨Z2380,Z6827,Z2380,Z2380⟩,⟨(R u63 Z3269 63),(R Z7402 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z7719,Z158⟩,⟨(R Z886 u26 26),(R Z5062 u32 32),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6066,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2745 113),Z6981,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3810,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1070 u86 86),Z5255,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2029 u111 111),(R Z6379 u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2955 113),Z7121,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4310 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1267 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2224 108),Z6742,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,Z7239,Z3175,Z3175⟩⟩,⟨⟨Z690,Z4811,Z690,Z690⟩,⟨(R u90 Z1435 90),(R Z5744 u32 32),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2511 49),Z6863,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7499 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7544 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z726 15),Z4888,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1495,(R Z5815 u102 102),Z1495,Z1495⟩,⟨(R u49 Z2548 49),Z6899,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z7802,(R u1 Z201 1)⟩,⟨Z951,(R Z5091 u32 32),Z951,Z951⟩,⟨Z1879,Z6142,Z1879,Z1879⟩,⟨(R (R Z2804 u86 86) u102 102),Z7020,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z378,Z3859,Z378,Z378⟩,⟨Z1092,Z5297,Z1092,Z1092⟩,⟨Z2095,Z6599,Z2095,Z2095⟩,⟨(R u90 Z3007 90),Z7162,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z562,(R Z4601 u102 102),Z562,Z562⟩,⟨(R u90 Z1332 90),(R Z5443 u32 32),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2330,Z6768,Z2330,Z2330⟩,⟨Z3217,Z7277,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7641,(R u65 Z64 65)⟩,⟨(R u79 Z752 79),Z4932,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1536,Z5963,Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6928,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3706,Z7851,Z261⟩,⟨Z982,(R Z5162 u102 102),Z982,Z982⟩,⟨Z1932,Z6218,Z1932,Z1932⟩,⟨Z2855,Z7051,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1176 u88 88),(R Z5325 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2134 u97 97),Z6694,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3057 127),Z7193,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z608,Z4765,Z608,Z608⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨Z2365,(R Z6800 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3249 127),Z7341,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,Z7683,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4959,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),Z6023,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2706 49),(R Z6955 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3746,Z300,Z300⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5207 u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2006,(R Z6294 u88 88),Z2006,Z2006⟩,⟨Z2912,(R Z7091 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z460,Z4202,Z460,Z460⟩,⟨(R Z1204 u32 32),(R (R Z5366 u32 32) u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6727,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u63 Z3127 63),Z7220,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4787 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1422 90),(R (R Z5722 u32 32) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u112 Z2390 112),Z6835,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3294 127),(R Z7407 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z162,Z3574,Z7732,Z162⟩,⟨(R u90 Z904 90),Z5067,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1771 36),Z6078,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2767,Z6988,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z343 79),Z3817,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1075,(R Z5261 u32 32),Z1075,Z1075⟩,⟨Z2034,(R Z6399 u88 88),Z2034,Z2034⟩,⟨Z2965,Z7137,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z505 90),(R Z4334 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1287,(R Z5395 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2271 108),Z6748,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3184,Z7244,Z3184,Z3184⟩⟩,⟨⟨Z694,(R Z4851 u32 32),Z694,Z694⟩,⟨Z1439,(R Z5751 u32 32),Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6870,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,(R Z7505 u88 88),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,(R Z7550 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z732 15),Z4901,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1500,Z5827,Z1500,Z1500⟩,⟨(R u113 Z2574 113),(R Z6903 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,Z7813,(R u65 Z221 65)⟩,⟨Z965,(R Z5118 u102 102),Z965,Z965⟩,⟨Z1894,Z6155,Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z7026,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨Z1096,Z5306,Z1096,Z1096⟩,⟨Z2105,Z6615,Z2105,Z2105⟩,⟨Z3012,(R Z7174 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z579,Z4734,Z579,Z579⟩,⟨(R u90 Z1336 90),(R Z5457 u32 32),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2342 u111 111),Z6780,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3222,Z7288,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3465,Z7659,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z760 15),(R Z4937 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u90 Z1545 90),(R Z5974 u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u52 Z2652 52),Z6935,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z268,Z3719,Z268,Z268⟩,⟨(R u52 Z986 52),Z5190,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1939,Z6227,Z1939,Z1939⟩,⟨Z2875,Z7064,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z424 1),Z3982,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1181,(R Z5345 u86 86),Z1181,Z1181⟩,⟨Z2143,Z6711,Z2143,Z2143⟩,⟨Z3071,Z7200,Z3071,Z3071⟩⟩,⟨⟨Z612,Z4771,Z612,Z612⟩,⟨Z1387,(R Z5601 u32 32),Z1387,Z1387⟩,⟨(R Z2369 u48 48),Z6812,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3254 127),Z7371,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7706,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4993 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1657 u88 88),Z6030,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z6965,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1032,Z5214,Z1032,Z1032⟩,⟨Z2013,Z6347,Z2013,Z2013⟩,⟨(R u49 Z2926 49),Z7109,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4241,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1235,(R (R Z5371 u32 32) u86 86),Z1235,Z1235⟩,⟨(R u98 Z2182 98),Z6733,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u127 Z3152 127),Z7227,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,(R Z4792 u86 86),Z676,Z676⟩,⟨Z1426,(R Z5729 u32 32),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6850,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7432,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨Z179,Z3579,Z7774,Z179⟩,⟨Z922,Z5072,Z922,Z922⟩,⟨Z1785,Z6093,Z1785,Z1785⟩,⟨Z2774,Z7002,Z2774,Z2774⟩⟩,⟨⟨Z353,Z3828,Z353,Z353⟩,⟨Z1080,(R Z5266 u32 32),Z1080,Z1080⟩,⟨(R u36 Z2042 36),Z6517,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2988 u26 26),Z7144,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4362,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1318 90),(R Z5401 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6752,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3196,Z7259,Z3196,Z3196⟩⟩,⟨⟨Z702,(R Z4856 u32 32),Z702,Z702⟩,⟨Z1454,(R Z5793 u102 102),Z1454,Z1454⟩,⟨(R u113 Z2530 113),Z6880,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7511 u88 88),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,(R Z7532 u88 88),(R u1 Z9 1)⟩,⟨Z717,(R Z4870 u102 102),Z717,Z717⟩,⟨Z1479,(R Z5801 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z6889,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3602,Z7781,(R Z190 u100 100)⟩,⟨Z935,(R (R Z5079 u86 86) u102 102),Z935,Z935⟩,⟨(R Z1817 u97 97),Z6103,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2779,Z7009,Z2779,Z2779⟩⟩,⟨⟨Z366,Z3843,Z366,Z366⟩,⟨Z1085,(R Z5284 u102 102),Z1085,Z1085⟩,⟨(R u112 Z2064 112),Z6579,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u90 Z2995 90),Z7151,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4541 u32 32),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1325 90),(R Z5409 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2300,Z6758,Z2300,Z2300⟩,⟨Z3201,Z7266,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7562 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R Z4912 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5954,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6910,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,Z7822,(R u65 Z233 65)⟩,⟨Z971,(R Z5143 u32 32),Z971,Z971⟩,⟨(R (R Z1919 u97 97) u102 102),Z6175,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),Z7041,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3876,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1151,(R Z5315 u86 86),Z1151,Z1151⟩,⟨Z2112,Z6637,Z2112,Z2112⟩,⟨(R u63 Z3035 63),Z7182,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4744,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1343,(R Z5463 u32 32),Z1343,Z1343⟩,⟨Z2348,Z6792,Z2348,Z2348⟩,⟨Z3227,(R Z7309 u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7667,(R u1 Z91 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4945 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5999,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z6946 u88 88),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨Z999,(R (R Z5199 u86 86) u102 102),Z999,Z999⟩,⟨Z1977,Z6246,Z1977,Z1977⟩,⟨Z2899,Z7081,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z446 65),Z4062,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1189,(R (R Z5352 u32 32) u86 86),Z1189,Z1189⟩,⟨(R u108 (R u98 Z2164 98) 108),(R Z6717 u88 88),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u108 Z3100 108),(R Z7206 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4777,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1393,(R Z5660 u32 32),Z1393,Z1393⟩,⟨(R u112 Z2375 112),Z6822,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7394,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3546,Z7714,Z146⟩,⟨Z876,(R Z5027 u102 102),Z876,Z876⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6043,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z6976,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z323,Z3773,Z323,Z323⟩,⟨Z1063,(R Z5236 u32 32),Z1063,Z1063⟩,⟨(R Z2025 u111 111),(R Z6370 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2946 113),Z7116,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4301 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1262 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2217 108),Z6739,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z7234,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z685,(R Z4802 u32 32),Z685,Z685⟩,⟨(R u90 Z1432 90),(R Z5737 u32 32),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6859,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3320,Z7484,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z7538 u88 88),(R u65 Z20 65)⟩,⟨Z721,Z4877,Z721,Z721⟩,⟨Z1491,(R Z5808 u102 102),Z1491,Z1491⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6894,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩⟩,⟨⟨Z194,Z3665,Z7793,Z194⟩,⟨Z948,(R Z5085 u86 86),Z948,Z948⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R Z2801 u86 86),Z7015,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z375,Z3849,Z375,Z375⟩,⟨Z1089,Z5293,Z1089,Z1089⟩,⟨(R (R Z2079 u100 100) u102 102),Z6594,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3002,Z7157,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R Z4593 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1329 90),(R Z5417 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2326,Z6764,Z2326,Z2326⟩,⟨Z3211,Z7272,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7612,(R u1 Z43 1)⟩,⟨(R u79 Z748 79),(R Z4926 u32 32),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1530,Z5959,Z1530,Z1530⟩,⟨(R u49 Z2610 49),Z6916,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z247,Z3701,Z7838,Z247⟩,⟨(R u52 Z979 52),(R Z5157 u102 102),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z1926,Z6203,Z1926,Z1926⟩,⟨(R u127 Z2849 127),Z7046,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1168,(R Z5320 u86 86),Z1168,Z1168⟩,⟨(R Z2130 u97 97),Z6659,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3050 127),(R Z7188 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4757 u32 32),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨Z2356,(R Z6797 u88 88),Z2356,Z2356⟩,⟨(R u63 Z3241 63),(R Z7318 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z7674,(R u1 Z104 1)⟩,⟨(R u79 Z792 79),(R Z4950 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6014,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z6951 u88 88),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3742,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5203 u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2002,Z6278,Z2002,Z2002⟩,⟨(R Z2909 u88 88),(R Z7087 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4189 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1198,(R Z5362 u86 86),Z1198,Z1198⟩,⟨(R u98 Z2171 98),Z6723,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u108 Z3116 108),(R Z7211 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4783,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1404,(R (R Z5718 u32 32) u102 102),Z1404,Z1404⟩,⟨Z2381,Z6828,Z2381,Z2381⟩,⟨(R u127 Z3291 127),(R Z7403 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3557,Z7722,(R u36 Z159 36)⟩,⟨Z887,(R Z5064 u102 102),Z887,Z887⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6067,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2753,Z6983,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3813,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1071 u86 86),Z5256,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2030,(R Z6386 u88 88),Z2030,Z2030⟩,⟨(R u113 Z2956 113),Z7122,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4318,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1268 90),(R Z5390 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2225 108),Z6744,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3177,Z7240,Z3177,Z3177⟩⟩,⟨⟨Z691,(R Z4827 u32 32),Z691,Z691⟩,⟨(R u90 Z1436 90),(R Z5745 u32 32),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2514 49),Z6865,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7500 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7545 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z727 15),Z4889,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1496,(R Z5816 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2550 49),Z6900,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,Z7804,(R u1 Z206 1)⟩,⟨Z960,(R Z5093 u102 102),Z960,Z960⟩,⟨Z1880,Z6143,Z1880,Z1880⟩,⟨(R (R Z2805 u86 86) u102 102),Z7021,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z379,Z3860,Z379,Z379⟩,⟨Z1093,Z5298,Z1093,Z1093⟩,⟨Z2096,Z6603,Z2096,Z2096⟩,⟨Z3008,Z7168,Z3008,Z3008⟩⟩,⟨⟨Z565,(R Z4602 u102 102),Z565,Z565⟩,⟨(R u90 Z1333 90),Z5451,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2338,Z6775,Z2338,Z2338⟩,⟨Z3218,Z7279,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3462,Z7653,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z754 79),Z4934,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u90 Z1538 90),Z5966,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2635 113),Z6930,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3708,Z262,Z262⟩,⟨(R u52 Z983 52),(R Z5163 u102 102),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1933,Z6219,Z1933,Z1933⟩,⟨Z2859,Z7052,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1177 u88 88),(R Z5326 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2135 u97 97),Z6695,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3062 127),Z7195,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4766,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1376,Z5507,Z1376,Z1376⟩,⟨Z2366,(R Z6802 u88 88),Z2366,Z2366⟩,⟨(R u127 Z3250 127),Z7349,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,Z7684,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4963,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),Z6025,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2707 49),(R Z6957 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3747,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5210,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2007,Z6314,Z2007,Z2007⟩,⟨(R u49 Z2914 49),(R Z7093 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z470,(R Z4210 u32 32),Z470,Z470⟩,⟨Z1205,(R (R Z5367 u32 32) u86 86),Z1205,Z1205⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6729,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u63 Z3128 63),Z7221,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4788 u32 32) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1423 90),(R (R Z5723 u32 32) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2399 u102 102),Z6837,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3295 127),(R Z7409 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z173,Z3575,Z7769,Z173⟩,⟨(R u90 Z905 90),Z5068,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1772 36),Z6079,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2768,Z6990,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1077,(R Z5262 u32 32),Z1077,Z1077⟩,⟨(R u36 Z2036 36),Z6414,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2966,Z7138,Z2966,Z2966⟩⟩,⟨⟨Z507,Z4342,Z507,Z507⟩,⟨(R u90 Z1315 90),(R Z5396 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2272 108),Z6749,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3188,Z7246,Z3188,Z3188⟩⟩,⟨⟨Z695,(R Z4852 u32 32),Z695,Z695⟩,⟨Z1445,(R Z5752 u32 32),Z1445,Z1445⟩,⟨(R u113 Z2526 113),Z6872,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3345,(R Z7506 u88 88),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R Z7551 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z735 15),Z4902,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1508,Z5850,Z1508,Z1508⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6905,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,Z7814,(R u65 Z225 65)⟩,⟨Z966,(R Z5127 u32 32),Z966,Z966⟩,⟨Z1896,Z6163,Z1896,Z1896⟩,⟨(R u63 Z2824 63),Z7032,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨Z1129,Z5310,Z1129,Z1129⟩,⟨Z2107,Z6622,Z2107,Z2107⟩,⟨(R u63 Z3023 63),Z7176,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z586,(R Z4735 u86 86),Z586,Z586⟩,⟨(R u90 Z1338 90),(R Z5458 u32 32),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2343 u111 111),Z6781,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3223,Z7289,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3467,Z7661,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u15 Z763 15),(R Z4939 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1550 u86 86),Z5978,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u52 (R u36 Z2653 36) 52),Z6937,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩⟩,⟨⟨Z269,Z3721,Z269,Z269⟩,⟨(R u52 Z988 52),(R Z5193 u86 86),(R u52 Z988 52),(R u52 Z988 52)⟩,⟨Z1940,Z6231,Z1940,Z1940⟩,⟨(R u52 Z2877 52),Z7067,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3986 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1183,(R Z5346 u86 86),Z1183,Z1183⟩,⟨Z2146,Z6713,Z2146,Z2146⟩,⟨(R u52 Z3073 52),Z7201,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z618,Z4772,Z618,Z618⟩,⟨Z1388,(R Z5605 u32 32),Z1388,Z1388⟩,⟨(R Z2370 u48 48),Z6814,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3256 127),Z7373,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z7708,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5003 u32 32) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6031,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z6969,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1038,Z5215,Z1038,Z1038⟩,⟨Z2015,(R Z6350 u88 88),Z2015,Z2015⟩,⟨(R u49 Z2929 49),Z7110,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4243,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1247,(R (R Z5372 u32 32) u86 86),Z1247,Z1247⟩,⟨Z2189,(R Z6734 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7229,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z677,(R Z4793 u86 86),Z677,Z677⟩,⟨Z1427,(R Z5730 u32 32),Z1427,Z1427⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6852,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u127 Z3299 127),Z7433,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z181,Z3589,Z7775,Z181⟩,⟨Z925,(R Z5073 u86 86),Z925,Z925⟩,⟨(R (R Z1812 u97 97) u100 100),Z6094,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2775,Z7003,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨Z1081,(R Z5267 u32 32),Z1081,Z1081⟩,⟨(R u36 Z2043 36),Z6531,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2989 u26 26),Z7145,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4366,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1319 90),(R Z5402 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6753,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3197,Z7261,Z3197,Z3197⟩⟩,⟨⟨Z705,(R Z4857 u32 32),Z705,Z705⟩,⟨Z1464,(R Z5795 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6883,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,(R Z7516 u88 88),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3393,(R Z7533 u88 88),(R u1 Z12 1)⟩,⟨Z718,(R Z4873 u102 102),Z718,Z718⟩,⟨Z1481,(R Z5802 u102 102),Z1481,Z1481⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6890,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3613,Z7783,(R Z191 u100 100)⟩,⟨Z936,(R Z5080 u86 86),Z936,Z936⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6106,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2781,Z7010,Z2781,Z2781⟩⟩,⟨⟨Z369,Z3845,Z369,Z369⟩,⟨Z1086,Z5287,Z1086,Z1086⟩,⟨(R u112 Z2065 112),Z6586,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,Z7152,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z544 79),(R Z4542 u32 32),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1326 90),(R Z5410 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2318,Z6760,Z2318,Z2318⟩,⟨Z3203,Z7268,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z7563 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z744 79),(R Z4921 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1526 u26 26) u32 32),Z5955,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6911,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨(R u65 Z237 65),Z3690,Z7828,(R u65 Z237 65)⟩,⟨Z973,(R Z5145 u32 32),Z973,Z973⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6178 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),Z7042,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z401,Z3878,Z401,Z401⟩,⟨Z1153,(R (R Z5316 u32 32) u86 86),Z1153,Z1153⟩,⟨Z2115,Z6639,Z2115,Z2115⟩,⟨(R u63 Z3037 63),Z7184,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4748,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1356,(R Z5474 u102 102),Z1356,Z1356⟩,⟨Z2353,(R Z6793 u88 88),Z2353,Z2353⟩,⟨Z3228,(R Z7311 u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7669,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),(R Z4946 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6003,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z6947 u88 88),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩⟩,⟨⟨(R Z294 u86 86),Z3738,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1004,(R Z5200 u86 86),Z1004,Z1004⟩,⟨Z1978,Z6250,Z1978,Z1978⟩,⟨(R Z2906 u116 116),(R Z7083 u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4126 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1192,(R Z5356 u86 86),Z1192,Z1192⟩,⟨(R u108 Z2165 108),Z6719,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),(R Z7207 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4779,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1394,(R Z5661 u32 32),Z1394,Z1394⟩,⟨(R u112 Z2377 112),Z6823,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3265 63),(R Z7399 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3547,Z7716,(R u36 Z148 36)⟩,⟨Z877,(R Z5057 u86 86),Z877,Z877⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6046 u88 88),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6978,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1064,Z5244,Z1064,Z1064⟩,⟨(R Z2027 u111 111),(R Z6374 u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2952 113),Z7119,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4302 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1264 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2219 108),Z6740,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),Z7236,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4806,Z688,Z688⟩,⟨(R u90 Z1433 90),(R Z5740 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6861,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3321,(R Z7490 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7540 u88 88),(R u65 Z21 65)⟩,⟨Z722,Z4880,Z722,Z722⟩,⟨Z1492,(R Z5810 u102 102),Z1492,Z1492⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6895,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩⟩,⟨⟨(R u1 Z195 1),Z3666,Z7797,(R u1 Z195 1)⟩,⟨Z949,(R Z5086 u86 86),Z949,Z949⟩,⟨Z1873,Z6135,Z1873,Z1873⟩,⟨(R (R Z2802 u86 86) u102 102),Z7016,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z376,Z3854,Z376,Z376⟩,⟨Z1090,Z5295,Z1090,Z1090⟩,⟨Z2083,Z6595,Z2083,Z2083⟩,⟨(R u90 Z3004 90),Z7159,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4594 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1330 90),(R Z5432 u32 32),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2328,(R Z6765 u88 88),Z2328,Z2328⟩,⟨Z3212,Z7274,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7617,(R u65 Z62 65)⟩,⟨(R u79 Z749 79),(R Z4928 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u90 Z1532 90),Z5961,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2632 113),(R Z6918 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z255,Z3703,Z7839,Z255⟩,⟨(R u52 Z980 52),(R Z5158 u102 102),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1927,Z6207,Z1927,Z1927⟩,⟨(R u127 Z2850 127),Z7047,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3882,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1171,(R Z5321 u86 86),Z1171,Z1171⟩,⟨(R Z2131 u97 97),Z6667,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3051 127),Z7190,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4759 u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1370,Z5491,Z1370,Z1370⟩,⟨Z2357,(R Z6798 u88 88),Z2357,Z2357⟩,⟨(R u63 Z3247 63),Z7332,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z113,Z3501,Z7676,Z113⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4955 u32 32),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1644,Z6015,Z1644,Z1644⟩,⟨(R u52 Z2669 52),(R Z6952 u88 88),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3743,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5205 u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2003,Z6286,Z2003,Z2003⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7088 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z455,(R Z4191 u86 86),Z455,Z455⟩,⟨Z1201,(R (R (R Z5364 u32 32) u86 86) u102 102),Z1201,Z1201⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6724,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R Z3119 u116 116),(R Z7213 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4784 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1414,(R (R Z5719 u32 32) u102 102),Z1414,Z1414⟩,⟨(R u112 Z2386 112),Z6832,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3292 127),(R Z7404 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3560,Z7728,(R u36 Z160 36)⟩,⟨(R Z888 u26 26),Z5065,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1765,Z6071,Z1765,Z1765⟩,⟨Z2761,Z6985,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z340 79),Z3814,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1072 u86 86),(R (R Z5259 u32 32) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z2031 36),(R Z6394 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4322,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1273,(R Z5391 u86 86),Z1273,Z1273⟩,⟨(R Z2241 u111 111),Z6746,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3182,Z7241,Z3182,Z3182⟩⟩,⟨⟨Z692,(R Z4838 u32 32),Z692,Z692⟩,⟨Z1437,(R Z5746 u32 32),Z1437,Z1437⟩,⟨(R u49 Z2518 49),Z6867,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7503 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7546 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z728 15),Z4891,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1497,Z5823,Z1497,Z1497⟩,⟨(R u113 Z2572 113),Z6901,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3672,Z7806,(R u1 Z207 1)⟩,⟨Z961,Z5099,Z961,Z961⟩,⟨Z1892,Z6147,Z1892,Z1892⟩,⟨Z2806,Z7023,Z2806,Z2806⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1094,Z5301,Z1094,Z1094⟩,⟨Z2102,Z6607,Z2102,Z2102⟩,⟨(R u90 Z3009 90),Z7169,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z567,(R Z4610 u102 102),Z567,Z567⟩,⟨(R u90 Z1334 90),(R (R Z5455 u32 32) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2339,Z6777,Z2339,Z2339⟩,⟨Z3219,Z7281,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,Z7656,(R u65 Z66 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4935,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u90 Z1539 90),Z5970,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2636 113),(R Z6932 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z984,Z5180,Z984,Z984⟩,⟨Z1934,Z6225,Z1934,Z1934⟩,⟨(R u52 Z2871 52),(R Z7054 u88 88),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1179 u88 88),(R (R Z5341 u32 32) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6697,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z7196,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4768 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1377,(R Z5587 u32 32),Z1377,Z1377⟩,⟨Z2367,(R Z6804 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7351,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,Z7687,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4980 u32 32),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1655,Z6026,Z1655,Z1655⟩,⟨(R u49 Z2713 49),(R Z6958 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3749,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1025,(R Z5211 u32 32),Z1025,Z1025⟩,⟨Z2009,Z6323,Z2009,Z2009⟩,⟨(R u49 Z2920 49),(R Z7094 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z472,Z4222,Z472,Z472⟩,⟨(R Z1207 u32 32),(R (R Z5368 u32 32) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u98 Z2179 98),Z6730,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u63 Z3140 63),Z7223,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R (R Z4790 u86 86) u102 102),Z669,Z669⟩,⟨(R u90 Z1424 90),(R (R Z5724 u32 32) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6838,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7410 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨Z175,Z3577,Z7770,Z175⟩,⟨(R Z913 u86 86),Z5070,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1773 36),Z6085,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2769,Z6991,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1078,(R Z5263 u32 32),Z1078,Z1078⟩,⟨(R u36 Z2037 36),Z6423,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,Z7141,Z2977,Z2977⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨(R u90 Z1316 90),(R Z5398 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6750 u88 88),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3194,Z7247,Z3194,Z3194⟩⟩,⟨⟨Z696,(R Z4853 u32 32),Z696,Z696⟩,⟨Z1447,(R Z5789 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6873,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3434,(R Z7553 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z738 15),Z4904,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1509,Z5854,Z1509,Z1509⟩,⟨(R u113 Z2576 113),Z6906,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,Z7817,(R u65 Z226 65)⟩,⟨Z967,(R (R Z5139 u32 32) u102 102),Z967,Z967⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z7033,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨Z1130,Z5311,Z1130,Z1130⟩,⟨Z2108,Z6623,Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7177,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4736,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1339 90),(R Z5459 u32 32),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2344 u111 111),Z6782,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3224,Z7292,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3488,Z7663,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u79 Z785 79),(R (R Z4941 u32 32) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1553,Z5987,Z1553,Z1553⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6942,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩⟩,⟨⟨Z270,Z3722,Z270,Z270⟩,⟨(R u52 Z989 52),(R Z5195 u86 86),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1944,Z6234,Z1944,Z1944⟩,⟨(R u52 Z2878 52),(R Z7068 u88 88),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1185,(R Z5349 u86 86),Z1185,Z1185⟩,⟨Z2155,Z6714,Z2155,Z2155⟩,⟨(R u52 Z3082 52),(R Z7202 u88 88),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4773 u32 32),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1389,(R Z5606 u32 32),Z1389,Z1389⟩,⟨(R Z2371 u48 48),Z6817,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3257 127),Z7379,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z7710,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5009 u32 32),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z6970,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3767,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1044,Z5219,Z1044,Z1044⟩,⟨Z2016,(R Z6354 u88 88),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z7111,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4254 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1248,(R (R Z5382 u86 86) u102 102),Z1248,Z1248⟩,⟨(R Z2211 u44 44),Z6735,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),Z7230,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z679,(R Z4796 u86 86),Z679,Z679⟩,⟨Z1428,(R Z5732 u32 32),Z1428,Z1428⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6854,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7442,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨Z184,Z3591,Z7776,Z184⟩,⟨Z926,(R Z5075 u86 86),Z926,Z926⟩,⟨(R (R Z1813 u97 97) u100 100),Z6095,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2776,Z7005,Z2776,Z2776⟩⟩,⟨⟨Z356,Z3831,Z356,Z356⟩,⟨Z1082,(R Z5278 u102 102),Z1082,Z1082⟩,⟨Z2046,Z6570,Z2046,Z2046⟩,⟨(R Z2990 u26 26),Z7146,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4434 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1320 90),(R Z5403 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6755,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3198,Z7263,Z3198,Z3198⟩⟩,⟨⟨Z706,(R Z4858 u32 32),Z706,Z706⟩,⟨Z1470,(R Z5796 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6884,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7518 u88 88),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z7535 u88 88),(R u1 Z18 1)⟩,⟨Z719,(R Z4874 u102 102),Z719,Z719⟩,⟨Z1482,(R Z5804 u102 102),Z1482,Z1482⟩,⟨Z2541,Z6892,Z2541,Z2541⟩⟩,⟨⟨(R Z192 u100 100),Z3620,Z7785,(R Z192 u100 100)⟩,⟨Z940,(R Z5081 u86 86),Z940,Z940⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6114 u88 88),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2790,Z7012,Z2790,Z2790⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨Z1087,Z5289,Z1087,Z1087⟩,⟨Z2066,Z6587,Z2066,Z2066⟩,⟨(R u90 Z2998 90),Z7154,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4543 u32 32),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1327 90),(R Z5415 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2319,Z6762,Z2319,Z2319⟩,⟨Z3208,Z7270,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7566 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z745 79),Z4922,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1527 90),Z5957,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6913,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨(R u65 Z238 65),Z3692,Z7829,(R u65 Z238 65)⟩,⟨(R u52 Z974 52),(R Z5146 u32 32),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6198,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2846 127),Z7044,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3879,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1154,(R (R Z5318 u86 86) u102 102),Z1154,Z1154⟩,⟨Z2116,Z6647,Z2116,Z2116⟩,⟨(R u127 Z3045 127),Z7186,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z599,Z4751,Z599,Z599⟩,⟨Z1364,(R Z5478 u102 102),Z1364,Z1364⟩,⟨Z2354,(R Z6794 u88 88),Z2354,Z2354⟩,⟨Z3229,(R Z7313 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,Z7671,(R u1 Z100 1)⟩,⟨(R u79 Z790 79),(R Z4947 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6007,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2665 52),(R Z6948 u88 88),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3739,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1010,(R Z5201 u86 86),Z1010,Z1010⟩,⟨Z1998,Z6266,Z1998,Z1998⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7084 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4130,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1194,(R Z5360 u86 86),Z1194,Z1194⟩,⟨(R u108 Z2166 108),Z6720,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3109 108),(R Z7208 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4781,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1402,(R Z5662 u32 32),Z1402,Z1402⟩,⟨(R u112 Z2378 112),Z6825,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3266 63),(R Z7400 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3550,Z7717,(R u36 Z150 36)⟩,⟨(R Z885 u26 26),Z5058,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6047 u88 88),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6980,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3794,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1065,(R Z5247 u32 32),Z1065,Z1065⟩,⟨(R Z2028 u111 111),(R Z6378 u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2953 113),Z7120,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4303 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1265 90),(R (R Z5388 u86 86) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2223 108),Z6741,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z7237,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4810,Z689,Z689⟩,⟨(R u90 Z1434 90),(R Z5741 u32 32),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2510 49),Z6862,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R Z7494 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7542 u88 88),(R u65 Z22 65)⟩,⟨Z723,Z4886,Z723,Z723⟩,⟨Z1494,(R Z5814 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6897,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,Z7799,(R u1 Z200 1)⟩,⟨Z950,(R Z5087 u86 86),Z950,Z950⟩,⟨Z1874,Z6139,Z1874,Z1874⟩,⟨(R (R Z2803 u86 86) u102 102),Z7018,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z377,Z3858,Z377,Z377⟩,⟨Z1091,Z5296,Z1091,Z1091⟩,⟨Z2084,Z6598,Z2084,Z2084⟩,⟨(R u90 Z3006 90),Z7161,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4598 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1331 90),Z5436,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2329,Z6767,Z2329,Z2329⟩,⟨Z3213,Z7276,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7621,(R u65 Z63 65)⟩,⟨(R u79 Z751 79),Z4930,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 Z1533 90),Z5962,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2633 113),Z6925,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z256,Z3704,Z7842,Z256⟩,⟨Z981,(R Z5159 u102 102),Z981,Z981⟩,⟨Z1928,Z6211,Z1928,Z1928⟩,⟨(R u127 Z2852 127),Z7049,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1174,(R Z5324 u86 86),Z1174,Z1174⟩,⟨(R Z2133 u97 97),Z6671,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3056 127),Z7191,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4761,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1371,Z5492,Z1371,Z1371⟩,⟨Z2358,(R Z6799 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7336,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,Z7677,(R u65 Z115 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4957 u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1645,Z6022,Z1645,Z1645⟩,⟨Z2700,(R Z6953 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3745,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1020 u116 116),(R Z5206 u86 86),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2004,Z6290,Z2004,Z2004⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7089 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨(R Z1203 u32 32),(R (R Z5365 u32 32) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2174 108),Z6725,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3126 63),(R Z7214 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4786 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1421 90),(R (R Z5720 u32 32) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2387 112),Z6833,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7405 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3572,Z7729,(R u36 Z161 36)⟩,⟨(R Z889 u26 26),Z5066,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1770 36),Z6075,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2762,Z6986,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z341 79),Z3816,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1074 u86 86),(R Z5260 u32 32),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2033,(R Z6398 u88 88),Z2033,Z2033⟩,⟨Z2961,Z7126,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z504 90),(R Z4326 u32 32),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1280,(R Z5394 u86 86),Z1280,Z1280⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6747,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3183,Z7242,Z3183,Z3183⟩⟩,⟨⟨Z693,(R (R Z4850 u32 32) u102 102),Z693,Z693⟩,⟨Z1438,(R Z5750 u32 32),Z1438,Z1438⟩,⟨(R u49 Z2524 49),Z6868,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z7504 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R Z7548 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4893,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1499,Z5825,Z1499,Z1499⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6902,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,Z7807,(R u1 Z213 1)⟩,⟨Z964,(R Z5116 u32 32),Z964,Z964⟩,⟨Z1893,Z6153,Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z7025,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z383,Z3863,Z383,Z383⟩,⟨Z1095,Z5304,Z1095,Z1095⟩,⟨Z2104,Z6614,Z2104,Z2104⟩,⟨(R u90 Z3010 90),Z7172,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z576,(R Z4614 u102 102),Z576,Z576⟩,⟨(R u90 Z1335 90),(R Z5456 u32 32),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2341,(R Z6779 u88 88),Z2341,Z2341⟩,⟨Z3221,Z7282,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,Z7658,(R u65 Z67 65)⟩,⟨(R u15 Z759 15),Z4936,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1542,(R Z5973 u88 88),Z1542,Z1542⟩,⟨(R Z2645 u116 116),Z6934,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R u52 Z985 52),Z5182,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z1938,Z6226,Z1938,Z1938⟩,⟨(R u52 Z2872 52),Z7056,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u1 Z421 1),Z3915,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1180 u88 88),(R (R Z5343 u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,Z6699,Z2142,Z2142⟩,⟨Z3068,Z7198,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z611 108),Z4769,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1381,(R (R Z5599 u32 32) u102 102),Z1381,Z1381⟩,⟨Z2368,(R Z6805 u88 88),Z2368,Z2368⟩,⟨(R u127 Z3253 127),Z7366,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,Z7703,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4991 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),Z6027,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z6964,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1031,(R Z5213 u102 102),Z1031,Z1031⟩,⟨Z2010,Z6327,Z2010,Z2010⟩,⟨(R u49 Z2921 49),Z7103,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4230,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1208 u32 32),(R (R Z5370 u32 32) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u98 Z2180 98),Z6731,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u127 Z3151 127),Z7225,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R Z4791 u86 86),Z671,Z671⟩,⟨Z1425,(R Z5725 u32 32),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6848,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),Z7423,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z178,Z3578,Z7772,Z178⟩,⟨Z917,Z5071,Z917,Z917⟩,⟨(R u36 Z1774 36),Z6086,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2773,Z7001,Z2773,Z2773⟩⟩,⟨⟨Z349,Z3827,Z349,Z349⟩,⟨Z1079,(R Z5265 u32 32),Z1079,Z1079⟩,⟨Z2040,Z6507,Z2040,Z2040⟩,⟨(R Z2987 u26 26),Z7143,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z517 15),Z4358,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1317 90),(R Z5400 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6751,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3195,Z7258,Z3195,Z3195⟩⟩,⟨⟨Z697,(R Z4854 u32 32),Z697,Z697⟩,⟨Z1452,(R Z5790 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6879,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7510 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3436,(R Z7555 u88 88),Z35⟩,⟨(R u15 Z741 15),(R Z4905 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1510,Z5872,Z1510,Z1510⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6908,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,Z7819,(R u65 Z227 65)⟩,⟨Z969,(R Z5141 u32 32),Z969,Z969⟩,⟨Z1911,Z6167,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7036,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z394,Z3874,Z394,Z394⟩,⟨Z1141,Z5312,Z1141,Z1141⟩,⟨Z2109,Z6627,Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z7180,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4740 u32 32),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1340 90),(R Z5461 u32 32),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2345 u111 111),Z6789,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3225,Z7296,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7665,Z88⟩,⟨(R u79 Z786 79),(R (R Z4943 u86 86) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5994,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2656 52),Z6944,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z272,Z3724,Z272,Z272⟩,⟨(R u52 Z990 52),(R Z5196 u86 86),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z1946 u34 34),(R Z6238 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2883,Z7071,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),(R Z4006 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1186,(R Z5350 u86 86),Z1186,Z1186⟩,⟨(R Z2159 u44 44),Z6715,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u52 Z3086 52),(R Z7203 u88 88),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4775 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1390,(R Z5618 u102 102),Z1390,Z1390⟩,⟨(R Z2372 u48 48),Z6820,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3259 127),Z7381,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,Z7711,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5010 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6035,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z6974,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z2019,(R Z6358 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2940 113),Z7112,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4270 u32 32) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1259 u26 26),(R (R Z5383 u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2212 u44 44),Z6736,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7231,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z682,(R Z4797 u86 86),Z682,Z682⟩,⟨Z1429,(R Z5735 u32 32),Z1429,Z1429⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6855,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3317,Z7459,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z188,Z3595,Z7778,Z188⟩,⟨Z927,(R Z5076 u86 86),Z927,Z927⟩,⟨(R (R Z1814 u97 97) u100 100),Z6098,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2777,Z7007,Z2777,Z2777⟩⟩,⟨⟨Z359,Z3832,Z359,Z359⟩,⟨Z1083,(R Z5282 u102 102),Z1083,Z1083⟩,⟨(R u36 Z2049 36),Z6571,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2991 u26 26),Z7148,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4478 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1321 90),(R Z5405 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6756,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3199,Z7264,Z3199,Z3199⟩⟩,⟨⟨Z711,(R Z4868 u102 102),Z711,Z711⟩,⟨Z1471,(R Z5799 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6886,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7520 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32560 ok32560)
