import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 9003056050843736145988) (lf 57349)) (node (lf 778267) (lf 7822284280641524072506) (lf 778267) (lf 778267)) (node (lf 44535523106831) (lf 14966784056) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117024664621465828) (lf 1098955282677465100) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83572078723204) (lf 3260753) (lf 83572078723204) (lf 83572078723204)) (node (lf 7046733833) (lf 136353267253326) (lf 7046733833) (lf 7046733833)) (node (lf 64327672045589) (lf 122609640030268) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303419347177) (lf 11006345252) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936836693155217544) (lf 3408255) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93694038668630720082395158) (lf 1044909887320743944) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 76974940848136) (lf 138003407855771) (lf 138003407855771)) (node (lf 9150697582724241866934) (lf 108863060230186) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 14966620196) (lf 516155) (lf 516155)) (node (lf 843877) (lf 990866690986704904) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 134154512400466) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 123158187999296) (lf 1826967) (lf 1826967)) (node (lf 1712209) (lf 14967079004) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 7674584206371291693076) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (node (lf 7315365931) (lf 138553498501216) (lf 7315365931) (lf 7315365931)) (node (lf 14295802005) (lf 990899676537126980) (lf 14295802005) (lf 14295802005)) (node (lf 8255332403) (lf 909817289648865316) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 136349106503696) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 122604942229516) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 7231790284410349322248) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 101167015591986) (lf 16712114409) (lf 16712114409))) (node (node (lf 101715631349897) (lf 7822284264148849655836) (lf 101715631349897) (lf 101715631349897)) (node (lf 140750441922720) (lf 936838888822538276) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852597349) (lf 9003074032256896827400) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 8560172053591711318066) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 12953329821) (lf 1736788) (lf 12953329821) (lf 12953329821)) (node (lf 131955422773392) (lf 1004411580500721714) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554573168874) (lf 129752305074196) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723147) (lf 3424615) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260750) (lf 1826879) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 1062958370959122502) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389332) (lf 8560226089090658467876) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537312403) (lf 7084369463003828371480) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 747678908379611156) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 8707601867903835865096) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 127555697705016) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 123155772080156) (lf 14698111115) (lf 14698111115)) (node (lf 1468229559387799623) (lf 1004400584578973734) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16443547845) (lf 91268860657676) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 1044936275599523896) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953375891) (lf 1004413779926663224) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 9002956945263654748180) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443187379) (lf 828737104602660872) (lf 16443187379) (lf 16443187379)) (node (lf 1117015867253227672) (lf 1099000918584492112) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549845) (lf 11140562982) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910023) (lf 8265006119719660945432) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998078634) (lf 1004417076045676564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 101164197019656) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 129755526299716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 105565330604086) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829174300683) (lf 11409285162) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 1062957271447273532) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 8560235120479169036368) (lf 155655)) (node (lf 86441664369572614215221262) (lf 1523770) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858300559) (lf 13154115652) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355549880548) (lf 8117504218126684389388) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1006739467) (lf 3277139) (lf 1006739467) (lf 1006739467)) (node (lf 3959808043) (lf 123159530176596) (lf 3959808043) (lf 3959808043)) (node (lf 14295916741) (lf 129749620351036) (lf 14295916741) (lf 14295916741)) (node (lf 9445818464107210014928) (lf 114360215797796) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570207763) (lf 6862891436130552741904) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1004384090159480844) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 7231754255613330292744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 127554758180906) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 8855419023669752184856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564859) (lf 1004403882979688484) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 7748515291257270468616) (lf 942183) (lf 942183)) (node (lf 974943) (lf 129757942218856) (lf 974943) (lf 974943)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 113262583201856) (lf 1318945) (lf 1318945)) (node (lf 62128917192721) (lf 15839256684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250155) (lf 9002749779680795328532) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946263563) (lf 3293533) (lf 1946263563) (lf 1946263563)) (node (lf 7315169293) (lf 7896161339924160348238) (lf 7315169293) (lf 7315169293)) (node (lf 134705007206549) (lf 1062957271447494724) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 1044925280483246116) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 131951059927056) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639543) (lf 1004411577950584844) (lf 8120639543) (lf 8120639543)) (node (lf 105181121531399715726983196) (lf 8707529810309797806088) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141303956185273) (lf 115460666966066) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6789122479188201341064) (lf 9298023790048298139676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 178126521409540) (lf 1004418176631062564) (lf 178126521409540) (lf 178126521409540)) (node (lf 7315693637) (lf 8559955859918876213260) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 8117504239017405317170) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 15100813465) (lf 1966192) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 990889780932476978) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 7748461254658811691028) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3178861) (lf 9731956871) (lf 9731956871)) (node (lf 1378164162030911539) (lf 630578720997998600) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 15101255893) (lf 945866978798223434) (lf 15101255893) (lf 15101255893)) (node (lf 13724936103172250566740) (lf 9002956954059747770404) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537345173) (lf 8855256894083166552088) (lf 10537345173) (lf 10537345173)) (node (lf 33539064487979) (lf 14966489108) (lf 33539064487979) (lf 33539064487979)) (node (lf 9298167940976811344028) (lf 6789149491433807593480) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298289549712696230074) (lf 13288128572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 9298086840443081441308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511622) (lf 1004411579695415334) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 7748515317645549535288) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 126456052433063) (lf 123159932829786) (lf 126456052433063) (lf 126456052433063)) (node (lf 1089988771796639890) (lf 1044940129259290680) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946281) (lf 6272640672762163413028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416491669) (lf 74773166522376) (lf 12416491669) (lf 12416491669)) (node (lf 1794139) (lf 1062964968028889170) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 114360350015526) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 1245208) (lf 5838921751) (lf 5838921751)) (node (lf 4362575931) (lf 1004423673115541524) (lf 4362575931) (lf 4362575931)) (node (lf 70925010313249) (lf 115457848393736) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 129755660517446) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 9150449851752004452406) (lf 121506840682637) (lf 121506840682637)) (node (lf 1486246157188947978) (lf 882798991828877354) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16577781959) (lf 8117369110137863028748) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 8707755023276515573828) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 8707854110164899299410) (lf 1138821)) (node (lf 1564833) (lf 136351925076026) (lf 1564833) (lf 1564833)) (node (lf 131405532717255) (lf 14966898758) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 8560280119092047478796) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3359063) (lf 5033517067) (lf 5033517067)) (node (lf 128655344124075) (lf 123159664394326) (lf 128655344124075) (lf 128655344124075)) (node (lf 134705007206611) (lf 891820484734795844) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731804368) (lf 129753378816036) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82814444134824463330082835) (lf 102264245534736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 747674510333100044) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 8117197971152999383048) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710125199416) (lf 8560090984400371990570) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 101715094462601) (lf 9298239960631389061144) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222010401) (lf 882795693293994020) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925349) (lf 7748569334452799012872) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 891810587452342322) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 4630814725) (lf 4630814725)) (node (lf 6509830173) (lf 131954281152576) (lf 6509830173) (lf 6509830173)) (node (lf 12396716473473078771728) (lf 16375513183) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194667) (lf 101165002326036) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321394720901) (lf 3440993) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 8265123247394833252438) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003847) (lf 909835982755938374) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 8117450188125295378468) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 7084252369413516525592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 1004418175020449804) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890978005) (lf 90169080578056) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 134152364916786) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 123155772080156) (lf 6107389979) (lf 6107389979)) (node (lf 125908377182341) (lf 1044940127917113380) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 738667308729532428) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 8560280139982768406578) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671490523280) (lf 117661569302606) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12470512451469814947858) (lf 1062947375842844722) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 110620845065368920025317422) (lf 7748515297854340235284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 12282388627) (lf 1004392885984198664) (lf 12282388627) (lf 12282388627)) (node (lf 15101255833) (lf 1044946171204460618) (lf 15101255833) (lf 15101255833)) (node (lf 16980549875) (lf 8707908128071660404772) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295441557) (lf 102264782405656) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550665754) (lf 1004403881905946644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 93467615510536) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 14764703804) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537050976269) (lf 9298239962830412316700) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023044231) (lf 1004418176765280294) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 7748569360841078079544) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1677795335) (lf 3162443) (lf 1677795335) (lf 1677795335)) (node (lf 3825524773) (lf 138553498501216) (lf 3825524773) (lf 3825524773)) (node (lf 51132995625029) (lf 1099000916973879352) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 8117315080136474017828) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 114908697043081) (lf 3219847) (lf 114908697043081) (lf 114908697043081)) (node (lf 101167016476820) (lf 891787499385962504) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357895706) (lf 1062970465587028060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 8560118003799113007142) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429659287) (lf 119856968712216) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 1099000914557960212) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 134149546344456) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527069) (lf 115462680232016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084564) (lf 123157516910646) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128657491869899) (lf 945849386612178986) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908841) (lf 7231952416195958210572) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 8117513256112264724548) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 8707908158857985982556) (lf 1204363)) (node (lf 1564827) (lf 9298276008120105762874) (lf 1564827) (lf 1564827)) (node (lf 8191291231262545068174) (lf 14094426194) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 90169885884436) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3539287) (lf 11476770955) (lf 11476770955)) (node (lf 4093992997) (lf 136354072559706) (lf 4093992997) (lf 4093992997)) (node (lf 14832804037) (lf 936856481008582724) (lf 14832804037) (lf 14832804037)) (node (lf 8255348851) (lf 7674674287159932289060) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 14966423564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 6051198663690790535176) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775456441) (lf 7674728333653995716650) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805780629) (lf 7822257242551085383708) (lf 10805780629) (lf 10805780629)) (node (lf 11806492703664705568800) (lf 1004411579561197604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 9002956938666584981512) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 1044932977064640562) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 6509830161) (lf 9150593972437638709312) (lf 6509830161) (lf 6509830161)) (node (lf 132505178595473) (lf 97862910705714) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104396091621) (lf 114359142055956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771571798154) (lf 3539297) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971407) (lf 105012488036360) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 1004418178912763974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 7748542328248197529636) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046451145187332) (lf 9150287705672744402968) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622839) (lf 1099000914021089292) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 7674584199774221926408) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 111063023042616) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 113260167282716) (lf 14698127515) (lf 14698127515)) (node (lf 125358554259588) (lf 1062972118612672548) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638241445) (lf 8117306059743079727116) (lf 15638241445) (lf 15638241445)) (node (lf 8658034785) (lf 909828284765143096) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 3691372583) (lf 119860995244116) (lf 3691372583) (lf 3691372583)) (node (lf 118211795902611) (lf 882806688410271800) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 12818907144) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711852185) (lf 1004418179583852624) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 8560054953404329705510) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408773) (lf 9297996766251510611992) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 1004411578487455764) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 8560054936911655288840) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 114362363281476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 123156980039726) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 126458200121478) (lf 1062940778773078054) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 115458116829196) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 8117513249515194957880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897703) (lf 117661569302606) (lf 7046897703) (lf 7046897703)) (node (lf 46734814781461) (lf 122608834625596) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132188991568) (lf 6789167521225479897124) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134152365310100) (lf 936823495659749384) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003542139083) (lf 1099008066416705644) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 138548666662936) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 765702102982148132) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 7674674271766769500168) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606910172) (lf 134154378182736) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270351) (lf 131953610063926) (lf 270351) (lf 270351)) (node (lf 1053962173398212746) (lf 1099000916034355242) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13282196226605860044900) (lf 8707691942095406694412) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 8560280149878373056580) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 9003074065242245660740) (lf 90117)) (node (lf 188431) (lf 8855301948771138011194) (lf 188431) (lf 188431)) (node (lf 43435743043599) (lf 1564732) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957033582820) (lf 7674728317161321299980) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83572548509830) (lf 3162451) (lf 83572548509830) (lf 83572548509830)) (node (lf 7046897673) (lf 138552290541646) (lf 7046897673) (lf 7046897673)) (node (lf 64327135043605) (lf 120952655151164) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 107763145932836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1062924286098661384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 6567671468958578475016) (lf 138003407790235) (lf 138003407790235)) (node (lf 2039929) (lf 111062083518506) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 1004400584444756004) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1044909887320457224) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 127558113624156) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 2483101701) (lf 2483101701)) (node (lf 1564815) (lf 131954281152576) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 15570821224) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943819) (lf 7748371182666264117268) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3178845) (lf 13624369291) (lf 13624369291)) (node (lf 7315218445) (lf 136355548954736) (lf 7315218445) (lf 7315218445)) (node (lf 16443416725) (lf 1004423676336767044) (lf 16443416725) (lf 16443416725)) (node (lf 7718199347) (lf 936838887815741476) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 138548129792016) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 882782499154460684) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 7674512142180183867400) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641238713) (lf 11945869362) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805780617) (lf 8265006121918684200988) (lf 10805780617) (lf 10805780617)) (node (lf 1153027620231119008) (lf 1004417077119418404) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 6051198665889813790732) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 8707746006181656166450) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 13221666949) (lf 13221666949)) (node (lf 15100813469) (lf 1753174) (lf 15100813469) (lf 15100813469)) (node (lf 1080987069898670224) (lf 1004413779524010034) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 138554371817700) (lf 134150351650836) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301723143) (lf 3506535) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664227982) (lf 107764958093380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 1062972120894373958) (lf 14430036119) (lf 14430036119)) (node (lf 13724936103172250681428) (lf 8117513238520078680100) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108525670547) (lf 100065759117336) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184537) (lf 1004393986301149204) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053717661) (lf 9002749773083725561864) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 129754720993336) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 136349911810076) (lf 14698373275) (lf 14698373275)) (node (lf 1468220762757849094) (lf 1004403883113906214) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443547813) (lf 6789149493632830849036) (lf 16443547813) (lf 16443547813)) (node (lf 17249050873) (lf 1062950674377441336) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 119861129461846) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092909203) (lf 936849883938816056) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 8707854076080038838292) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 3252619) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12013838485) (lf 1004403881100640264) (lf 12013838485) (lf 12013838485)) (node (lf 136353804877976) (lf 990907373118521426) (lf 136353804877976) (lf 136353804877976)) (node (lf 9298276040563618513108) (lf 107763280150566) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691192343) (lf 8855301930079440338968) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 945837291984273428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 9127297032) (lf 1843297) (lf 1843297)) (node (lf 114852675792886373586534460) (lf 134153572876356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 7600923349557583544374) (lf 121506572230797) (lf 121506572230797)) (node (lf 1486246157188972619) (lf 1004400584847409194) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15638257831) (lf 801717703512834060) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 1044956066809086012) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 8560280156475442823248) (lf 155659)) (node (lf 1319067) (lf 116560715481146) (lf 1319067) (lf 1319067)) (node (lf 131405666967751) (lf 14966882372) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 8560226075896518934540) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3293523) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 136353669906516) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416787) (lf 129749620613180) (lf 16443416787) (lf 16443416787)) (node (lf 1153054011731837160) (lf 115459727441956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570224147) (lf 85771570872336) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 860277698176778252) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 7453115184498247565320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515496) (lf 129753781469226) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 84122774184073) (lf 8855446045267516456984) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 105014366797860) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 8117450172732132589576) (lf 942187) (lf 942187)) (node (lf 909407) (lf 134155988795496) (lf 909407) (lf 909407)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 2214830105) (lf 116561118134336) (lf 2214830105) (lf 2214830105)) (node (lf 1513271053890756686) (lf 15838576735) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15772246187) (lf 91269397528596) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3318163) (lf 1946296333) (lf 1946296333)) (node (lf 7315365901) (lf 8265105228598277226574) (lf 7315365901) (lf 7315365901)) (node (lf 134704470204565) (lf 1062972120760156228) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1062939679261163556) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 136349106503696) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 909804096918732812) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861148) (lf 9002677715489687502856) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018041) (lf 120958225186866) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 1277980) (lf 1269787) (lf 1269787)) (node (lf 178127595151364) (lf 990896932388569124) (lf 178127595151364) (lf 178127595151364)) (node (lf 7315693605) (lf 6125057699778824273932) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 8560226096787239862322) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 12953329809) (lf 2031736) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 1044932977064665138) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 8117396136133673811988) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 1378164161762451474) (lf 666607518017028104) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16711868629) (lf 1004418179181199434) (lf 16711868629) (lf 16711868629)) (node (lf 139104933028083) (lf 8560280132286187012132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525703317) (lf 9150404799263056248856) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064487963) (lf 801722103908155412) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135030266232520860) (lf 747672308961034248) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 13556596796) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 8043735265026314502172) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023109831) (lf 1004413778718703654) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 97865930522636) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 8117450199120411656248) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126455515504774) (lf 136354072559706) (lf 126455515504774) (lf 126455515504774)) (node (lf 1089990970819895442) (lf 1044936275599810616) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 62129856946257) (lf 91270471270436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059469) (lf 3506553) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443187365) (lf 122604673794056) (lf 16443187365) (lf 16443187365)) (node (lf 51133398278219) (lf 1062972121699680338) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798647) (lf 127554489745446) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893331) (lf 113259898847256) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 1044916484390510612) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695248) (lf 120955406614536) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224719085) (lf 127556905664586) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572181645) (lf 1490998) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694858) (lf 1004410480452206634) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577781927) (lf 8560090967907697573900) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 8707773037675025088580) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 9003002015344788996178) (lf 1204357)) (node (lf 1826977) (lf 138550948364346) (lf 1826977) (lf 1826977)) (node (lf 113813078204559) (lf 13556768842) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960523) (lf 8707908114877520871436) (lf 7449960523) (lf 7449960523))) (node (node (lf 80396297311661228071944203) (lf 3408215) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128654538793098) (lf 136353804124246) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510330785941) (lf 1004411581708681284) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586640) (lf 134151425392676) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 1004393985764278284) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 8559919828922833928200) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554793) (lf 828755793951522858) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893321) (lf 9298275989428408090648) (lf 10268893321) (lf 10268893321)) (node (lf 11806208975238779568160) (lf 1004410480049553444) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 936846584397135922) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 9463472261) (lf 9463472261)) (node (lf 4362346521) (lf 136352327729216) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756624) (lf 16376389748) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389533805) (lf 9932603412) (lf 8389533805) (lf 8389533805))) (node (node (lf 702640716170477700) (lf 3473761) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 9150666047623862812768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672326) (lf 1004413780866187334) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315699) (lf 8560172045895129923620) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187346) (lf 85772107743256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8120639513) (lf 990868890211549196) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 6789140484234552836104) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 12348522552) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 131951865233436) (lf 10537361555) (lf 10537361555)) (node (lf 15302557893) (lf 1044925280483532836) (lf 15302557893) (lf 15302557893)) (node (lf 15906709733) (lf 7453223273088327909388) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 8707854092572713254962) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 119860592590926) (lf 1351717) (lf 1351717)) (node (lf 12470512453668838203410) (lf 1062972119552196658) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175194347) (lf 8117450179329202356244) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3375473) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 747672311309844488) (lf 16308953267) (lf 16308953267)) (node (lf 16711868569) (lf 1062960569982378058) (lf 16711868569) (lf 16711868569)) (node (lf 139104933028069) (lf 9003056033251550101540) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 102264782405656) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 882786897200971796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 6567806576947399835656) (lf 794719) (lf 794719)) (node (lf 70926889558077) (lf 15570108476) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237020685) (lf 9298275991627431346204) (lf 51129237020685) (lf 51129237020685)) (node (lf 126458200178887) (lf 990883183862710310) (lf 126458200178887) (lf 126458200178887)) (node (lf 7449927751) (lf 108861046964236) (lf 7449927751) (lf 7449927751)) (node (lf 17248952513) (lf 8117504242315940200504) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677860873) (lf 3195211) (lf 1677860873) (lf 1677860873)) (node (lf 2617548809) (lf 136355548954736) (lf 2617548809) (lf 2617548809)) (node (lf 64327672045651) (lf 107758515421244) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577312605488510992464) (lf 8560036937906308562980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817677) (lf 3375485) (lf 114909770817677) (lf 114909770817677)) (node (lf 134152768077988) (lf 1004411577682149384) (lf 134152768077988) (lf 134152768077988)) (node (lf 121510733439179) (lf 1062972122370768988) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130775) (lf 1044926379994873894) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 123155503644696) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 747687704472633380) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 801715504489578504) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445872513900345131228) (lf 120960238452816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889489084556) (lf 131953610063926) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119860593516682) (lf 1004418177033715754) (lf 119860593516682) (lf 119860593516682)) (node (lf 8121032807) (lf 7674674273965792755724) (lf 8121032807) (lf 8121032807)) (node (lf 3375377) (lf 8560235113882099269700) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 80273610948740) (lf 3440927) (lf 9003056064037875679324) (lf 80273610948740)) (node (lf 1826971) (lf 1572928) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297806) (lf 14093639762) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 738671706776043540) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 2885984269) (lf 138553095848026) (lf 2885984269) (lf 2885984269)) (node (lf 16443482325) (lf 1004417079266902084) (lf 16443482325) (lf 16443482325)) (node (lf 7852679251) (lf 8560118002699601379364) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 119856431841296) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1004400582834143244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 6272559592575707807752) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130745) (lf 8707746001783609655338) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094446217) (lf 8855274910680699322396) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624272032) (lf 909832139095752740) (lf 106115624272032) (lf 106115624272032)) (node (lf 133056612319460) (lf 8707854069482969071624) (lf 133056612319460) (lf 133056612319460)) (node (lf 2056431) (lf 1062947375842558002) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 6510092321) (lf 9298239982621621616704) (lf 6510092321) (lf 6510092321)) (node (lf 132506252353681) (lf 122607492366386) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063399416036) (lf 115458653700116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771370446980) (lf 3162467) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384938639) (lf 122605479125012) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 990900776048754758) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867123) (lf 8117477209723059650596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657363) (lf 9297861658262689251352) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297241) (lf 860277698713649172) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 7748371176069194350600) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 114361557975096) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 116558702215196) (lf 12550627475) (lf 12550627475)) (node (lf 125358554259588) (lf 1099000915631702052) (lf 125358554259588) (lf 125358554259588)) (node (lf 16443613413) (lf 8560027917512914272268) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 936849882932019256) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 6912663591) (lf 123159530176596) (lf 6912663591) (lf 6912663591)) (node (lf 133605361361107) (lf 1004410481391730744) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943823) (lf 8707800032884510294036) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322962) (lf 9127583752) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711950489) (lf 990906273606893648) (lf 16711950489) (lf 16711950489)) (node (lf 16712114389) (lf 8707628905994274553894) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822122132367603810436) (lf 105563317338136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001260109979) (lf 909808494965243924) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 8707628889501600137224) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 115461874925636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 9298276001523035996206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442438) (lf 1062972118746890278) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108203214782563847118569510) (lf 120955675049996) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3187075) (lf 9002956965054864048184) (lf 3187075) (lf 3187075)))) (node (node (node (lf 684626317392527492) (lf 3178833) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046750217) (lf 119860592590926) (lf 7046750217) (lf 7046750217)) (node (lf 64327135158293) (lf 122609103093820) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 8560054952304818077732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936828446616682632) (lf 3539325) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152767963284) (lf 945830694914506760) (lf 134152767963284) (lf 134152767963284)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 101166478721066) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 113259898847256) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 1004396186398179364) (lf 8389107741) (lf 8389107741)) (node (lf 17248821457) (lf 8560117987306438590472) (lf 17248821457) (lf 17248821457)) (node (lf 1139548161054703836) (lf 120960372670546) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778273) (lf 9150539923744552026166) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 12819251250) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 9002839847275296391180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 8707854102468317904964) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 8560226109981379395658) (lf 155653)) (node (lf 778263) (lf 9150449853951027707962) (lf 778263) (lf 778263)) (node (lf 114912858300615) (lf 1826876) (lf 114912858300615) (lf 114912858300615)) (node (lf 136355080093924) (lf 8707745985290935238668) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83572548509828) (lf 3195219) (lf 83572548509828) (lf 83572548509828)) (node (lf 1333122668064718856) (lf 117661971955796) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12544308438262509879316) (lf 122610311200828) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347153) (lf 108862657576996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 1099000913752653832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 6789032397843495747592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393833) (lf 114360618450986) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759285257) (lf 136349643374616) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 860288694903832612) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1062924286098374664) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 129757136912476) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 4630585349) (lf 4630585349)) (node (lf 1826959) (lf 136352327729216) (lf 1826959) (lf 1826959)) (node (lf 53331750412305) (lf 15570108511) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943787) (lf 8117306064141126238228) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3244381) (lf 13624500363) (lf 13624500363)) (node (lf 4093943821) (lf 138554572243056) (lf 4093943821) (lf 4093943821)) (node (lf 134705007206597) (lf 1044942872669577284) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 945846087204700196) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 113259361976336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1004410478438940684) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861204) (lf 7748299118475156291592) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114361) (lf 107764085456946) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416458905) (lf 8855301932278463594524) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 945860936114782244) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 8707755013380910923826) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 10805780625) (lf 1785946) (lf 10805780625) (lf 10805780625)) (node (lf 1080987069898670224) (lf 936846585403932722) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 138554573168868) (lf 7231952420594004721684) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301985295) (lf 3539303) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 115461539487826) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 1099000917913403462) (lf 16577650839) (lf 16577650839)) (node (lf 13724918087124272316500) (lf 8560235096289913225252) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295408787) (lf 7600878297068635340824) (lf 14295408787) (lf 14295408787)) (node (lf 1116998273120780440) (lf 12819005460) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1135030266232520916) (lf 6272640657369000624136) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 134152767569976) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 138548935098396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229558850871302) (lf 882796792805621798) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15369543845) (lf 8560036924712169029644) (lf 15369543845) (lf 15369543845)) (node (lf 17249050865) (lf 1098979471933276216) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 123159664394326) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089990970954121427) (lf 1004418177973239864) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8855513644349823500462) (lf 9003001981259928535060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728584) (lf 3375481) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443138213) (lf 74771019038728) (lf 16443138213) (lf 16443138213)) (node (lf 136354475983000) (lf 1004423677276291154) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 9150449835259330035736) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998013082) (lf 1004418175557320724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 70925010313297) (lf 107761266884616) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067245805) (lf 114362497499206) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521223348365) (lf 7822284278442500816950) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486237360290619402) (lf 1004403883382341674) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911047) (lf 7231925394598193938444) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 1062970465587003452) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1161938600137375748) (lf 3522841) (lf 9003074071839315427408) (lf 1161938600137375748)) (node (lf 1319063) (lf 138550948364346) (lf 1319063) (lf 1319063)) (node (lf 114912858267791) (lf 13289119814) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976939) (lf 8117513225325939146764) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3342675) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 138552693194836) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 129757338239036) (lf 14295916693) (lf 14295916693)) (node (lf 1085498367919587536) (lf 120957285662756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422773267) (lf 9297861653864642740240) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669479) (lf 738667311078342668) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 7674476113383164837896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515448) (lf 134151828045866) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094462613) (lf 9150593950447406153752) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564847) (lf 122606552842276) (lf 1564847) (lf 1564847)) (node (lf 1594336947366314084) (lf 8707745983091911983112) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 115457138689183988937637950) (lf 134156257230956) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 2483200005) (lf 2483200005)) (node (lf 2214830097) (lf 119859653066816) (lf 2214830097) (lf 2214830097)) (node (lf 1513262256791076880) (lf 15839518828) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9224444023324234301610) (lf 93468420816916) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351139265865924620) (lf 8855419056655101018196) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 9003002017000365523092) (lf 1098986074036666436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 7674728330355460833316) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 936825694683004940) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 6125057697579801018376) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712016057) (lf 127555295051826) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959660571) (lf 113260167282716) (lf 3959660571) (lf 3959660571)) (node (lf 1459221260487139332) (lf 990882084351082532) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7852564549) (lf 90169349013516) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 8560235103986494619698) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 15100813457) (lf 2064508) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668972429395) (lf 1044940128856637490) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7449927759) (lf 9002839851673342902292) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892722831) (lf 3260781) (lf 13892722831) (lf 13892722831)) (node (lf 1378164162030886930) (lf 1004384089891045384) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14430150809) (lf 990902975072010314) (lf 14430150809) (lf 14430150809)) (node (lf 16712114419) (lf 8707854084876131860516) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 9297978751853001097240) (lf 10268876933) (lf 10268876933)) (node (lf 32439015923739) (lf 1004400583371014164) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763703452) (lf 8560036922513145774088) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 13959299132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537319477269) (lf 8855446047466539712540) (lf 33537319477269) (lf 33537319477269)) (node (lf 118211393151111) (lf 936839988334166054) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 101164465455116) (lf 7986815079) (lf 7986815079)) (node (lf 17249018081) (lf 9002893914660080746552) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 126456052375686) (lf 131956428636256) (lf 126456052375686) (lf 126456052375686)) (node (lf 1089990970954113170) (lf 1062950674377728056) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 62129722695761) (lf 6789149506826970382372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059465) (lf 3539321) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443187349) (lf 882780300131205128) (lf 16443187349) (lf 16443187349)) (node (lf 67626206978123) (lf 1099000918718709842) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986667575) (lf 129753513033766) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893319) (lf 116558433779736) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 1062930883168428052) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 127552476479496) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224719069) (lf 129755928952906) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720662262378037388) (lf 116560447045686) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314800843) (lf 909820589593149482) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 8707664920497642422284) (lf 15503777959) (lf 15503777959)) (node (lf 3440907) (lf 8560226106682844512324) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 8707908153360427843666) (lf 1138823)) (node (lf 1269911) (lf 8855446063959214129210) (lf 1269911) (lf 1269911)) (node (lf 131405532717199) (lf 14966931530) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960491) (lf 9003056020057410568204) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 128655344099466) (lf 138552827412566) (lf 128655344099466) (lf 128655344099466)) (node (lf 117112149942421) (lf 909834883244310596) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 7674647265562168016932) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 12818939916) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 8707493781512778776584) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130805) (lf 8707691958588081111082) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416393367) (lf 9297942725255005323292) (lf 12416393367) (lf 12416393367)) (node (lf 96718788228421268288241696) (lf 891817740586237988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 8117513223126915891208) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 945853783786094642) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 6509830169) (lf 138551351017536) (lf 6509830169) (lf 6509830169)) (node (lf 132506252353743) (lf 1004403883919212594) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429788193594314408036) (lf 107762072190996) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3490145) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 9298240000213807661152) (lf 96218744414351) (lf 96218744414351)) (node (lf 12617996332616565440534) (lf 936857580520210502) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16309182643) (lf 8707745998485074772004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981044251920580612) (lf 85772107743256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 1044912086343999500) (lf 12953526455) (lf 12953526455)) (node (lf 123709890977949) (lf 738665109706276872) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 107764488110136) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 136349911810076) (lf 10537361547) (lf 10537361547)) (node (lf 14228693124) (lf 1062954526426628132) (lf 14228693124) (lf 14228693124)) (node (lf 16443580645) (lf 7674584201973245181964) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 8707908135768241799218) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 15302172804) (lf 123159127523406) (lf 15302172804) (lf 15302172804)) (node (lf 12470512453668972421138) (lf 1099000916571226162) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175194343) (lf 8560172037099036901396) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3457393) (lf 13892706439) (lf 13892706439)) (node (lf 12550824083) (lf 1004393985495842824) (lf 12550824083) (lf 12550824083)) (node (lf 16711950549) (lf 1099000918181838922) (lf 16711950549) (lf 16711950549)) (node (lf 139104933028053) (lf 9003074047650059616292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 8855274908481676066840) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124557991190806554) (lf 1004410478975811604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778331) (lf 765686707470549000) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 15838576700) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 1425454) (lf 51131384569877) (lf 51131384569877)) (node (lf 117661570228358) (lf 1004423674323501094) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449927719) (lf 111060070252556) (lf 7449927719) (lf 7449927719)) (node (lf 17248821441) (lf 8560226100085774745656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046750245) (lf 138555109113976) (lf 7046750245) (lf 7046750245)) (node (lf 51132995624981) (lf 122608700391484) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242064) (lf 8707610890496253411364) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 114909770817673) (lf 3391869) (lf 114909770817673) (lf 114909770817673)) (node (lf 134152768077972) (lf 909801897895477256) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003542139091) (lf 1099000919389798492) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130743) (lf 7748515307749944885286) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 131951596797976) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 1004393987374891044) (lf 4362575901) (lf 4362575901)) (node (lf 15101305041) (lf 7231925392399170682888) (lf 15101305041) (lf 15101305041)) (node (lf 1153060609606975724) (lf 127557308317776) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990878240020267148) (lf 136351656640566) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128656686538890) (lf 1004423674591936554) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584161893) (lf 7748461250260765179916) (lf 7584161893) (lf 7584161893)) (node (lf 3408145) (lf 8707809066472044118084) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1089541) (lf 3490079) (lf 9003074085033454960744) (lf 1089541)) (node (lf 1237135) (lf 116561118134336) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125265038) (lf 14966997074) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 7315218469) (lf 131956428636256) (lf 7315218469) (lf 7315218469)) (node (lf 14832803989) (lf 945863680263340100) (lf 14832803989) (lf 14832803989)) (node (lf 7852679219) (lf 8707691955289546227748) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 123154966773776) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1004403881369075724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 81372987424776) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 8707755008982864412714) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876937) (lf 9150422815860589019164) (lf 10268876937) (lf 10268876937)) (node (lf 140750441922744) (lf 909817291058266148) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 9003001974662858768392) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 7674728338052042227762) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 10805813401) (lf 9298276011418640646208) (lf 10805813401) (lf 10805813401)) (node (lf 131956429430990) (lf 882803389875388466) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135039063399416036) (lf 120956211920916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798148) (lf 3309923) (lf 85771571798148) (lf 85771571798148)) (node (lf 855780147877691534) (lf 105013293342740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650899) (lf 1004423676470984774) (lf 16577650899) (lf 16577650899)) (node (lf 68727597867109) (lf 7748569349845961801764) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876947) (lf 6862972505321892069400) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 738671709124853780) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 8117306057544056471560) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 115461069619256) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 117658213859356) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 12819152934) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707601870102859120652) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 945857082320977976) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 56628540137479) (lf 131955623329876) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410819158163) (lf 891813887665029176) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943791) (lf 8117513229723985657876) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 3178869) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606373) (lf 14966390792) (lf 12416606373) (lf 12416606373)) (node (lf 136354475983060) (lf 1044949469739343952) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664461525) (lf 97867675353126) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 1004413777510744084) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 9002776794681489833992) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 120959433146436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 102266795671606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 1099000915765919782) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 8707854095871248138296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 684626317392527492) (lf 3211601) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825508361) (lf 123159127523406) (lf 3825508361) (lf 3825508361)) (node (lf 64327672045637) (lf 114355585286204) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107217) (lf 97867541135396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 1004418174752014344) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 6051162634893771505672) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 11408998442) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11658900736126696767516) (lf 12819136548) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15101206689) (lf 8707691939896383438856) (lf 15101206689) (lf 15101206689)) (node (lf 1153060609204256988) (lf 127557442535506) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221207) (lf 8855446061760190873654) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 14966734898) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803301) (lf 882782497342455820) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424531) (lf 9003002007648207601732) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 8707908148962381332554) (lf 90119)) (node (lf 778255) (lf 9298023806540972556346) (lf 778255) (lf 778255)) (node (lf 131405666967755) (lf 13154902084) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355549880550) (lf 8560199054298754662412) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1138699) (lf 3227987) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 14832804051) (lf 127550328922172) (lf 14832804051) (lf 14832804051)) (node (lf 141303419314385) (lf 111061680865316) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 83572547584016) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 666609717040283660) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 630578718649188360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926621122665) (lf 120957688315946) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598996) (lf 138548666662936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581247) (lf 828752497765449764) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 1098953083654209544) (lf 876647) (lf 876647)) (node (lf 974959) (lf 134155183489116) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 138551351017536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62127843434513) (lf 15571083368) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250187) (lf 8707601874500905631764) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 7315365925) (lf 138555109113976) (lf 7315365925) (lf 7315365925)) (node (lf 121510330671253) (lf 1062957271447273535) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846332147) (lf 990882084149493796) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 891789698409218060) (lf 3825655833) (lf 3825655833)) (node (lf 12839366271999406669852) (lf 8117233999950018412552) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018089) (lf 114361155321906) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416393353) (lf 9150449837458353291292) (lf 12416393353) (lf 12416393353)) (node (lf 178127595274309) (lf 945846088077295652) (lf 178127595274309) (lf 178127595274309)) (node (lf 7852630117) (lf 8117234002149041668108) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 7748569357542543196210) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953329817) (lf 1835104) (lf 12953329817) (lf 12953329817)) (node (lf 131956429430928) (lf 1004417078058942514) (lf 131956429430928) (lf 131956429430928)) (node (lf 1957999) (lf 7674674278363839266836) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3211625) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 127556167467103) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 936859779543466058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 8707809048879858073636) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657349) (lf 7822239225953552613400) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 9932890132) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 91268592222216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 13153894460) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 7896134290838605381660) (lf 1286173) (lf 1286173)) (node (lf 1468229559387742214) (lf 1004410480183771174) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9003074085041038983332) (lf 93467883945996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050849) (lf 7674728341350577111096) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 100067236438150) (lf 131955757547606) (lf 100067236438150) (lf 100067236438150)) (node (lf 981902380739747986) (lf 1004423675531460664) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1974385) (lf 9003056024455457079316) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512712200) (lf 3424633) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16443138197) (lf 105012487749640) (lf 16443138197) (lf 16443138197)) (node (lf 136354475966616) (lf 1044950569250971730) (lf 136354475966616) (lf 136354475966616)) (node (lf 8121147479) (lf 111061815083046) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 9298023787849274884120) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 990873288258060308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 114358336749576) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105067245789) (lf 127556637229126) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682645) (lf 8855301946572114755638) (lf 121506840682645) (lf 121506840682645)) (node (lf 1486246156383641610) (lf 122606955495466) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16040911015) (lf 7305712370893166362636) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 1062977062656868412) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8560280157574954451026) (lf 1106053)) (node (lf 1319055) (lf 117660227125306) (lf 1319055) (lf 1319055)) (node (lf 131405666967695) (lf 13288333382) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 8560235083095773691916) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3490133) (lf 2885804043) (lf 2885804043)) (node (lf 102266259726474) (lf 119861129461846) (lf 102266259726474) (lf 102266259726474)) (node (lf 121510330785989) (lf 134155384815676) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011731837136) (lf 127554355527716) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570453523) (lf 100065222246416) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1004392886252634124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 7748263089678137262088) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259417144) (lf 7231925411090868355114) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893333) (lf 9150666008041444212760) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 882810541331480612) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9002893888271801679880) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 882803388063383602) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 4630683653) (lf 4630683653)) (node (lf 4362346525) (lf 123158187999296) (lf 4362346525) (lf 4362346525)) (node (lf 1513271052884099088) (lf 16376127604) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1941613) (lf 97866467393556) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3408225) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 9150566961834990714964) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1099000917779185732) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7748515306650433257508) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 6862891440528599253016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120705081) (lf 945832893937762316) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 6272631650169745866760) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812360888) (lf 129754318340146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 116558702215196) (lf 6107144219) (lf 6107144219)) (node (lf 1459221260487139332) (lf 1004423674189283364) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7852564517) (lf 6789140486433576091660) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 8707809056576439468082) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 15101075617) (lf 116562057658446) (lf 15101075617) (lf 15101075617)) (node (lf 12470404365078758055954) (lf 1062947375842582578) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7449731119) (lf 990873288056471572) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3211631) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 738665112055087112) (lf 12550856883) (lf 12550856883)) (node (lf 16711950551) (lf 1004423676739420234) (lf 16711950551) (lf 16711950551)) (node (lf 139104664576213) (lf 9003001990056021557284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 7084387477402337886232) (lf 117108257235077) (lf 117108257235077)) (node (lf 67623924949035) (lf 828743701672427540) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232471708) (lf 8707610875103090622472) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732084797) (lf 14093533244) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129505521677) (lf 9298167905236374257692) (lf 51129505521677) (lf 51129505521677)) (node (lf 127007486173319) (lf 945847187588923430) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 9395732492) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 7674755362948341383224) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1140924423) (lf 3293511) (lf 1140924423) (lf 1140924423)) (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 1062972119954849848) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 747687702123823140) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88520417976457) (lf 3187075) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443023509) (lf 1004410478170505224) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357961242) (lf 1044956066809110620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 134151559610406) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282175639) (lf 117657945423896) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 1062972117538930708) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 129751499767816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 134153975529546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117288054694580748428) (lf 117659958689846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410416439435) (lf 936842187357421610) (lf 120410416439435) (lf 120410416439435)) (node (lf 9076870068535266164902) (lf 828739301277106188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 8707800059272789360708) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 9003056058540317540434) (lf 1204359)) (node (lf 1269903) (lf 9298239979323086733370) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125297862) (lf 13959422032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255266891) (lf 9003074034455920082956) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 123159932829786) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470319253) (lf 1004413780731969604) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 828752495416639524) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 1179664) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9396019212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 9002641686692668473352) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130793) (lf 1062942977796046890) (lf 16712130793) (lf 16712130793))) (node (node (lf 88520954912905) (lf 102265050841116) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705601568) (lf 891802892548751396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 8707809033486695284744) (lf 1990887) (lf 1990887)) (node (lf 2105535) (lf 990889780730888242) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 4362346513) (lf 9150539929242110165056) (lf 4362346513) (lf 4362346513)) (node (lf 123709085573265) (lf 97860763222066) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091627) (lf 111060607123476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174300680324) (lf 3514795) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384971431) (lf 9298276037806919712880) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 945864779774967878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 9002893903664964468772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 8264843990133075312664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639129) (lf 1062926485121916940) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766869) (lf 7453223270889304653832) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 108863999754296) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 138548935098396) (lf 12550643867) (lf 12550643867)) (node (lf 15302434948) (lf 1062939679261450276) (lf 15302434948) (lf 15302434948)) (node (lf 15638241477) (lf 7748371178268217606156) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 882806686598266936) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 122607895019576) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 8707745989688981749780) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3482023) (lf 13892968591) (lf 13892968591)) (node (lf 16308986035) (lf 860280996443275272) (lf 16308986035) (lf 16308986035)) (node (lf 15101239449) (lf 945870277333106768) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 93469628776486) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474325) (lf 9150422813661565763608) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 891794096455729172) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 7231889363602151653384) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 16375513148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 116559910174766) (lf 51131384569869) (lf 51131384569869)) (node (lf 126457663250566) (lf 1044926379995160614) (lf 126457663250566) (lf 126457663250566)) (node (lf 7986798663) (lf 114358605185036) (lf 7986798663) (lf 7986798663)) (node (lf 9482761497348356702400) (lf 9002947957855609290808) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 84122371432583) (lf 3260747) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825524745) (lf 116562057658446) (lf 3825524745) (lf 3825524745)) (node (lf 64327135158341) (lf 108858027065404) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323209296) (lf 93469494558756) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 720655664502898824) (lf 3416479) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098979476094877844) (lf 1004413776705437704) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733439131) (lf 1062977062656868447) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880279) (lf 8707745999584586399782) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 136349643374616) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 860280998322323492) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 8707664918298619166728) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606975708) (lf 129756331606096) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489035404) (lf 138550679928886) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128657491845258) (lf 1062972119015325738) (lf 128657491845258) (lf 128657491845258)) (node (lf 8121098345) (lf 8560117989505461846028) (lf 8121098345) (lf 8121098345)) (node (lf 3440913) (lf 9002956971651933814852) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 872488965) (lf 3522847) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 119859653066816) (lf 1564823) (lf 1564823)) (node (lf 8781650092016033906830) (lf 14764728412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726091) (lf 7453223277486374420500) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 4093992973) (lf 136354475212896) (lf 4093992973) (lf 4093992973)) (node (lf 16443416773) (lf 1004418178778546244) (lf 16443416773) (lf 16443416773)) (node (lf 8255332435) (lf 882795691481989156) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 131951059927056) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 105012756185100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 666607515668217864) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018101) (lf 8117504234619358806058) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393365) (lf 105563585773596) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231119008) (lf 1004413778584485924) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 8117450195821876772914) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 10805813393) (lf 1687630) (lf 10805813393) (lf 10805813393)) (node (lf 123159329751184) (lf 1004410480989077554) (lf 123159329751184) (lf 123159329751184)) (node (lf 131957302051044) (lf 127553281785876) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301739535) (lf 3342691) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 122606552866852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134423) (lf 1044943972181205062) (lf 14430134423) (lf 14430134423)) (node (lf 68727597867093) (lf 8117504231320823922724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108257235091) (lf 7084333434206809341976) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711688377) (lf 1004392886789505044) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 8560027915313891016712) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315739) (lf 120958627840056) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 119857237147676) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 14966636582) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901)) (node (lf 8657969217) (lf 990893079265771576) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912193109417990) (lf 136353669906516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 133605361377491) (lf 1004411580903374904) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 8560235087493820203028) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3277173) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416606357) (lf 860285394489851912) (lf 12416606357) (lf 12416606357)) (node (lf 123159665344664) (lf 1062963868517261392) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980549861) (lf 101166210285606) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 7600923333064909127704) (lf 1677910035) (lf 1677910035)) (node (lf 855786745484361882) (lf 936830092729516052) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827031) (lf 97865662087176) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 127556503011396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 105565330604086) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 12819185706) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 9003002001051137835064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 3244369) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046897701) (lf 131955220676686) (lf 7046897701) (lf 7046897701)) (node (lf 51132995510293) (lf 115455096930364) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 101166076067876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772796967) (lf 990866691188293640) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 6124949611188743929864) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 107763548586026) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 11006631972) (lf 532543) (lf 532543)) (node (lf 9445746397716005126304) (lf 882780298319200264) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056879) (lf 129756465823826) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 105565599039546) (lf 221199) (lf 221199)) (node (lf 61028331806791) (lf 12819300408) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621465828) (lf 1062926485121630220) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490067) (lf 8707908145663846449220) (lf 3490067) (lf 3490067)))))))
set_option maxRecDepth 524288 in
private def p35267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc82644ab808612aa8cec6590d21466e08382cb21ae04da8ccc0ff232f01841355195830e464e458880991d22022160c26704da179c160519189ee089a8c7c02f0759463689e8136a31704248a1482391d2208a44bc8b7112d20e64748838a31345ec36251878cb21a2a8c2c0731ac1460e12280fea30306dc0f6517f8d8a45f61d6917b90c623828bcc107228545de12083a0a2eb091c1d05173900a23828b8c06122d209aa8b7c5eb0bc61cba1ddc5bd077545b631b86390b350aee3d582bb044d0f6e03485ed07b545ae39e873705b545a606980cf0035459e1c586f502de0c6a8b2c5530f8215ba88ece3d1ea207446ed49e193c20cb488e51638e7614ec3bb49e193c2256a89dc3750a3e44ea8b0c38d019641b28afc037225245762c78254a2b7178c863800f04d93fc623d8ff0a2b3120c23d8ff2a2af07040638226a2ab16cc302481790b2205a89dc23b2275112e0d88735089613ba8a9c2450351454639e83608ae7154c2b9514f80720ee28a6c55f0ab613728a5c5e30c09452632a86530b35239e47488e692830ccc194832f1281347e68f8d279a4e07540eb8cfa9a4f349c0e88d10a28f178c3004d1f9a3e341c0e98d80a28b17148785013905a216a7fece651ffa11e48095143805e04d489ed0f3075927a635a913c929727a44a5514196e233b423c8caea27f3d8c72184791f0144f60918468a277154c3e0856f21420e5a89cc62b0b350d8e1c48362a26f082c10a81a893d30cb419389e8a26b084c11081a892cb01141dd494b92960c8c4b25133a24608f410a81f0a2630464235512fa24a44a2896c55f0ab61382895c2db00360a2c0df8364a253017413651278aba157c23251258bd6179c3d55123847a06a2890c2ab1b59447e08c846894671cf41b149c39466270c1b58a10a1331f1484c439f8f920e7a88ec9430646256a88dc035033a020288cc31d02de05dc04051178bc20f5a88ac5e304d1444e1c38247073d0d961c48364a2230e2439e8364a21f06dc0f9510d8c56029414a42c3871a0b0a885c38704820e6a884cdc71b9e0a846ef5107857e4416330865d0b35440e48b80ab135544062d183aca1ff358406e8dcca1fb00ac87dc5a9075d218e4558862900b22ac40250f986661b1287bc1d321eb41ec84a90f390ca201e4258806a1e3011412a50ef9b2a367423b8d8aa1db16542cb8748a1d716442c98748a07f17b481f50e98b66178c85a50e7870e1f54127839ea1cb1f5412783a0a1c7032c07e50e18f920e8286fc64b0c6619d286ec7b50729436e12583a0a1b316a41d550d7905a200286ad0b50f861eaa869c24d215d434638c87290f5520b6477882c820318cc55040fb8202083c07d50cf819a03e2866d0cd0b5e16ac80150cd9d6a169c75b50cb824611b2181c3830605432601283ab00ea1fae3f5885ca18f16e412a509f86fe427a862c0250755430e183903ea18316e485fc03d04a942f604d83f2a17706e40da83f2a173157c322801b0366089a415c8ff105542de457881191ee204285ac73921671cdc2cd50b1849642be06580fe817b3a2477482731acd02e605c8011017942b604d83f487470e1c1d150ab8e7614ec3bc50a9835e13c220dc56101ae106a853c09b07ed116e39f845b0a1142962d9861f0c7d428e2a9823b213e15c4850c855116b22dc45a509f84760e6284ec03b20ba006a84dc3890e8a426632987aaa12f15741c487470f5507de065824b01ed07d60fa820b03ed42562418107026d278619389e0a127176402b83c68fd723c43f5509181e201fa847c6590d1d423639e87aaa1171f6c42d50898b1e0f5a843c75509021b1a842c0b303be0794113508390be232e47188caa1031d5c36347e58fca237c363507f8dfe05ec18d487190e223bc42d507d802a004404a80f100fa065c0c58226a0f716b40178483075d41e6340867b0f5541de23d8109026d206611882090ade206447f88aca0eb1a6c08484529007234440147138e261c743d5507382ca1b9c0c4870f20e3202c45b88eaa0df195c347506d8cb20b0a41ac38302c61ba4182870f106a23fc472506b8e761422042c0990165020e042800f010541a62ff90678e2e1c9c3d550658bc6418e185869380ca09b2346c68d0f261a4a830c62b014a0fd282fc74506c1417608a8113044d106e331841aa0b70e34160477d8ac2198c20f477b8ef61e3c3be50598d3a0b2a82bc16f066e06a282ac561083521be455886e90cf23bc43847db8fb6219a829c86910e5231e0b8822691131f9444447df8fbe231a417c7e5105d21a63ef8868a0a312841da504f8b8a0eda255c5c1095541362db83b6895712ac1dc42bd871a0af2825c4a1077120864778820a09322cc3fcc8d70ff119160ba81790035190632285910c81411e0bb8173003541160b6816b00350e861c383a0a0871cec0dc8508a0831a3c2d98690a07f01a413648f3907e23fc479439786fe0e5a81ecdc705523c2a81dcdad1d220a8c73b5039856a0a3a81bc20d042a07ca81ac1b503720fda819c20f042e07ca818c47d08e23f6a817c7970f1e06dc1b14fc19f8219b47e1502d9492291c2148916a0571e5c3ca902980c201941135027807e0eea812d025204e007c0118da2a04f409468c802919f540960108027005a33f2811c2ab0542371a810c2a1054e39da80fc23b0729) (ReplayFast.packedGroup 6 0xa4a412c293013a026407e477f85120da41568825105220ac42982b30efe0e5a304d25703b9181e303858f0c11038e908904901c5053e1ec841e827f04fc0a7801aa4e300cc05952638cc6498a937c629052949b692b81daa4d700d403e526988da12b2880c7b32201499e8b482c2a4cb115c0be526381ae0b0a930c1b703e1080e10180e4a4bf106c88691aca4ab49540c4525d837a089a92dc7d50afd4966285821720a9495e40a884491f706b439988fb03b9495640487eca133168c1d54817809a174484c4085807602123afc8170ebd46b606b91aca4a71fc443252518f3e1de2927c2432411493601f83baa43f0e2490f524b806a428c00d407ba14601ea87bd0f72355492610b80fea48f00e41da5245901221441c252438c564152920c067098617a41ec523f884203ea91ec1b90a6a07ca8e2c23b238948ee08d801aa473031c07e52378b220a4a91ac8951161076609681d8a4670e5c0ee881510a947763e391dca463098416c801aa45f1f4c86d50b98aea1de20b0c0b12171057e0b0815f059648b641787e2a41706b4905522b836606d400d52298376089a905c3732415438612590e0a44f06dc88852258f221e643bc522389ae020a910c6f70f55487e3a083630d5f1abc3d5521d8482486e3e983a0a433193c159521780be01f290ac74506c9484e39d85330ef1484629087b30ae1483e3e49174a41b06b4905c73306a548263e8857ea40f188414848c78abe231a3dac7b5072e1d84461884ea40b051c09d801aa32715cc8c98188a40700fc1da51ed8f7e47b2900c2bd0586197414a51ff843a06a28fec395101606228fdd047063947e63a3850ca3ef1bb40b484b8a3eb091407b51f382de0c6a8f8c03b016947be06480fea3db474446d867491f71d8440bc81711f547ae0b7831ca3d3017413551e7853a3b5a880d1010ae147962f1826aa3c716f41d951e1834e020a8efc1650311477612185410afd476e0dc850aa3b317b41ec51b7842e03e2278c1af0a361cc427851b5847a052c0f748f5a36e19d2469c73311ea192c14488d3105620fc8da82b2a3af070c3a3850a901b04b40ed4679901a2282339c6790efe19ca8e8c22f23a147568e591d390aa22d42b951d18f7e0e5a8e7c7fb10a94736065905aa3971f041cb51c983a638fa8e3c0cb235d47163e08397214215c28e1c5b50c0947060d681dca37f00cc8dec09b017546ee39d850aa3730e5c46dc85711b546de8d885729017202c42a51b583fe0d4a8d9d0a300fd46c645a88d8a35f196482d51ad8cc6416a8abc5e10c0944862db83b2a23322244305107a35644063b090f7918622ba86fc27b1d1d437642a88b522c91ffe43187fea15309041d150a380b2016c11350998fce1ffa300c5b30c01425610488bea123195c20e5087802a01ea842c5ad22fd41f632b8688a03f14848d5494b88ee38d24a0cd1908f6350a482c8471171240e6b785a91ac90aee1c682ba920300ec84248198aa6206247fc38b223123f61c6910691ef025c83e456f8f7215ba47ac7b121bd23c62d3908691df0dfc8514835865620d2474c55d22ad112e2aa844a91c7009488048df8e72426246bc2a7224123564a0894a91a30dfc86e48cf805e43da45bc7d30d1d22ae2aa90a8913f00bc84a4399806642421c2c37f07310ace1c282b28ae3154c2b8430587060c12180c383060121661bf901e872b0dfc1ca439386fe0e4a278c55509e11ff642c87fc90af216442b484790b2211a41ec8591079203642c880c841322dc1044111916e0442447c8b7111d205645b8814909722dc44f47fb916e1fea405c8b710150036425800c9093212c42447f190961fc2419c84b10651f9e45587e6915322ac454488b9156222a462c8d711a920a646b8828903f23a440f47e991d21fa244ac8e91129230e47b88f4908323dc420482791ee209a45dc8ff1175226e47f889a912323fc448483f91fe20fa460c8d111bd229e46888a6914b238c452487f91c621fa43ac8e310e91fbe47187ee8ca323c4328487d91e221f22c6c8ef0b191f6647787d8910723bc441478d92021e3245fc9050f1922f6481878c917723f43c64651919e19422edc8c50bb5207e46085da903b230c2ed458d9176163240dc8bf0b191ffe45e858c8413207410447fd903e08223f6c81b041104463ff81108fd31ff408840938fda024a006c7e900191f9e3f3800c8fc71f8c00647e18fc200323eec7dd00191f663ec800c86ab0e041aa435187020d421a9c38106a513be2aa84ee8967155c25944b78aae12da25ac557096912e62ab84b8a357154c2b7456b8aa615aa2b6c5530ad9459611d9164a2a30e248a8506b8aba41aa1cfc387073d28ce1c48a32a18717b4861509f8f82427a8d4c24b21c5432e35a90caa34f017c844445b8aba116a836c38d20d9469601f83b6a09716dc825505f8712417a821c53b208541460219050857f0e3415f42c5871a0b1220fc561083d14162ae85048833158420c44178ac2105a20ec56108390c661c58318863b0e2c18e431f87160c7a1b3c38906cd0d861c4836086bf0e241af5039813a40e2263c55f098d0c5e1c5831686370e2c18d439d870e0e721cdc387073514362ae850c8a13157428445078aba141a285c55d0a1515fe2ad857ea2cf0cec8b351a38b7e42fa8d0c24121c141fe1c5907ea33f)) (q (ReplayFast.packedGroup 6 0x1dc437152db8d3a230436252d98b2a190a96bc48322f14b5604c8296a5a7003c05b52d18c56029414b52cf8c320f9a966c01307714b2e2ca83f4a59321a43ee52c78f3e086424484990a114b161c5838d258717b4034826ea583165400a826ea57f187c85352bd80fa4aee00a80b4a573101483043c18b9e0f0295bc4f3214d4ad625d92b380be0f62958c5c107654abe2ba84dea553170495452ad89320eea955c6a90dc54aa62529026a54f1ebc41a52a587120e2c951c1230d6a0b6a950c61f0c754a7e2db8fe4a53b15d4273504b8086412a49fc389071a0e1c4a78289127d4a6e1c4838d25214a6602285c507714a5e1c4838d240d4a5634e8107252a0b2c418882d100a237487cd0f902694a561938329252704d48b986c4a5230264147528f8b9e4a3602783c6a50f17048a752818976447a932c4bb24b717841ec523b8d46043c22851cf8b82127c8a74fe580720eda559c69d0d892a7e2db914e942b1aa489849fd87160e344fbc05d04cd273621c909088c7118c26346af8d661aba3b0c7330ec1264e2ba843e932317048d2498b8c4218ea4c4c7910f421a2a4c1c1c30e8e14224abc0c70192006a4aac1b5036624d603c8077003520de8e78384904f06b439983508e23093c92d415d8496032c0ae9280855b14840ee428b82ca1b9c25b415d82ba1c4491790e121ca04020aec24b12aa4394870815d049627e49178711126a032c04c926504ae0a1c053838715662ad44c590b1066a27f454e8837104e255c1d082ad06f60a2c4e64957850e029c50a83710559255619e839a926b4394388824b13f22a7c0ae824b13f202640659265245e42c419a83a10f2a17dc4aa8295126a43843208992926b032c125906524f6255a145c0b1036e0a2a388c24b21620cf44fc871121c224d44c18633130d260e858833d049627e4917871121c2260c4c84935926a071c4fb49578bc648ea49ad0b1066a0cf412589f90e2248bc065815d24ca438449a83a092ab164431091471f1124d64c3824b070e24d404c80cb0162190414581b9036e078c14a89570b22451c4c18f890bee25544c483710a263f92941c27d1d1d42c6125839a954716c41d649f9867e1f3c1d14609835a0dcc30448fb86e623ea388c71113f227de917824b0196057493290e107360cd404c80bb0c82003c019803d1d2209b46b782810bc63e22388d22f0e2227dc0bf824b0196057404c926521c20e1c058910b07420cd43c7879505164a1c0dc81b7216210849468513153127e6917871113ee18cc55146098c1248324a6ce9104fe3e22388c24b0e220e6a3c3cd611e820a0473f466f916222cc47388c50cde1c3a388c24b2436032c0ae9265066a0c844fb87b3046a095c3888033216210842b988b110722a744fc82350f6615cc45988c51162239c2fb870f0f0e19da388c15d01321c4405d466f8f0e19ba388c9f70f6608d412580cb02ba02649328257070e02c488583a124360c8419a878f0f2a4a1c85884210ae622c441c88e7153a27e414581b3036e077c14a85910b3242fc16d82f90d7217dc388428b8f2a1e3c815822704da0a2c4a649f7a50627da944c83d11714a1e02e9129003616540d982950516089a941d0e104961eb43de87b907460cfc9178ab693ef092c065926504ae27dc19a839aa4ff411c00d82d10635499693f82c293ef057404c80cb04960e843c78793058627dc858803300ba44a400d8595052a06ec16a836293ef092c1d087cf21c210844fb523b84da003c05d49f794ea08d42b988b110722a744fb509d8132427286dc09901752a7619581630dd20c120aed0e121b61f3c3e987d502ba2a728d4cddd05523a3a895cdcd055239fa54eca9f0c82181c080899314d904060808a9c85170a2c91d83629cc717dc41a4da782f6131a4c7c6e70e1925362ca8294925b06cc0f6457182420474113430188ae13920aed28703ee032c86d8793058601743ea87d30f2a1e3c3d6824b250601b48d4842121c20e1c1cd8321067a0cd48948595060208d44c78571116220240ae894d251e24b4944494d8a9625320aecda70386089c0ae81889b4f443414a8019014223a4932850c929b032c16191290b2e165481f805d1299263e06582c32252165c2ca903f00ba143c4a6c94d1cc50c0606582c322521654180850f2516261c2908934929b032c145894d044e0d8c08d82df05c244ac0be8039131d0c0606582c32252165c2ca903f0c82017412b84211cc60a2c496894d044e0d8c08d82e1225605f401c8da702ba0c026d3cda7024e263e25f84ac929b070c1fb8e4e925b06dc9474301864219042a581c306c60b1c2b588b110720c04496894d06f6263a6d3c081006a369a731d10d1c9f107c21e4da79c9e369c1558e62a51f055c0f649938bee3e224c7cf55130e260e319898292af263c4c989570c660dc47aa528d954628444c28aa70c661ccc1b8823522014a2e0f9910f251306d414a5287a1b61f3c3ea824b07360cf427352858022005404051938f7208d48c95283a0b60af43c9866107460cd48945281a0b649fe3c983a0a4fb003c00a80baa4f70e240db8226a4f314d42bf5277836e0d9293ac78f0e821d14820859aa4870a4c32d9242a4e7198c06b841ca4af0a6c5be51cb9d02373c14d8efc83630a241b487350362472c1a98841109d214e04c88298c42) (ReplayFast.packedGroup 6 0x147c0f989bea763156c2af819d09bd333e8d88674992f4d740538ccb199e325c238855b0426086c2ae8a87151214540f989ba93974d740538213043615745b48b5d03de2d9427593b1139611c45aa938da50e4e3490653b196ba2da49ae8b6509d61e749a4855b0aba147c54b53af89462d225dac4eb17694eb62ae856121794eae2ad855d0ee2152a9add2a90ab6084c10d855d09564d6a9d4c0570bb20f129d3c69b22e641da9d2c0f1087d4e8e27593a0a72f00fc24c83bb272d4e862ae8a44a6e3156c2af849909bd48362ad855f09bd228639784e4913b071c9b848478d3a201c2d6889f020e1b1c362822b035e1a8416682cb0a3613bc1b98163113a228441c88470ffa2a74028920c8fdb22543f6539f8d3a1b1a9cec49d22594e6e246935ea733164414a53978f3a1e542ad855d0eea15129cac19f27271cbc8a653918c1e13ac1f1538f891215742af8467224e164c966538da26a4e2e392914ca713157c2b092f2a70f13ac52247e58fca218296cc58f25b14e162de91a4a70716b48a144a98ee2156c2ae84a90a894e062ad8213043615749ad537f8b7a4df624c83b2a6f7157c2ae856107e60fc400c93798b3211b29bbc2ef0ee94dd62ad855d0a894dce2ae8561014a18ac1fc53718e96152a061c55d0ac20fcc1f880110b220ee2060c0c101861f629b7c8e70e1d4db62ad855f0e0613929b5c55f0aba432a9b4c55b0abe13928b9d1730d8d48668d182fa818b031490c5367a19612b2098d0f302614d9611282130b7a3f948d280f68fdf46c433b47e18fde1f829b1c3d507a6003c2c783b6a6c30464236535f8abe15749ac535d8d52449a9adc1ed0a8d4d6608c8466a62b1a7408383ad10b62194430882d100e4c52594cb3121962c6a589cb2907b62c4a9aac55d0ac24d4e30f83f0a5e7017c1ea47638f661d8a8ecc74703860d924a7c37906e6253a350c6a10e660b321a1c24706860e8a8dbc06923b142363e2908ca1af041c34e81351a87435c1664d1b8ae24bca68cc20b236d0ec69a68d431a360ec4022803900863464084869b08de007400893531a6e0fdc2748453111a201c9aa5353808a00e40218d1908de00749a95355a0ee074c9aa43b1855200746a1934d08de4d641528d1b0d360ec401f803900864d6c40290770932347a9adc5af11c21b1c3a586431b094d6601c80431a394d5e2f193249a3700e4022804326ae34641548d290536188468d5357a69a4d5c2378039008a00749ac82a900720a6c6b780390c42354297dc08d25f54d6669b9353a6a64d529abd3570072187c31582a90536356a9abc045007218ac30f8d41054634ba9aac4991a79350e01c80451a860a946c35353811a04240e984eb026e2004433888307d24d462c584528d3f1a7c3518350a69f220c400488b911620c29a4c4490a1e4d229a6c3b107654d2e0e89076a69314149a3c4eb150d4d163108642a687188431f53418df6166a99fc61f07e94cf614993378b2a09aa4a0c62b07ed0ec601f8039008a010c2e085bd076216dc520932b08f64cdc6d089410552345a99bd32b08f64cdc749533b81ba03ec48b53398aea10f299bd32b08f60a047c5532ba65638fa99ac4e7265a1f2c3d5532ba6563472999c1a5032a089a998c5450372153a997c5450a9e06e4286532d89ce1bcc26f532b85023862994c08d0c1e0f9a993c5cf009e0f12840d08103a223844029076a64b0c1c1365323911a201c09a53218dbe1dd298fc6ff1b4d4c762c8858f080a0f5c98dc01507e94c6688c83aea62f13cc898531591824c16166889f26070dcc36352ff96fa4bfc5be8ad704ea09cc611930315b14c063a6875125ab22ec472870ea46708bc9194cad83ba1c3c4738812976b043c351845297571eec5d2c70d070a2e6e42b88ec90370b34419881a972b45f43634051811e01440064b8f8b2216643714b8b820e00bc09a90d705952c2e9808b0b16f92cee0e380ba963f1f644004b0b97162cec1718b0b254a301c5a28c19171e2c7c84088e110c641ea5c7d29b17be0a846014b8b85ca30ba5bbc18522852cee61491a316292c2e58585ad180d2c2e98092a507120e2c5c78c2f0d560b6c17282e702062e9459d8479005e168c2d4859d0b0a2b5c1c4838b0d560b6c00b82e517162ec45858bb525aa2ddc5d588011106114422984af09d24afc5cd80910fb2015c92d8b94975704dc0ea930517552e3e5c782e519594c4e00c8013016d4c4600a80b6a57b00cc95e530f8026006405a530d838e02e2985d11908a14c2600c80baa60f15d407e53058ee21c8424d86e2a6070e2c1c381a70e5a0d12980cb1525362f7c14c8c02a10311ec34d9080a5ff2b5c1388bfea5fb1c2436246798cf2062296ac389071a188496a52fb89d60fa297cc05d25c9414e82983e6a5ef1aa423452f58b6a127c1dc4bbd8d1e17fa56bcbbd07160e3488a8ad68fd71fac1d6515d8b661a0c31f4ad7977a457456b52f3891611a2978c17f228545761c5838d04ce003c1c5838d22ba09a2977c00f04a94b061c4838b071a0a44960828e95af2b5c6114ae78b2a18ea56bcbbd16fa0e2c1c6828104ce09a44fe80150b2a0e241c6829715ae0a6457352ed8b761b8c2cc863aa5d7163c2ca863ea5d3045c16d52e781e24b9601a92e3833a01f2970d071030d27ee19189faa5bf187c85652dd8b76))) (q (q (ReplayFast.packedGroup 6 0x44d45b4810916b92da62af856117a20f6c65c4af795ee2bcc1738b4895ef17c45b48b4915ee054464b4b698f2a1e8c2f8872f1142271e2ad855f024e44d427248a18f2a156c2af87a30be2271c45089c7169b156c2af84e516871b6c26f49c795e64dac2e7938919722d0c9c78b4d138e04242e88a110b0217c40bf81351006201443088e116de48345b483ad19252da624f8b6896df16042c492fc96d31e543d1928727252d362e785d108de11e423d8c93250e48324e3c9c7005a100a5a1c19d15ed271e2e885cf0be21c1c013802f138e324c590c5c523492bce2e885cf0b9208843d1831b16424e3c5a68bc9168600848948af2968717442e78b4d179208843d1831b0b9244a45908b43271e173c2e88a11169a3104083855b0abe2b545aec4df030a173c2e885810b1211bc5bb81351926201424f88e125fa48325a6c5c916252d0e11087a30636173c2e885c9226a4e248948bc8964317442e78a110be2049c086827f08052c4e2af856107a52b562af856115e60f6c56a4af78ab6157c57b84a309bd2bde2f887950ab6157c3d188a09423157c2b08c5f07b62f0a4e3c55f0ac22c4a255c5990b26190a201c55f0ac2100a254cb490e0e030c613855d138e28445d48b0f257e12ac2548b9f17262ebc2d18471074e216c4418bb505ce2e0a55dc09905252a2e3928a8a94232d2450884ab181528465088b490186309c58c827f095230842ae92bf0e4a271c2ae8c6518c2128c54cc471268d2a2e0cf8a8a942328445a44a8b894644b2508c55b0abe128c26e49c7892e4d7a4e1c4ab16911c1e0868b4889db07ac2ad855d093a151a086c10d09da07ac2ad855d0e0e151a112c225042603fa383c49d021913b60618b18821b1e743ca810d0ef22d2408684ed05de1c1c67c8cf50eb6323a383c7070eaa1d64646470799e61d5c64244ed96921e5461387a305de0ba43978c3309da3002086c0c316921e743ca870705de1ddc0868c270f2a1e8c9aa8c7b19aa1d64174872f18c213b63848aa6821b309c3ce87950426086c3d182e305d20d8c1d1872f021a2c840f98b39163a1c244e1410d8f2a1e8c174872f0f3a1ddc38385bf184e04343218599197a30cc2ae847d138e1c242768c5709d61d6454d49c78ab6157454c936d02ae2a2a383cc270f3a1e5410d87a3190a0bbc17182e90eee33d41b1872f18ce1c245088371154d04362df86430c42043492693650d83055c05c461789164d72086c21b0f3a0d9461387950f462fac6518c7505de0b8c1748caf0e5e1ddc61f8c5b0eb20d243848a18818704349aa80c3169115a6248935c818715a4383810d01864dcc1518b7a8187309c2b4810d0186185c25293730d82271c1518bf2938f4dcc34d82ef05462fe2360d373138e4dcc15186c1093a1c0c896819f17ca1c2455d46c18b3e2aec2528bf308ee43f443088c10d821d5c5f346178186309c2cf93730c2e0a8c5fa8beb27362fcc23890fd10c2230457b869b13952bde9b98abb85de2fe24e5c7550d81185e61382ef0c2d271e1518bea8c2f4dcc1518bf90e120ba45f24569821a309c5b785690b46030c6554569984e04345b7870717724dec67585690aba15841f8860b018632ac01589c710b60eb423b86168187128406145698abe15842e885cf0ad1271e2c686a30d36314c1738cf88e0f04349b9870705520a6c5fb4707a6aa04360868b490e0e271c1548c2c938f12742548c96917f12749d84707821a2d2438386b9093a325a45ec10f059922661fe93a88e0f184c5a4810d0e0e12a461947079772185e1778cf88c270aac602456999860f6c5ed44ed99da1c2463244b38c420a52252c49326bd100e2e885cf16ea0f6c5cc43e984761f0486e838487bf067c9ce43bf8ab6157c0d384e4839f12649c04167894a4d6a086cc270abe15844e58af716d22d74659810d16b20f6c9c48b4304f62b32086cb7116d22d5423e85a100560ebc42d8867011a029c109821b03de0f7c1f486170c26162c1f2855f0aba100c0b38a6308fa168401583af10b60efc08687d882cf2dc45b48b5508fa157422484ad150d04360b3847d0b4200ac1d78861114e230455d855f0aa215745b290cb169a04340e786e70d89073e25b8899112a1ff445e81cf0ad2149a1efd38f08fa168401583af10c2230442d87db1576157c2a8855d09d613b45b290cb169a1a7455987050e0e163430983df117e225c4e384b3096e01541e249c78ab6157c2b08aab0a2a271a9c7c55f0ac217442e78b4307b62d629b6c9b50a2a29ba659c55d271e4e1c5b24af793962bdc5e5c4a1192d2bde61089cb184e4e6c60585a300562bdc9b68ccb19aa11c434d83af10b616342af85610ba2173c5e583db19654db661385a326da00ac23892fb10e20eba57bcaf726db4e6c60e4af7984e4e549b68af705020a0c5cf82e918c14db64e5939519aa30846058c270b164db29d1c55b148d4db601585a308e20ebc43088c10d8a06749b65395a7463082649c55f0ac217442e78bc707b6324a9b0c03503364d2602e8080a41b157c2b08bdd07b6331265ec55f0aba4d821ddc0430775325e3ca87a3272a48325eac55f0ac217442e78bd507b632f24e5d3af139612ac64b82ef175e0a946424c97992e1e749d9934926ba30729a4c47126914ece9ae80a70f3a156c109821b0aba327c2759349152e) (ReplayFast.packedGroup 6 0x419411353bd80ba016c18f53bb8f7208d42b952bb801e4aea9dcc49924054ede1288226a10f004484353b5897e089a9b7d36f10a14ece04c82bca76308ec9d853a9a752459610e80f690b345948508858a7631f048e98858a75f092c1d153ab880e41829d4c5910b1e1ea49b280f7274f2f9c0658664a74b126c273539d82121f629cdc2df03d91ffe3ff907aa72f017c88b5395836e0d8a9c9c40b08794e3e3968606a71b032c9c5c23f01fd4dee04c80b6963f2c7c09b53658416085c07b535f86ca49dc0df80baa6bb03c401980b6a6b708fc0f65351880e42b29a5c02f09061a74842534780be0f5a992c69d020e0b32943c5910b1e4a1a97ec2dd06c54bee11f80f6a59b041c82c5287856e09ac941c01505254a060508292a4f3164c2c78307264a005c16d4d1b88f64e9a30bc6171a3549d63cd9274a4bb168497e489788ea225a4e5c5a7139516060178580a103169c84051a9a3523e22156c2310559234e1b888d2a25f27f48974c5f8bba317a5bac51516e9463e2d1918ea11b0e24846523d804e4d2a908c02b075d15be2a9856e99eb16c467a520d8fa60e8a5e5c6ff179547461ba91d0a2ff4aa49cb44638dee118a413c373104d45062469280a24f090c93c50dd848648f2821c231242121663e08858942b00dc863410d824e043224bc4971429273606689cc9b4f15748214cf580620eaa679c20b042e03f2672c5a32189330e01f91bc96df11ec5b74cbd89e60fda659d201051d328e2da87212295324e2ee85df0f55321629c8c8486071ba41814c8f8a6a493a646c099012a416a642c45718d131e600c801301e607a405a4c6983721422633c06707a9318610a820d03dd317e30d85b30b35315e2f283d6987f018c1134c0585064a0a600c23f0192089a5fcc33904d12fde16f81f097eb2b5c13a827118d12fae56b827315b12f9e2b080cd044d2f6e119818697ab17b485a4bcb8916369a5e4c8a5110d2f1e32d859a91df1f044774bc38d561b8a5e0c0a309f60fda5dfc09905292ebe3c9879b0ee523a612288e9126a157492e43438f9e0d0a5cfc24d087603f25c6d04503512dd60d78b7496ef08c40ed4b758462077253fc3fd14fd2dbe01693a6963733549b98bf89627156c2b093a4895312a44e1cc0b093e270c093938c895317c42d184a916262dd413f8b1b171a2c3c061802703a2059c084918c9637168c2f8870702ce00bc08483ad10b62194416880716ee0b9461d8b6f16352dde08486a322860c9c1654b75962630045458b490212059c254802f0b460eb44328807163230145b7c1d1026d12a62548b138c2e3072254c83b162617c45b78b4909522a2c5dc827f18dd2dbe58985a302ce00bc08483ad10ca201c09b81c7185a4eac61081d518092c4e58982eb16262a2c5a4810915162d2401785a302ce0eb443288070e4a156c2af8135026e05fc270849b16de0a9c6024b6f975e07545c64b13980209fc5c0883b8b8642fa2e8c4eb26a24bea0b3c83b0ba2059c5898b6f05022bba5b7c46f26ba11e41408afc962711bc41d935d0ba22dbc23c8b1304fe31925b7c46f107617440b38b1304fe316a589c55b0abe1c940d384e09077059c60585d104a6059c093855f0aba120c8a090cb05f117460b385f116de174423781270ab6157c2ae8b1316ea120c8a0883b17b92dd6237855b0abe15745e38c9f1077119c89380170b2e20ea589c46f024e08842af87a30aba2dd45e38b13193d2dd623781270442157c3d1855d090645045ee8b13a196449c589831b0b2e44a22e8cb6f08de4d745d485c305d61744632828315f92dbe0b3847908f62e4c657896505d62bbc1418c5a92cb170c2e8416792ca17142378593224e17045bb924702cd2596237914f08de157c2ae896516ea2dbc0b3cb9f15fa11ec0b38b04973f049c2378281175211ec9c68bba96eb2dd42378127271a2dde5bb8cf508f633925bbc48108ea33b25bac46f0abe15745b7d2cd08cd2596237896496d307b43ba854896271e542ad855f0f4644d439784e095ef0d0426f4ad58abe158460883db177d2286381817f09c91b162e090268be7156c2b0843e8ba300dc12a45cd88f61b122c0c479075d100e2e785d10b9217c445085cd19262c4c5e4858115aa100c5a48a8b179516060d380392691100e01085810502100a2c0c5cf0ba217cc90685c90b9a324c5898bc911422bdc5b4847b0b012bde2ad855f0aba12242338017107709b419b833909c116062e885cf0b9a324c2e48b1318f217cc9068581112e20ec24c8bd4912f07543ac93a69077173494c8c928be7173464988a1093e4e2a2e6c5cf0ba22bdc2e6846f090611e4906935d16d1173657b85cf0ba2228419085cd0b0216242af85610be64834392889707b64e2456a883b05c22f0244bcaf7005e160445085cf0ba217cc9068725075a216c41683210b9a16242e48bc916de44a456a883b05c2310241dc02f075a216c441882d0ab6157c0839143059605fc0c0830509c220ec245889716d212e42284b6f85fa0c1c6208107059517ce57b802f0be52d7601783ad10b620b408382cb153a450a2f9c5810b1217ca57bc5cf0ba222842c085890be21c1c5a4840327362a2c0188b69241a11dc2f9c5f322fd2bce01681349423217c4658634914317442e78a110ab6157c579936b11422b5457b81270042)) (q (ReplayFast.packedGroup 6 0x1edc7314ed9948e286c520913b135539ee1ba92329cd339ec13d82811cd139ee73d82731db1541615b9480aa070a8c6e65501805e120c84254ff85c21dd2a60c6b529814dde3cd879326ed53f62d490cca9f73a241548dd6a92f19b45244a198f361e4c3ba93211431408681094faa84b3a3c784829d1f114ed63d487a70f42137c2a39497276a5092780ce85053a3c02a7acf771e0a0a7474449ffa9ea27fc4cf48258c4a2092810d0211e160a6474850239dfa0a8c7aa49a3853e408c7854937926e268aa7dcefd1eaa0a7474054f98f361e4c3bc47ef8f7a1fbaa7bc515150d53d61ba8369132d53ce3d488c709ee5092a28d4510351525e10a84df0a8e13dc263541d89ce507427249a3a92e268a8c8c7a90f4e05ec8c8931e93ff0dbc4ff54f18f521e9ca77c57108cd397611d823312e5394e72e84771ca553b62d781d316dd53ae3df8384a9d3108c51f54e79bba1c246f046758f7e19d2a72c7a127ba1ddaa02c79b0f2650124a5c94b1c7546c67828f4d05323a22339c5b30c7d15ae2b591b10ce5474e8e9909ea513045c0ad48f58f7a23d28d5c303251246aa667cccf0ad9076611581d8a3ab08ec3e091d4a9c71eec1c2839706620dd449954e1918a19c2a6fc7bf0ce153763c987a129b71b5c397545ba2a2516c51954d990aa22d43dd91ab148d535e119822f126553563d487a72956417417c4937a92e08cc117893688b3139c22c84e4a95752ac16d54d385b60be250cc6d12209241682189052415267650c836d06f2267250cc9d306d62862a68c4992531533e210868ca99b188c20383f0a9971ea43d38625052e529c04e8226a99314dc3b954c7893a139aa62c15703e92036291880ca03f1ebc80f48f391e6482a5cdc53523b524261b683791211263e5cd898ea82b08e4a0a54c3a956006aa60c12308d552fe2998772a97b05248915475859e51d41b1507180ae41c2a5dc03300f952e629f924ea96f082c2bf54b5879a01aa45ec69d117950963cd87a1284952ce2a184e6a8cb51944b954b182464c7a87bc52121ed52be3b892eca73706dc9cd8362a95b16ec31d54ab8f521e9c08d93eea9530934066843701f9529e0509492a94b05ec27254a38232056aa50c79b0f2614dc3708776a93f0db44cb549d819a1062a4dc0c900d552665118a73066225d2a4bc23b046208d44985495920a0d52a49c625052d52462da9448a2cb17941e94a03841a4592332c58f0cc9269651d89a506e6280a4f7c16502c627baa2cc20d28b1268e4b0822b1345523e5118a21084628a2a46c5b3289119962c886648a37146c54b547d8f521e6c3d3879328f9522e31183f4a913033421e54878f521e9ca42c097012a089aa41c06307ad50e604b9438a9031894149547f8142089aa3ed12504dd234682288d1003551ee0a68149017551e60ef80baa493082c9245477859e28cca3ac215063551ce31190aca8a7194c14882930142514aa38c011052551be00c815aa8c30caca305457841a515aa36c331102923ce4798760a8d700541eb51958a3e465285bc515035e2062156c521216e0ab2a34c6250521061e1ba812d0a32061a900c01501a64802970d2e10e1d51863d7822b025a1afca305467866a439aa32c42312d54f1632c93c4a72b0b5c9ca54638bba180aa19c7710c85234609e81a8872b0cdca1941878456061c1ca4815825a08cc1bc852311a2061e4288855101220540c3546182c61ba438654058dc25012a2fd0bf04aa00dc07d545d86360c640bb826aa5030d849408362a8b706fc1495459843a03faa2bc21d01f9515610583a0a8a71e6c1b182d7229151460b884dca89f04b4386544d8c3618f2a25c1b7059e0d8a9f3c6251575061e9f38186a4db1e6c3c98774904f209c1b981ad24d951262ee85fea88f186c31f4bc78cbe2f1aa22c2d706c5510e0db8a32a8830bac3ba543f8076056aa1ec6b50b3550ee00780152873078c05d5437866e47caa1ac033010150ce16991f2a86306e4235542f8f261e8436c83410e5d50b60dc81eea857505c346542981b2089aa13c09d052550962868215098d508e0078015047e02ea87bd0f70ec15086243850ca8371394a0d84e6a83f2aec149809d01ed507624484c6a837115c98f5199a3d24662a0cc53b23b51c36970870ca82f195c21f54158f7215caa09c019002e03628cad1950ad95046167907ea81f05ec18f540d84b220d23b1c22b0f5e148487b8762896f05a425b53b3a766480285bd0b72355502e8708640a81346843205407847e2f9aa02c5430eed500e0d3872ea8030b3c51953ff859e28cc10a831e8607058c18151c184620dbc8e053fd8f7a15ca2b5c7bd0ad54fee299850aa7f3078c3bb53f780620eba9fad05d02f94fce1ab8226a7e31ba4195870ea7df047c11353ed819a025c04d8be7278e1062180c30109cd41c62ec83c883130624838870ca7d705ec18e53e9802e01f29e1c0f7278603ea990c79b0f264c829f3c1fd03b54f968bb80b8a7c74f24034866318ad4f864b48a1b27bf0cc452553dd89ce139424384c6a7b7064c04053d98f7647f611991fca7af12641da53d5813602da9e9c05b098d2f2e5e584e4a7a318cc51a53cf8c6629329e6d3b114454f2e0e18366a79301a413553b3819e4eca9e3c06709860f629e2c66308794f0e126843ca7831ba40b19094a77f) (q (ReplayFast.packedGroup 6 0x547e2de8fe4a9ff17942089346a9d30174a9153098a4a45f6452885e9ccf405c23c8e66a1c7438ca914e29a2fa4c24714517d88ee120c711513f83a604dc00580ac9cdf16b4017848322fa1b224a5ce6f129644fa6e0cddd04ea37029bbd3771ea5537e2df8254a87750ec721847d1c6950ee240847f1ec53c1e14d8f0697f315ac0d3803301e202045fc91dd24f94dde74082751dc12fe62b581a717f139d650d83e9148d2fe650c88f58ad603bc3d487a700660204851879b0f2650ec3bb456b8ad623d473a8bf90ad623d4a6f946929f254cc32c86550f521e9c9b28a0329d209148a9822726ee0324a918d58a9d353743d093dd09ca4f8c9f588d51b3d2fe62b588f517f239d621d80fa97f323d432c8bf9066e46542b594691cea537c6ac4bf98ad623d45fc94df8cfe03eaa34c67d01f52fe647a856b2a6e19f450194f91cea356432c86550f424f8c5fc93dc931b0cbc4c64d1386721e6c3c987a11a261dd2919c24d086e433a72ec0cb01ed256e4ad923328d2288472e8674a8d308d46674d139a260d128cac5e704d1236e46d94ea93cf279c1938962999f1ef466746758cea53aa74ec4890771367e6b08f4104f63b7a47ac8f529f2465447a8d9f1cea5104a6e95331d3a4ddca7c856b0f42280c8a9831b11aa35847a0827b1dbe179c9f193dca88317742dc86029b3f23d4a8f8d9f283f181c77951958ad651026cfc56b283e23d48ca872d1b3d51062ba80faa83f181c8ca88f50ad6367e6ac93a9056e367a8cad41f0e5a4652a0fc6072329344e170831e99ff344c13c8cfe9e2b091407b80cb283d3a763cd879305ca1dd26fcce9d1bf20a6c78a53a9a0760a7481e519591ea3be66a78f889ceb1e6c3c994409b3f1e6c3c98d9e9cc708c409691949b3f1894a3494ff28b5353e6b782811d2112d60b284b49a83350477c8ed104e6367a6a0ce631a8209d46a74e63850239d246dc8db29bd23d673188f5276a511c2df8d2c9cc74384190862f0ad61e6c3c994470dbe1ddc287864701f64ea42108575045208fc7315465a8ca25d2943d4e9149123d69da856b0f361e4c3d085e727c6280c47a94dd288e1b7c9d48777049a09149ee48f58ad60c84a2393a9047e15ac9b290e10c5e1e6c94388f506ca27fa47ac0fb0842191c9d48229049a091447a467591b619d2967c091259d366623e84711b3154de2b580faaa6b36ec1398dc4aa67092c1cf553199fe09d46894dab9b7609ec6d5552fa08a454a6bdcd7b0689462e2d6918aaa5b04242d68477228554ae2d68ed29ceb39d413d8ed09c93391472684771c9154a613e8d469d37042423c91429ce70bec94482f29cdb0bec6bdc30705f1353623b90849a7f16bc7c64d2d9cda352469f8d2d04f234ca6a4cd4904fe09c46a64d499a9235ea736ce6d050609dc13e8e729cdb3bc4736827b1d353bc614082731de1549e2d485a31da154962d285ab0b623ffaa91c5e704d5528e7c684831c81352613a8d489fb700948424d2b891a528a692cd25090611e47ed4d259f9a11ec7e44d21aa46348469284771a55548ea91848308f23662a91cd8f08f63622984c4791d91437e01d84932945356686f8d6d1ab234c286fd30921be39aa984c28104e63baa779c787180b30146b6827f1a6139be737913e9d5338dc71e8e35153238ea737c47b09063d6a6c1c0132611356614082751a8d35166ac82751a89352e34d86c69a6b39bc6c18d3504ea352a737cef31d5209ec7374ef384e60a04779552190e20f9a70eceaf1c3a11ec75b551f8dae49b2a8ecd6f1a620a746a8551b8dae1812a8bcedf1ac209cc73f495b92e623bc4ad4a198dc2545a2b5c56b264242fc50c93e7204115ae2b5867b0cfa1e6c924865910a60d948d190e12a2654666b18e812a2b0a047a9551394360da450454f39d120a6478254e59ac63a04a6cc2731dc115ae9da856aa79b359c74491b985023dd247ad3cd11ea46e451053cda79a29b2a6bc33702de454a8dcc7bf29ae46e433a53b58bba3b662d986029cf7121ca724859a9ba0d049da456baa26216421e866310a6102c30d935101e603ac21091a30c5e4384053879b0f26191c31f86df0eee143c76c94d90ad65374a178321126e398e91988f5136239ec510456b8f361e4c36f87770a1e1ea43d3849d090e0bec190923329ca065411381ab1cc623bc2b585f7144953961a294e3a63e1392a6cced90f361e4c36f877729b250bc9da54d9a9e6151a76cc79b0f261b7c3bb85930f521e9c91380b1015e07ac0f182f9044e046c82382da90b31e6c3c98ed90dc21ddc28794a1280a5164a8990e1288e49f4a8a8229048a536462b8a4729c6537419089ab14360dd442c54e38f361e4c37094e4a9b3511c2c7940524fa44ec1ec84cb1436292ca6c94e2aa2f1b5c2734ed9aa264384a239515047e3b62a8ad45924921ea407f8be701961992a89c61b2a261b7c31f55138f361e4c3bb8575049a186c3d4924928b2434c5f395118cca18faa87c4e709ba05c4263550d865e286aa85c6df2a0d54263cd87930eea4c84a83c6d1229153ce27394f309b948ce51188ef14d947b650d832d12d146ae5208a45149626ac50d89690f76061a89dc65b214e527273dc37523d9398e5108a6f13621eec73d4a738a7a15fa4f9c9b312ea29cc4f982310f7246aa4ecc97313b227c45378a6d04b2) (ReplayFast.packedGroup 6 0x87420e40e5906e0392aa4c4350cae1f4434855478f9e4eba405c80b29d555162108690aa871f2419f94daaa830fbc20f553f8f861dca84fc331213d4e2e11f8439019a03f49c58439019a273432b90550f8a1a3c34892bf0bc24ad46d3538b887203349c5553d8b5a227c34e9172973f032c5cf530b8b6e0ee2983d307261609fc13c8e6aaa770f4c8b295398bd21eaaa9bcc930bfd549e7a187551e89546e8db82c30cc6459280bc47108fa405aa88c01b22d20174161550b80c60f52a83c16f03515416a3b8416a9fb1aa423254dd9eb23dcc23f8e38a9ab165c2ff4e679cce4002a61c59729055286a1d8f5d1f0e120c71e548d88fe3d6a573c58f15cd51de1ec806320a9514e02f807ea8333df47af84791c7d4dbe9b78384a80b3d747bd84791c794fee02183b4a7f3189c1f853eb8c3a18f29f1c33d21514f4e2a1877aa3a71e6c3c7868a847708ec8e953c98f361e3c34753c58bfa17ec85a44a98952309a09cc7cb0d2104ce09c800502654ed62f08602a753074c0eb8e32a39347246ee53a786da27429cdc7bd0f6628ea9caca7114420de44d8535185363c225b7c5af16dd42060139080836308ec0d853218b62549a86fc1eb21bd29ce3e38a72a1c718bca7e50b98e764fea81ec67b29190c0e1958302872b1be41ca503b8e824e52689c73b283127ce37f93ea91ff17b49e448f58c464d42231c17508c5057e0b1815e8bcf1e6c3c985dd2472179a323c05f27a515ae4f9879b0f2615ac2ee85e7a6421dd22b5c5e7049a27cc2b588f5032601e447f864729f209542ba858f0b221a3481d46478ad6179c47a819300f223fc03b864729ba27cc12695330f361e4c89590b90f42438c8f589de91ff0934078948727f123d632394dd0ad6179c4f99533250a209447a824d0ad61ea43d3803729f202042ba8cf3214523d69f0912a904b00cc07893f88bcf27cc2f3856b142a23d41228193033a23fc68986590cfe209481e53218dbe546a81eca1512b5344e4f9856b142a064c0ce88ff00ee01e412285dd0c8e1ea43d386030b2240ec07682271a2602844ad503b8f5233cc9d380fc91ff15ac03b8079048a177432380e9290e4e6c47f86049a27181c47fc6d720751fbe3f793fc91eb27cc3c9879b14321dd22f3c8f50ad6064c689903d00f2191ca6e95330f42179c47f89dea6173bac1388e8e8bcf15ac03b82450bce47a49e290e2a07b0914a43856b01e201dc03c864729ba54cc3d093a9207a277e9da8329065e277a689c56b11ea01e44f9856b2642344c98553218c8e27cc895932104a94c2e32389f31e863d04a99856b01e23cec33694f9144629b428783e891eb191ca6e89f32a661e6c3c987a11432139c272877308de12bca638487093223d498588d527d64c7c2f393e2a6173d046e68f351e8a3d0c7188f3d0b3e00ac1d7869b02124c2a9dac9f50646289281ec8ff063a00cca2b49f38ad6547c91c903d0c8e53742b586652a661e4c9da94050cfa15d4a2386df13e64f840ce84d728762902a02c24d272629cc8ee8771281a0bcc0ce803525114ed691c903d0c8e53742b586652a661ea43d387a1276a03b407a94050326067403b8227281a0bc408f943d29421ad4474846b099a432aa1ec40b18ad50163cd87a70f261e849428bf911aa139c272947727d605eca0285e727c647a415d84c708ae07129dad239207a191ca6e856b0cca186ca9987a1276a0674a0682f128a6195432b8639268e50f4a50d50f0dc212b2a29c6470ad654cc91c903d276a064c122861b0f52514c67980fd17ce032ca8854538c8e15ac3329533247240f49da819d05e201dc03c8193048a03a4a4394c2a76b48e4a6e93e0a47319ec9da503d8ad6514c0ce8245207a191c33292390cfa186c31f939b8dbe0bea91cd2392735514e2b59285207a191c332939aa81b1dc417d539b9cfe3734983950505363bea81ec6470ad6199401980ef1cfe3d049cd819300ee521c332903ca7f3477405d503d9e8239fc81e93a98f361e9c3c987a124fe44ba9cdc08100ba40f2895d12b1e8539e61548e78a72709342bf53079e8239fc81ec2751dbd40eea6182f693e73cfc7c1827f1d19191e323950b13e5344e078868c97f3004c00b808093e71e6c3c987750c8e15ac31c86652a0e1e6c32386590c72514c33e89f319e60d94a2b856b0cf653a491795370f521e9c9ad8c01223527ce2b587a90f361e9c3c9803301d203bc47a8191290e089c9fc80ba92b740ec9d4903d0536377a323c56b034e256c2b586e10dae191c27190e10dae1b4436f834502f64414a748d1293b300e49eb495b8f361e4c323877490b3017c62b46478c8e1b7ca2346478ad6191c332c03729bd191e5fc93070c8e186c31f94a90cc9191e2b5879b0f261ddc983850f034e4a149da861b0c5e0c84323863f0b1e199442c94a107ee276421090e112b527663cd87930eee127417c82c7280a15aca74850f034e0c84a4e92b309964e4c19a89d913e6292c3de85f713aa25a4a0689eaa7271e841a293ff2a6d21662b5879b0f261ddc983861b0c7e19940668593034e4a1441494e9276a2fe43d487a709ce0cfc19c953901ea4e4c2038859273652aca6a82f903c2492aa9cc0cd0f3633cc07e8365047e54de4ff9376a60f032c3cd87930eee2fe4a9b824d260d54de3cd87930eee057428783211ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c1e08252860733d41d3847d1759094e607859d0b7e0acc181956f04a62e9a181c0312232306a159c4bb02210a162ac855714a104462ab8a428127003461885930b3a15642a98111012600ac88c83ab10b621743ed886710fa0f0406f842b0cda0acc2df8ba7172e0a145ce42b399d23304669828589e612ec2438464812730c42ce809308ee094eadc888910c20e9a049cc31001a044412985930b2216742ac8555012616fc5d392b7173a121c1428b97078221ac3ed887510b60f9400183aa850b155c8a084bb167a120c54240939862003408882530a1e15642ab8553050a0f04049848320f6217443e842b0cda33a466084bb090e2a12142c5910b3a15642aa855310d61f6c43f887510b610ac1d5866d00060f94add40938b2615642a98093085619b46748b6d22823302049c5930b2216742ac855510f621f4433885d19ca0eac00183e501260a14664914119610a160f585910509094e2c9859d0ab2154c58685bf166e19b4215887b10fa1f6c42e8207878241ec1d384770fed044600685f11862094c2e38111040d0a1695b91bf15f5081e210958d2ace036c3338641040e02e458b42078aaa154c29d91dd152d04462ce803122320eac42d8867054a037c609855518fe13cc52240df8ab21554ad0400d9862164406f8c250b6616e4181885b0566219c0068b03159e568c01895a715ea2bec95b82a91591003642e887d10b6219c2c8859d0ab2154c01291191856568c216842b01ba00345868ba7256e2e72006c06f0019024e5ad92b716c5003643282a70a1e201c3c4820103f61e04006827d0c6601cc7378cad0fe900362ab885b0fb615641e180db10ce568c2ce8025223221942c9800d04fa09cc049869d053a208414287fb013602645f640939086155c3ed855907860a9c416859d0f161e243c28201040a024c14e863106a6163433885db107a0c12049c5570fb615641e188672b46167488c878b0f1208041028207053a18c4049858d0fb2044440e400d81b6155c3ed85590786219cad1859d004a44642c9878b0f120804102827d04e6207c318858d0d3a1fa4006808710421fec142cb2f050a2caa410cb57169e2d2c8618b408ff707ac8f847f7965e2c1c8a08b268feb120c09946718d3a0b22181c59d218a2c0c567803121b10ace43088a705662c0c57f847d04bd0ace42d87db0b2616742ac8557004a4464159847d0906338c5b391412b1e32ea159c861114e30ac12f8c1e81bf30c461286710b2616742ac85570566012402f8303074e216c43087db10ce220c45383c32b4656e412f8cb7196232ec14280de8fe7124c89843038566017c02485b90ce215642ab847d090611dc181885b0fb60f0cad995af196d0c0e67a90d9175a2cf45d3802b033a437c58642b38b7219c4ac582b310b633d486c907b003a4b8c59e42b3ab164b9406f428589264c5a06fc5b901be2dfa12fc5550aa656b206fc6712b1a559c0188cf510ca0a9c43088a71182201c410806d0b3a1e2c2aa820103f6081c2a982a901be1fdc3f987f5104620e44158811053a0acc3198b47090639bc29286c703ba162434e813702660c0c004833304be0a12338c06d0f1607ec10387812b6a5634ab38c870b6619c446c87fb01be0a946454c87ab6a01b43c581fb040e1e0433888d90ff6037c1528c86a23311dc88c55b3997e16e45cb558b81b6164c2ac85570aa656cc24184772b165634216887b10fa1f6c42e90d9000230941e185b9172e2cf48a08ba6ab17036c2ce85590aa656dcac583aaab67036c2ce95b2a2330eb488c95b8ab7733c459b8cd3256e33a2adcc5550aae1a6c22655b7806256d661285b30b722edaad9c5590aa610b4aae83a6a69f4d3c83b4bc98aaa155c34d84732b662f2422655b38aaa154c3aa84730a4956c604d801aab4f15542ab84770d36569c87d55af80621644ad782a9164d56be2aa85532b5643ec42d886110ce229cad18cb1256e32ecad6c7550a4956ae23e848319762d5cad4c19d21bd569e88c844cab4b025404d9054ab4715642aa860f07c50f062ac85570781568604683e4ab3f4464acd559d83a6149aacdc5550aae0424227559990ce228aacbc119003556563ed928eab270cc43865591949228fc52387d120f9563e02783c2877712841dd558d8ab2154c67a958baaba10b2ab3c5590aa6559a9fec6a3059548d63e4839c89734ff491a84b8ab1300dc02e807eab0f245c5238425147d56169689054a08314cc3884b9f87161bd43d548258fa2471c21d8b9f211e41048698c8d104a4d124a0c0a51281560e21c80cb20da55ee034957aab0317f42fd859aaaff1bcc397557d8fa2195c2bf820f083940a6814826eaaf717b41eb55698cb241b4ab482beaaf316542c88604aaef01cc499557580e625429dfd3bf20d955ce00a80cf04da41b2356c6b10d5a1eaaab8c6f70f561ac42634eaf88e63abaab7c47d2adb11dc761556b8b7a0edaab4c0cf0529559e67a955d0855559688b85e1290601a483655638bc609b2ab0c96900e6245aaafc72d22ad10ce219955d90fe217aaadc6a70d4a1eaaaacd1e3076616dc8c3498f846e1eec4c78384aaaf08b41bd80ab03b9555685387450c560d92aa9c14102a645a2aa8c7cb211d1bbe37886ef0b35553e3e5916d0dde1b2c39740e5846e0392aa6c3410c0d552e19d91ea906f) (ReplayFast.packedGroup 6 0x29e45428a95137a0fb435f8a930dde136c4be812d0d6e2f1c20e82230f551ade0fd85570d6e0b1c16b8827141d21fe21685570aa621fc53284fb09f213cc2168003001a30c42a885310af215dc1d988cd0826104453e93c72566089c5618abd004a2ae253ec5510bc217a456387aa919b15441e9953b0bc22b1a43fc42d10e520de05183f6885b10b4218c555148910b621684f309f213ec43f8bed07de10c426485790aee13442678535106e000c6738ac7001a15444668645044e104c20a84c72ae24d02466cc310b5a007488c4837801a30c42a88837119a29f400e8abd2a6e195c3d54abd8b5a44645624a7d919a19140ad84c7022e17845de4837801a30c441b8a558906290241bc551157a2954a9b443197da30c4006842d10fe13ec27c85590aa2154c2108c7708de127426684cb0a7232b4adc8885111221f443088370cce46fc8a78abd0862233453e514f90fe30c465685ad229d46fe6188c77195a1274001887f0b5a2dac8a7c02f223120de001800d1862108441b907b16d520de2ff9449119a20da656cc770a72132c266849d08de2fb4618887f0b5a13ec27c84f3085a000c006842119ce2d8c01788cd195a17fca2488378bc220da656c8cd158a15442108cad14fb036c32b883714fa1eaa656c6670ab2154c1d7955d086131de618887f09e6220423b8c1a97db19c46184bbd8d6e166a52ac65714a92c9e008946e90ff21fc547c553148d29f63e984c308264eda466c5df119920de41b93dc94ab324c3d588cd8dee166a440c55314b521fe00684c907663022216cc31085a0fb4338487b8ab2154c52a46718ab2154c53e84c90a66133c53b8a830d7e2a02216c6230c4e1654006842d0ce20ecc3338003001a30c42aa85510ce2094c2bb84cf0bfe2b1c65287ab097a2a1c23b8ce68ce315542a984c914d110b62aa855314d210b4311861f0b2a00342108577099e2ef2216c6230c3e189c001800d186215542a88421158e094c26485770d121eac55684bd19ce0ecc23b8ca484a715542a98a96812712ec24384f3197a16642324003812630c400182531811024e2168093000619b461885590aa619c443d846f0912338cadc888510fa10aa43dc0930ce200348a783b915fe01145974671800619b4618800d0ab2154c338828108562204453825f08de12041dc8043008a2cf2338c00d186219c42378481229e0ee40218aca8ce330c42d080030cda1d5412f88a7115223344708635074f162c36340939862000c1298ca11862000c1298bc9193a0e9c336800d0ab2154c049842b0b2e220495a88a715da0a0412f8b9109022d4c318c04104a90e9e618800304a619b42ac8553074e18c464843a7800619b41d38c31001a15642aa85530ce210ac43d88810fb6229c1e08cbb0eaa409c2958b2703ae31da338c0030cda30c42ac855308de12246568670874f30c40018253001a21fc6488499074e4a641548b9690ff000c33685590aa618c61e0886b10fe10aa1d3d14f204e4a645ab4303807e026c05a42538cda18bc2d085f108420c0c318887b10fa1f6c42e83c120f60e9c86c90c508fa11dc00e802b0fee2fb41d3847708fa43142a991bf151e338c1298afa951f026c1d3847d218a41ec25d8a8f16ce2bfc08c805f00352a3e2aa855709e62a3a8dfc477196e56ac57848738aaa155c531482181be074c43b88a70a4d000e0018873104132b63ed8883078256e465b4c878c3e166a439c87308de478a5abcac905022c325a7c87f10d52cbe1408bac90e7154c52081110992291a410c003001a20841db804505022eda216c00d26f9000e60480031855081e01580df10e20eaa001c00d186215642a98421169e000c216842b01b6199c31f860b0b32187c43980b92206081a439c5550aa647746898a96840f16842ac855516560f8c439886710d2216c10340038b4215642aa887b10fa1f6c433885d07820eac862907b074e0074001802b08fa11dc1f28b570c7e2fb464387f78fee2cba643d1bd013642b49c580b68fef1fdc5938ac90b2e4ad25f6cb2b199a332457a95a916b52d5e2cc861f199232c48a08b5a969f30c42d0800d0ab215542a986430c82182c2cc861f0cce10ac43d887d0fb6219c42e83c107c641ec1d38cb116b611dc8a08cc8960f15642aa80910c320faa533c63f0c86195c3e2873b0f56236637b9340907b069c411c037010120861db91a51fca0ecc56483b11039207ead1959904bd20762448afa8c6315642a995a30856176e43e8872801b003461886310bb51fa63e586888c6316dc2de8631103a1084346866d0fd120762de8c2a8fd3155c2a98a6714da1324901478b802e056a318c5bd0b8a16dc2108631176e19b42ac85532b2118c6318878b076a00e41408ac88f1716f459b85550aae11bc3c588832b722cbc521845714891e2e33685590aa619c643d842a8c6316f41548c2a8bb700342db8c2485670a9c6394253948e2924a7f85770d1100360068c08812715642a9866d179210ac64e887b11021f6c45383c104be3244240914116a50036618859d001a024c12985db005e18c423e83a710b60acc44195b88c63164c2ce8cf116ce0c0c43d887d0fb621741e083a7197611dc8a08ce28bb7094c2ce911907560ace42d885d0fb621f41e0830319d20acc66043038ab2154c336842a84a716fc2ce830310b6)) (q (ReplayFast.packedGroup 6 0x8f4a1644fd8f5613f4ad055a98ede1da43d548f386e623caad0c6ad08d5566634786912b2f17848aa5593859e0c7aac8c7c525b144062908231220156363148292aa4b13f425654298c3618743d553f3a90a50a29d3c6592a5548a615a92290965285e882859b0c42416a4d2c30f27e5266e30d86212399171e36c85c686f326949d3899b06f2285a9d3c36b274d4c86354846a9d6b54949908eb50b3e3acaac5c24d01f9033e1c680cf0146089aab7c02b075554863109520aacf00bc1d5555d819a031c1fa554b895e1142a95c7c50d2154a664680ba978716ec5e141cb8396041409b552189660a4404e82c2a9ff43cc09954b781960b0a9a6d34d076951fe066865708724152a37c5e3227951b63108bbea27b05bc3494ddfa27a04ca4d1c9a32211235e46b8e91054a377aa07c6ff281d51862e18254a66f0fdca229336a89f189c27c83f6a89317f43775445928246b41f953fd813e10241f953f58b2e164c2ff53ef84da4454030905aa5974c7420283b7001e004496583d6a76f223422853af8b6e4df29d4c3fb264d4e2e279846aa62f1bd4aa552e38cae0f3420e52e188fa484212ec82d0d3a041c2c687d904ba4162910c55f24414ad62cb85930c094a4e35782daa4a7164c31d52458b7618fa22ec69b02124a4a0dec1bd08ba141a0fcc23f03e1039e01a959681c303840fc80e68ffb0e0c0b187fca3f31f4c1ce51bf8e8251128c8c7d3275d453e8ca91150d214466147809d28fd42e613882731ac14106a948edea03b13d42324e499a4a3922656d2d90c09321ea60931e98ef08cc9224bed821e4ff25dec7a129d20c725d7c61f07ed2e969fa8226958f1e642634ac594360ddc5264ac380560eac92980ac957b1afc7ef4a1386ee0da45094ab98b52168c2d6901c9527168ca954a858b2a16442ff4a83871a1f4432c87aa95030e2c0b993ef14fb1bd418d4a7b85a20c5a53cc79b06c529de91581ec94cf45243454a538f961a3a50fc721238526f619182591dbd26e69d48da503aa373a4d6c9bb151a1484544497b8082431a4b8c08b0fb121fe3418640901b157c2b081fa8f0b02649ae470daa4233d2298c477242245ec6a544318d36114a195c7d30d150a1647f80d72af508160dc82430a6a07c2100c38d0cc21eaa0c4d1490d21000e2ac80030312155452941fb8bc20f4a001c80d000613244b8400386560a144068189000610840fd91dd224e06e4218878f0a161b8c2c890ad21b907ee195828508422034388818900061ae43c4855903f608143c082010f8e15fc12489b912f629dc5148a7d150108061958421101a1c440c480030d721e142ac820103f61e044b884d110fd0a164068189099e0a12195c80d031215642ab832b099e2942195c80d0ab2062429a89ad101a14cc298897109a20cac406897109a2000c3c0820503f615643c486b9031225ec53b870d150125c62ab8559031229e2195c80d0312000c35c87850ab208040fd87810a620caa43fc9b9065728a4541897b065629da0e0c1c1137921ee01995b0901b21ec0c4c553148e000c0c487cd0faa044426886b90f1207ec3c08a4b14364f845d2475f90fe10720c4ca8f022213240c48a408e1b04b4386832121cd10c635386a918d110560e1874706c506260c4811086570de419544118bc24aca0c4c5550822062412984cf14d506262a9855508220624534424f8b7616d43444189849e134420880cd00061ae43c4855503f608143c089711236287c03981888823093c10780030d721e1410081fb0f02108420a8a8f224e1344267857f0a6610c420b84c1212e1042218c41309e64c7c52689eb12d226aca308a4a882b154c20a84cf148d10561278003082a083c10b86b90f1207ec102878108422a3c89384d1217225a452589ab149a04b4a36870d14360c841d1424f951e000c54284d10862108489386b90f0a08040fd8781049e106425d800d0821093e0018a8514f610c42688421224e1ae43c2820103f61e04127841d14ce1042195c5230655104652689ab12d22824291837306571d7c406424f80061ae43c481fb040a1e042108411149a26ac4b4812d28da1c3450d832b0e22093c8c889ea950b29ec0018431099e134421091270d721e240fd82050f0241049f089ab289e25a253ec12d2b2529ee2678a4a94cf1304208909694c716d43714a1f86420cc450f824f0745283e2dd8c86937b06f400d4985842e104c286497f847e433a43fc21d098d19c610b850c8007000c547442d978e105a006c1c323f1000e08884cf085a00346188421130a1f1c001867110fe14cca5b90b890ff15642aa855114f6105c82a84c10796088c85a87aa800725fc00684c9130a000c618855510fe14cc52246718ab21554a24903d0cae2ebc3388a7a930f1cfc286498592fe133c6188a4b0d7e29324bfc4c914811cfe39f87430b3525f632b9054885b10b40888a8f0992134426784210e2200341d98003186229044de897f12fa292a4bfc5590aaa15444bf897b130a0fb435f89870f8e1cec2bf87730422299a4bed3e112f926f62418481194125f63c481fb040a1e0497048cd819a107243fccef08fa12046528b6b104f010c1dc46b78b5a4462216c42d0aaa155c41386b714c5209e2ab855314c91ade216887f09e614c400684211862143c27c85770a6614d42ac85510aae) (q (ReplayFast.packedGroup 6 0x2bac5828afd247a43cc2c0567585d2468c28b938118414ab602292acabc3084c10d81ed184e2b3458c8c7503a2145c610855b0aba4e042a5849b090e1d2c65795e1193d59c6b3582e90e5a0b74175936902fe59c2b39cc7516aa2c946559081193d59c65a48c0b18662ff496bc5ad25ad2426489890912452bbe5779085160959be6059085186559b6396914a97c74dac5f1566b8a2e308424c855b0abe1cb426e45818b461602b34c0190529462628b8c210936462261ad36b1869599e02e914b09b202022e8c86711061742566d667005e0094566566796aa00845775379a19632e29b6d37907f129ae9b68a6aaccb00bc6ef5663805e04dc87983a8acc3067cb2fc55b0abe1cb4272539f8b5e4e7a9d1c69b0d3a4e8c5d44ccb8d3a593a621c55f0aba310c8658cca98a7157c2ae8c53219633aa9d1d36b170528d651a8bfc925f24bc4db53a184ea2e024fdc32f13f531066218c4707fa31028c4c72122992a1e2d6918927ed145e28b93a2946b432c60e45178a2e28d4287821304364e8454381f08a2729342898a44946b145c287821b2b7528b6516851314694e8652685132741580e01980b71537005403f4517935614549d045118a222a5c550851715112a1e287879d0f2a055c3bb86d722591446543851d0a222a6a543ca8d0a262a1a4dfd6032cba271428989beacbb14542908a9aacb715742b090bd182953deb2d851f29ed596e4df85111375572e2cc85930c7d54962de863ea93f01340278ad4a623003c988547588d61aa439b8776a1130ed41d9800f21112fd627c9524970b14cc9c9494f97ea2e12497d49f133d1bb64a7892f06da24c225bc6ed096d0e8e19a95cb28ea0c6c3c783a2a8474664a11826a8d9b1b64366859aacb30e1c3e986acacaf0c848c888d4acab061422e5653821211e422856518b6200c423b8b94ac9f16b423e87550fca43eab26c4892241038e05580e2aaaf2044aab4c3f80ce30fab25d24b03dd592691581eeac8f02943158292ac8b06dc0fc564386d24752b20d2bf07ee189c3bc563f847a44dc0f6563d9f7e3ef42388fb6ac77035400d5639837214ecadd563786ea4712b1ac0b126b558ce93e80f6ac6308f410a81ed2c5f02bc05890448cef14e40dc8676ac5b23fc20d957a800300040048134ac5700eca3c56298e761dd2a3cc09728f1589e34596258f421e4c39756238926447a38ec5e30b6a1c74389955b0c52166aa9cc5e30c0517962f29538ab7f1cec3e395bf040943e6460880321f139a678482751dad35162d490c89037041c34e881a9a5f39a46a28d2e976300ac1d44b8595ae2ec413c8b84a9931e6c348531984324c6287bc23121ed0ab611882ac976b11c45da4ef18e7653226a4cef11a9156de19c95b6a03b1ac480e4beb97d62df2971c0d525c54b862d692e0952716c4549557d8fa6423a541c49f256129ee2ad8a8282e705cc53d539b886a55f23e0c7c127352d7e0018b5e982f000c60b4c998006326257cc00315f133760018cdc99b7000c66d4bcd80062f32622c0031889318e0018c6297df000c5f74ba180062e82596c0031659337e0018cde998f000c6634cd78006335a65ac0031969211e2aa8846a3574f848d553c187064f0289fc027227d43de3d990f6a27744ec46653d986624f6230bc6a90c2d3bc613e8ef0a03f08ac80f5041a08239ac73f82771a6158862d48634ac3f033482a561d886a4772b0dcdc7053236b2b0cc2490afd484e3e39212ac2f503c2724c7d800631f2a98c1b90a7246d233bc23d029607c22a6c4d70a990e8e10683a2873f091c1cf40e58bee19da05fc0bf01c936aea0784e299fb36aca988cfcab8f1cec3bb47b189820f623aec7b10c661d721afc35f0416571c1b040e58f760392b0ac2430a7e07bab09c231203d572e3cc87912b960d8ab08c5e32251583e25d91b6ac1b00bc2d69294ac170d8c1af86291575582638a871f0f55581e04d91f0a5cf4b9c07888f700b6016448056058cfa1a14aad560394e2146c4d8560188fe11e47ec55ff8cb22ef2afec5b10b463a3a098c02f026157ee0178109026304c41d6511d8f961cb434847458e821d14ac049b993724472286c50d0a0e1cec2a755f9a45e0d1231dc5b30c75202e119880b17b557de2d683ac84771f0411d4d4d8d363532afad43f1c9157ce26d8446abe31bd485c54dbaafe137a85cc7c329b5410685c9040abdf1e6c3bb4b4396861cba3ffc6f506391af639e87c70a82510c12181b70eee0b9c0f846bb8d7a1aec3ff55ed8f321ddaa75c23329d557ae2b5868aabd314f427255e782ca2f6aaf2cefb1cfe0a6c6e655e38fa642a2af0c5a11a35577e21e84472bbb033420f55db867a439a98cc21b0f552ed601885b126322ed2aecc6f50631575e0db835e88ab155c2aa8454a16f1ecc85b42ad8f660ab23e7c56b23990e763e7839cab2b565442d55d585de07d2ae9c7990ee95746370877a904b196441255cf861a09b2ae6c1c70a9554d60398d009b5736ac1409534ab97082c1d155c984820e7aae3c78f0741571619f90e6a8ab1f24a2a8a32ab87085410681f0ab83195c20b55bf85ce1dda3bec0d70ef956f68179176ab7708f40a481f0ab6f0b3c53e45318b5a14c2adac58f0b2e17ec53355b3836605040f855b1a4064fec0f755afa07e498aad6d41124bd56ae11e927aa85b) (ReplayFast.packedGroup 6 0x2b54254816707fa2eec1e293a3000e002402a80532a021b1c1f296630bee42dc21540c380ae08940178c2721322194403885b10ce1f6c201827f04ea2b540b383fd078a001c004805500a600041f29663045606bc005806d0aa22b0492a406f8aba158467c935319a9015e11283a50016145c610855b0abe015c086806f09ba13940ce846f0936121c0bf8afc80df089428b8c210ab6157c03784dd09ca126c243817f094a084c0618b312a5a2ce2109c22518ca54b463840c3844a00ac252855b0abe139426e846f0a2e3084243817f0186309c2d18e9b1bbe074464040c3801601bc2ad855f09ca067426e85171842126c243817f018600dc11082130f4616e41df44a58016156c2af84e5033a2d221dfc6072cce0efa061c0c3044a2cc45878aeb1611030e5a48225094a030c5dd44a5844a16c41528e9b19010efe18e920d13bd043602b83bf0015015e00584a5034e12940bf8703044a0e940058517184213b426c819d00ae1124086847915fa01bc9c0410d844a2dc45b08477094d015e00584a50f461e54276819d09b21cbc0bf87030ac2157c110855d021a4dac23384650636040c00c86950b3258441fc8b490ac2157c00592f3044a00bca808cc519c231c462a8bdd19aa01bc17f805716720b2c046922c821b089428b8c210ab615746768b650b5a39bc01784830e9604346ef44ed894a05fc112800b0a2e30842b48721184e12a42d1819d16923a6c13c8c64894b2d3438182250a2e30842ad855f09be11bc24e8487094a2d845b28b71094f01bc34d8b0900564212252c225005e08941d2879c87bf01748f242259816270c005851718421e542ad855f0f46126426e84df153e500a10dc00b0a2e22fc61041cf8b2e164c301406f9626002e56e800b04fa01ba086c1c70a9102a634d965080df0434568800b0642145c6108221042602a40378127030a06a49b8870317260894613872117764e8ca80406f81521c0c0868ad1167e2b8c0378c270e42412c5dd8b93274611dc7ed40a9821a145c610855b0f4602a4613880d039e2cfc252849d2a1d073e0058321138d030ea968ba881530434568800b0642145c61082210ab6157c109806f03522cfc270818509320892037c10d0be2049c06184ed161d002e0868b810e0e2b740e7800b0436129c1ef80230a2e30844068c11009e4534237849b090e2a8c42d88650552201c5a4858100de33ac054939c8b03145c61084870aba15849a98c15247a3072005c00b1631129e396821a839f002c38385171842073c2c080c316922c9454584a7192d1606396966b07be2d520e7c00b024e302c28b81cf184101be675907719f1002e56e810d0e0e002c0378c270a2e30848bf858109da2b345a482810a2e30842ad855d1726168c2f9846f0936121c4718bbb1752219443093a30212201c46086c7113a04da2f9c5171842156c2af855d09c2151438187250e9639bc5dd44ed8a2e13b46104581984e1c1c086817f033e2d2414082258a2e30845c985a31d362ea42b4936b17764b5c5c1406f8a2e30848bf855b0ac220340378b9317462e642f9843d009e597c06d868302fe35145dc406f8a2e30848bf8c0b0b621cb41ef822500de036c2f98b6100e616021efc51707be30822c0c51718423a6c66c856926d6338496b8c46844b1cb4406855b0abe0024027965f2cc213740bf8b5908de450a037c5b12cbe05fc864400bacb610843d387950ab6089400586912059002e28b8c2122fe302c56e880d182204343838225124a2e0467a8865100e216c3ed806f00e616c4012851718420ff41e285870e1a002c04387fb169204d42c0848318652496406892507fa3042492c56112490896210822495d716c474d4ae38a2e30845d484a5167d28d6640936b18751e762af855d186659bc34e869b14691c1e10982210e0e049c0d485171842156c2af84df09362bba383c10d17122b8c28b8c210ab6157c5a8849d09ba145c6108b51094a3194011870304361c848258c711a9a316a10dc281184d0436086821b15d61c1c3ce8aef98e2145c610855b0abe121c24e84e518ca2d4424c87030d36540462d4aeb8e0e11bc086851718422bac24c8487093a2b345778c330e062c145aa8b650d364212582c703181616b4b2a8c1c95fb2d846708cd92316326a577c79d26d12bae3ce855b0abe13940868b050a2e3084383848715fa1a6c24c849d159a11bc3818aee8f3b1c1c10d85171842127489a47078a2e30842ad855f0aba1e7438384de8f3b086c110855b0abe084c0d484de8e0f05242a3410d821a4624613410d843617c40868213044206a45a645818a2e30842b4849b0e4a3074896810908f24bc210dc2eb0e0e2bac2c082e90a2e308410d8499090e59cc657470795d61604b388707184e0ba428b8c210f3a1e548bf82eb159a32ac63a8775195e167c3ab85171842156c2ae854b0a8a071c2438d1b193d2baeb3887070b020bac3ca879d0eea2da428b8c21090e2bac61385a30e0e00bc3ca879d05d61dd45b4846f075e219440385171842156c2ae95cd026d2da628b93751841086e28b8c210f3a1e542ad8213043615745b44581ace21c1c61382e90a2e30842ae856126a6468c9568acd16325784b3a846f0936121c2c0949f11c6216c432880721e631ec640923d811a4e72879c1d1026e2bae0848c1c8b03)))) (q (q (ReplayFast.packedGroup 6 0x487405c4b4d849603f25a4c24501f90b66019805d05b12cfe8438b398326068c02942d9957602642ca82d9051d2cc634080ef00664e5c20884c3098251fc5f387a7206a46f2594c61d00dd2c963669624963b569405b4b1b8b0202da58cc73d04b645b2589c25b0b350b6600d826f03760b64b054b0fa456014a08bc11700351d6e3aa875b1ead2c265848dbd0b3e36ea584c5a50b56384a582c38905aa160400d4afda9f63dda577ce891bae0a947a64aeb8422088c07e4ae3aa8e46443034add8f221e843474ad5823605f2568c7ff063a177c2ff4acd9e023da2560c2932af220a414994810b2a294c3014ab18fa645d254ed1eb262e177c30245018a024c62458c35d052922b626d860691570e243a280548ba304240e980270ba2200409b489b837e06ec00d483f8cae518a40cc3df2aa2452a0cbd0e1222227fa0c5c03b0316065c2c08ab1016a077c1ee47358aa249f234fc43920dd19c610791fe8adf0e2c0b7805289df4eec850909e87474764a604381827a05348b44351848a032c02941af87da1d0c338841e82bf0cdca5e412b859e0e8a028c735046215bc456889b115606bc27788af102220fc458883907021ee45ba8b7706a60d4434f808d025604a40af923b103222340288833153a2fb255fc5b327692ac62c0803b240a02d2551c05510fa50f254fc5b127ed2a2e032806100a52a0610b90bb206a196c20e42cb890600b4afb88611182216c41681070d3a270c9cf92a70595124e249935894ff1a6cb294a35804e074c83b49c786ae014a4e1c5b122f126960ef8052924b24944d28e6108fa39424d2c47108e63962492ce531cc924062f196110d0249d42cd86f900a9184e07a80ed02de0cec8b3805311d2184c38989550142071247bc0a100a5237e9e78a48917f3a4c7c582811ae122861fa83f30c4e1422353c0f3094d1a96371889d0d4a1a9c33f868700a92276a6a86e2800f001cb2c487d800e30fa03dc00700f51c76003871c8bcb001c2f24847800e592a41ac00725cd203600396048ff7001cb0440cf800e033a3efc00724511eae00393f28f4f001ca1444fd800e13f23d1c0072b411e7600395aa8f2b001cad44713800e2692386c00717491c1e00390668d5f001c99946ad800e446233cc0072525080600382008c27001c5404609800e53ba2fcc0072ae117ce00395368b0f001c9df4581800e52122b8c0070d5915a6003955a8ac3001ca9d455f800e40a22aec0072365156e0038b9e8aa3001c6004549800e324a28bc007211913c6003933489db001c35744a9800e49ea253c0072139129600385708857001c9254403800e487a1eec00721450aee00382ba877f001c48042c7800e237a12dc0072249089e003912e844b001c8684221800e435210dc0070e25084e003907882cf001c84d410d800e23da037c00720d1015e003905c80ab001c3d54053800e089a005c007187e0f5a004c58707cd001e10d8b4900aa015c9d683dd0012001c005806f16720aa40294057801215840058007272e015c02a8cd5198a030e1fe8a3e80ab46240034053942a2eea004c009044a16b42ad855f0d363a6c45095008013014c11285ad005e120c1d6885b00122ff411285ad005e120c1d6886111822194403885b105a001c2f8800b00da156c2af855d0d3a4b5c083960d20b2227c16695010d8e0e0c981822b0f5e211c83990f71561002643387db0ac2002c003939700ae157c2ae82c72196314c65c93530b66310c086889900122f4431096110bc60b4c2cd4053844a16b40178483075a216c43385610016001c9cb855f0aba184c02980550c22030c08693ad1651043602b84210abe157462192cf18820ff49bc40c3844a16b40178483075a2184460885b105a001c2f8869d25ae041c82c95010d8e16343d7825b1069015630982250b5a00bc24183ad10c22304432880710b620b428b80550d3a4b5c083889f059a1b1c115860880ab014c11285ad005e120c1d6885f1196001c00493731886183c02a86351cde199c381860680ab014c3ab8a3480a708942d6802f09060eb443088c110ca201c42d8883000e17c4005806d02121a6c83b8d4b1d3643e4b29950104561d44839400997c62fca003c225184e001c1ee937326aa4eb4029827904ea0154241800880ab015406182a319f231bc1758bb881872c3c58e82eb1671015658d8be505d62dea029c007275a4d541ee84a900a633e459c82a31635014e6138167001208940178c2721322184460870924ba1a6c02a4009800e4eb49aa9373044a002c004805500a605fc0d392d7186a319202ac00726aa015c112802f184e426442e87df0b46100c2fc95010cda1a7462940538a2e3084381912d090e2cc45f982a319d5002600383dd044a00bc613909910c22304432880710b6220c2d1800b00da042434d90770862352c74d9653045613c40b28678800f3054613800b00a6001c56a827527122e62003c00900a6001c3d3879500ae1084344856114fd001e02b8225005e309c84c885b0fb6100c33685f7177209d456a84a907fa33e41e29501000e162c38640538012002c01b8057044a00bc613909910be232c42e87df0b46100c616866d0c1e18d42fc82550b861aec61940098016305433280c3184e4e8455f8057044a00bc613909910ba21f443088c110b6219c3ed85a30806) (ReplayFast.packedGroup 6 0x161e917869f0b0e31d48a680eb01e6408c21d86a7145a415cb15856e945b03ac079936b145a12a45e54a2da1e602640758421177e32cc2ca826d001e49f4a1c81b914263d445168a46a6d7026482280b117951a9e2c38c75229a474c4c4869f204610ec21c9389294a1a9cac1957b2b264daa353c6a728962f2e5b495188d4f02640758bbf196616442cc86a71cda2f2c371538991aa0d143c345878d3e161c810538197be30a414e8b7ca3ff177c3804587aaf203ac079929b15762efc8b0914b0d4e16d417d82f906ae161a884c24523fe454a811c0ed01ea4e0450a803704aa16449c4939d01e2268e4d1902322114e760508295052606ec32c9510a71331d41ee93db00a54e06078869e945b475451653798dda24ea9baca1316320d8a503c37506f60dbc5035373a6be284a60acc1514254dc6a36862110a60264321952915aa45829b5c291051e1654a3553698f8a1dd29aacddd053e3c228dfd12f245e51b44298363274e2c665b482d5047e02c44ab84a88fbf27fc5b491bf16310b663ef82d8a68f2f7c14c8b7ca397472cb0d82a5053e39da9a0c6b305e53cae94b8f2aa66b3ccc6e682a51cfd235e31b8639216a435234fc8d71d02373c1548f54836329144ea8a47143606c450443d7a8b2492464b8735279253d434f868f07ae194c56690ad147e0ff47818f6d053a3a1a92bc7c50c720622795cbdf24ae2c5269fc5a30b3e3d82515cefb2a063d0a477ca8911de28aa2d5c5ab1a7d222e7958f8711163dea999ca1b0476291a981c4ed2b014bc62608416a5cf1bf418d51f38dfa47ca956c5b30c85001e1c380070ad212b2953c61d0e914a4e10e90650585483689b9507241949ee2419382a0cf15a483352758422087c0d4525d81420a5292ac7171155492e2f18a8b17d948f630e8706a4772aec2c88ac0956b1ee43d78ab4a1c716b42d890e31da948b6261841ea453026c20f521f831e462a906c5e30abd47fe0a688d0a10b1e9c31f4fd3ac5643ca7e7c38900aa059e0b39084917b051400d488b917a222c91d4e5985a2255a723c0e901de00cc4aa80af1cb11bde3e286f700a917467238fd11be63f3c2e88fd28c7b1e9c31e51f1894a11b20b0c0af02c147ae95184aca37b1d1c9e551b38f4e1d228c8c7c50d15462e2c080ba99ab005466a51898982139237bc5e507b21bdc8b6517fa0fe46da8bcc57108d106960d2819f03dd45d632284e4a2e71f2cb13514d8f8a57aa89ac211044603da897c78f299144b643e83d8a24b2a2c1335119847e07ba87cc25b0abd43de2449298a1e703cc0758052a1ab1bf402a50d186721b3439742bf871a0afc82d8061213d4326030826c97cb00545f250bb81622fb285bc6f5067242e2859c7c30ab5428e1c6805505861bf42f5826ca1431bfc272509f84b609b284ec05504b61bf41364459895a116400d509b88fe249284cc92509063ff2846c61d210b1d042cd4be5801e2f9283cd221268141cea6d84e6945310945145069a65a12b425e84e4998b15f42ba84c91989419e2b884aca0bb16546a65029807a4dea7fdc4df0f8655fa7edc4a508d13c06780847f09023f32780cfcb09063f7a732c47d1c950f5e2f283d69cc316fc9a146fd8dfa1be42cd4e59a08a014a729c2950b320b6a728c62700a9377e26b84469b771f342bf4d4d8b321c0268dc591177d33e624184811ff533b6366861d0ff533ae380805499c3548415f4cd98c42166a66ac01902f9331602984e30e1a05f425284ac997302842594caf8e361cac02a4cab9576164485f471da18e01042dc914b22b6178c655871d0f961bd42ad8c0105ea22ac314873f0d661d22655d14b0672456a64fc5bf0c85326e1bd89668703083c10e83810351300685a8c008cbb1974882903b0529325e108822301fd324e04e80d89903074ca7f4c7b847a07b263ac7970f521a2a638d173026d31be85986429427284c50d4c6581ee08fc4ff4c5b8dde1cba62ac18f0332014a629c14112ad311e3d387950c85310e9b2935a988330043cc90b8987f1cf46004c3b8132582c1474c3581464cfa619d275096530b637a872e984f085c107955303d930862df898a983b17acae74c158f8a5424345431184ae2b5c27683110f4e166a608c54b0a9e1cfca10450d8a1a151a605c02521e9300636b8bfd8f861dd24cdc5bf13352fce2be83dc97db09b4915904700a52f9600b951097c7085c10781f097bb130402a4bd18f321e3c3974b6997a22da44cf4bd186ee0dd44db4bb983d2078c0294a1781962ee450b4bbb8a2e425c2a24bb98cb2471c924840328d91a9e07986a695ab032c1c680b1036e510c2549231151619148228ad4877f02641df91f08fbf196464680332a220e34a3687df0376411c08d961106c61e3c3484ba98ad213b417c4b4f969e10ba5c0c5b30c422e025d2c63f17474e9c32146a780761a9ca3c8a8a877f02641df81e500ca129a5cfc5bb28652e662dd8b130c852e4e11e88c692031a042d986210bc6166c27686832c222404302829522ce4a12589c6390f8a20343b28b12971316f43214b81970218f25c1c0cb01de0174a1a91292a2206ec2b74b81871a0adc2f185ff16f71bbc1104b778ed615a24cdc99b0c7d2dd601f80b696e3008444b4b6986f6289a5b2c4c307a92d8696c934696b34b641374b5584d617ac28b92d896a3)) (q (ReplayFast.packedGroup 6 0x8a41eb883d252e214c04c80cb22c254643c380f325b22da44128a8b217520f614e822907ae48bc8e392d92a324f2c9584787853a0f5c917912f249251649ba43d785b20f5c14e80f1225e00cc917937287af0a7416c91c701e24ddc02e8f6c85b30a7407880ef0452214c16c9160853b48bc11491cb053a03eca3486832a320f5ca90903918c90f5e11483d70c720a7407d86832396188478a9469245e145c37786fd0f0d0f5e14e9365140648bc629829d01f608a43419518853b08a48e586211e562d243e2863912022d2411486390f8a472c3108f2b107a19f407683d700ba0a7439e90a316a90a7614e84b287af472c1148f2b16921f1441e80ed0c4245841eb4b49969248bc5624b498452472c3108f2b26c21f1431c8b4912031a0c4804b49a6c21f1474091cb245e3d4c41e8421276120f61148621233a20f441449018cf624048b095211dae2d229b0c2292396188432192d90b7616cc9b053b18876286c523827f27614d867a98e8126ee09fc894933526c239b2629cb69142608fc9ad84a902a6314a07cc24d01f14f3e040889b16713f8e0e085069b033a9c6c082811fc51c36915870ca797209450982cf2c154efe2dd86e2a75b0d6c08f82daa71b0e2c823801b00a6047c18f50d18dea1e9c86851078f66441a78ccd192231056e02b815a9c07380c14d8f18a59f0c84999528393c2579291dc2cf286d48de1368d58a3cf44946ac515ba9ee2a5c544851913813c7e78f829b1d7d435628a8a46a0a70e2c86a4f6d8452548ca1195910d210e4e1c98a1a9ed315a43714787868a595c3c3425984b2275237dc59b0bdf1bec2f74f0382ca4f62773c1a7260d3b968b088289daf1bbc4554cad93aa26f44f54b839d123ba41388f3a95833b9c772842f1dad10e62d98cac845310e4114868c94a7003c00a923704a922662c7859528e2095242cd1e71cd510ce219956e904b2da40db8a129033411c82283448bb7163c2cb86e287f3028c0e083f887af0a4c14ec0a116724a12114c43922b6430411487cb2aa20a7440c865727ce21641eb429d939a456c14e809b2916206214ec29d087208a4aa8915b2182199c06d881927ce3a147438e77085e53d21cbc0212ca90a768ad829d0136206432b948a853b0e5ca3f9397087208a4aa888ff053a176a40cc2290872294a1cbc29d072e209440c843904521f2c8ad90c107ad20664e682290bfa1f2c8ad843910323c2c7b48eed0d1e22d4a398f6c904b10e411495510bfa456c04c8ac0872f0a7421c8f76853b10e4114955122b620943e5906f222e00549cb88ff053a48ec1cb8d50904b0a7441282290f96456c86084390d1e55449f383d6904b273411485fd0f96456c86084390cce036c40c868f2aa24f9c5668ed729ea2264a398f028bb720946b7442f87fa10bc2ed92ce969f0ccc19689a6913322641fe8b4e916b186404883fd20a62262412c2731dd908a68ad822925050e5e1398ed68453456cabc8abb177e458421c80cb013219642f18b8301fe08a484787c52afa4e345b487ad104a286c1cb88551496293452389ab116a584a5c1c0331705096612c89eaa74718a41484a07943647b4191931713d524be503892ea74354345254d7d8c5201524c6c98d12c134ce6828d33055235f28adc43901f6285434f4b4981f655e4149883da84e2d249424439887220f48ad833924a9456e8ad89a325074304810515b907a10e43e5867f0ab617f43148745177e0a5400882550d3d30567998e7f054e3d0a41ec83d01e603c421c87cb13f2456c85f90c12b6a49542c891d3230e09a416e8abb06c230549ce515b907a10e407887cb22b6461c34591951ab1456e8108439107a19fc38b87cb253622ac3838629177d20f634f915b25060b7441e89a29b5f150c4ff483d907a10e43e5936523a6461c1b18daea507456c21c92558f9656d44c4868b0e5e194c366483d88721f2c4b291870d165894329883d2506268a8adc9a30d3e456c8b0867f08721f2c92a8daea73f17041db5389802a099a977c359195d2d9643e8b6500a54ac61348d58a0571b6c9585023962a30a41548b7c9cf31bfc0bd831d05ba503a6fcc58f25dd3726b14854e9b5f0a441478591002209524e3c38b02f6271c83f4c0b82a24fea5f6cdf917da0a8c73c4bed9b5e0a746e44a2d948e29344d585210b0f291c8e28a1a887310ec8118587228a28b48e98c7517da471c81590bf007a03cc2e1922f08724d7c9c482dd05d20cdcb0b830b231630540e38d631e8e38cc7ab8c0b1e454e264c490bf0b1e51748a682e320ae4f8221ccbed238e161c81590bf0b1e09a421c85c3145a03cc01e8c75228a408c9c482e92bf20654879918b287248aca50949b07a61334520539d9ea6358c13d8ee0a713277c8a652fda97a462a8a6cefb1e860a84799502b93462fb65168c750b0e453485f803d01e603ac04c8cab0b1e164414a80bb230e45840db902b17d9453691792fd2046280c51689890b0e451421d8439229a4e2416e82eb05d20cdc18f8c432af62da46e78f471c663d5c79193dd119e3d429c4ca0306360b8c8a98c4316d24f8479952fda046280c9b28a2d18ea474c2c3938923ea09141a8809d01921ab497e9108a7132354afc936b9b9a3d0c1558f32945b161c2dc9579218e43048a5801122c20a4c4d145878b0e4082353c2c11ab1) (q (ReplayFast.packedGroup 6 0x4b4207ad2850106089c5a680f501da4a1c01b82dd04aa4d242c8835f21ca0d149c689a30f4252dc149435f9046016c02f82dd006e020c99a8345070e05741d08a530f220d7c3235287844e1a7a5a6c08317f2089c9438b4d006e1a7a943c08317f2089c1a2869f006e0b749a48957281e562c2724b4d92ae2d324f2d287148d251e4a389e5064e25b2941cf451c62120c79a511ba72a08ec4cf4e6b8e2a1c7c3d394ac974b3cd471884791e791b3602d87ff13c10a6e7a38f571c664d2c7914227a7fe43445d286652236020c94280f513f20a6ca1190b70f8642e411386f10d9a4a0a14dd11b0cca020ca1183390f86089c942856b296e20a42b594b706720a6c12c8e6a844f020c1138f6a974b2e949ff90d18b66180c2ca8672974b446c5d2942321721bc486846cd8c4220a43669625296d43460419457174a446c9428aeb21a2199498350d180ba44a413590d12b6e1e4c25991cc974b446c19c8083250a1994a11856b286e1f0c4fe805d183a44a44fb87a70b1e2e92323c4e727ba5314323544ba8963d3288dd11b01064384a114bc385f62f0c178546b978e1072a34d1050585518e6ee8e8f054a3d4aa25cdd71c720744a1053bd949617dc524511b8cca446a99ac82309ca1bfc9de511ba2364f8499a511ba236020c94294230ad650dea5b88292395446e1a2830d00ba0e2c9ff9423223639b4842c5bb0ed64212a14d0ed04ad508e9ff8640a8433d647938f7921ea38e245acf3b1dbe3cdc77d88b51e713dae4fe805d13ee032c1604f679ece3bac7b58f74a4a716649294f6b9e1222d47b554038bee24aa9ffc1b101054fee10681ec877f4b041df48ab8f9622aa4cdc1b113350e5e23d8396a7ef11e4afd50f5805e43d29f9c5412b7d4f6e241960ca7630cd41ce53ad890654f23a0d3b117fd0b5e3a082d6956b4e5c5ff465b8f6e2ad20d7c65b035d0d461c6835082bf05bc0af4b858f8e2e12359c6b32759096e279848f0b220fdc00c859308d5095e12b825a8cdf1edc337445d88f611729e1c1b127851c4e1c587129cd3122c9554dc1883623fa14dcdc1053639a2514c915145228ba9ecc34910353a1606c8052946f3a147438e6b1d1222d473b49fb93f627941948a36a2271f4c88949bd93ae28744de89ec9537004454d53cf929629029c6d3bd27194c0e33f86872631426e3ec8ff790b60eb251cc47521363fda510c7cb0cf64c0a131c26320d926364c6832d066628e2198c9790662289a4f8c9f112e60c9451053cb823e014a9d8cad704ee2b629cbcad704e22df24a3c32d0646251a9bbc7cb0e5d191e9428bf9010213941ee864706020712656ccad14354dd62908a4c85af0b5c1b049c19542270440a8a88a133524c00a947c9ffb47ac17c429781420a5a7f8cffd21323fc449249ad8ac626b29b9c4a50f4526b64d6851d0a3e2712910c6390f8a45b485a9220a6e3087c26353618ad642ca8f7d117272e47ba028c51500a14d1e1699148a56303d40768052a0f341e402a523d8f9656d2917c25715ae01749248a8aa38f396418f51bfac564d9289ed13d048a2a2c1a8826a9bf309a46fc8266a36719648ca516181460fca89ac00f151650e43bd50a3951609aa7b6c6a905f13d2605780b100353c568d180fa958306e45604ee589ea1512770c17902c1089e94282270e7a12ca632c22f0709315e9e2872126d1314e39e936896ab0cb411d4b318fbe3102592c14102a6006a560c219263206dc8d94a178e420bea500c14d027a006a4e6c4a1093e39b24d0c4a508d506ee0dd893492031d9432148d78ade028c49a483d87124f3a3efd54f0de242e239ac6530caa2c9221dc25704d2096e56b825a85b3503c47f931e8453179489641b1845206c48d1866529be16fca2f82d9245e10ec0208c430d0a4d9489a8011032e1f7c772443ba6ca280c62942d9845206c42df945f0d06199416c83d79ac63d4c1418f3285b308a40d894df0b7e517c21d84210082468c8a282dd05d648bc6e78f471c663c8c7ab88cf0b0d0a76500836f134106c6114866701b648bc14e83d70c6e18e416c883d03621a0c33d8a17192e2d2442985e30bc22d54a7941b1907a0b6411483d70c7218dc3e2829d245e1cd421d867d01e603ac0d891c7177e4dc439e800f214506c633e87c510a64d1c6ac88d70bd6096c28b873b0361235e3e288d704d11cd641e829d04520b641eb86390c6e1f14917866701b64924a2c8c97233a1a448df87350cae548c62b8ac129e520f614e822905b20f5c31c86370f8a300c41e86830cf6285c5a488530bc617842a48787139a1cec9fc483daa320b6611483d70c7218dc14e922f0cce036c07882d9238e24049a394f316620f7c41e8b55939a2b0696f8ac096932dec8aa4ac194362b041b4825914121bf49ff4b3180661f14348912f0cae4d7c96f89ff23ba2c6668981b092030a7416c91c701e20f5c3e289010d2253a49bb43d7853a48bc11483d70d062cc49249459142e214c5a48a131632582a50bc6810b661a0c8b085e3142d2d26598829d04520f5c3418f4d1d02199c06d91c71dfa2d244e68f4925be10bc7a54b499ac623fca6c4b3187ae240416c9347045219ec2d992d90c8648f48aa490185b2471c1ef829d04521a0c601883d139a4b7c3c3483d84522cc414e47879dfa3d347708f49116a3d2a1ebc29d245e) (ReplayFast.packedGroup 6 0x21f4029800b01a2006a6e1c87d00a6027400d4d45a08216e42198d452226370a6a2d04126824fec2dc843302fe095431880110ce241b479a8d611dbe37340268d451e8620a477d4dc3953a277a5a1d045224523de04e88f68807100c6e14433aa5210cca7787df086654a45a190e70fa253bca8b95030e5e1bd44f055038b76190c77189e09937326ca81893099370dd464d552d87b254b489655378982441aa96c015038953bea779516a6370f4c1ea8595263554a65a195170866439c92a93e0aa2f10cc6cf453fa7f6245a219cb432a2e14fc3e8867b21ce10cc2fd87172a5253de2d994f6aa2f10cca77cb4321ce4f82219cb430a7e1a0c2b1866729de545c3908432aa2f53bc5a1853f234616cc33d86830fa206c405c924f0e2e4bfc62354ef968614fc3e8856322aa55e4a7787410a921a0c33392ad0eca10ce9fd8432a9df55e429f8683168606c405c91dd255910ce79a8f3b1e8a37342d684328a7f545c29f8a0729dd54a61c589e0a9df06c472649bb93d2392229fd4ef0a7e545c27189f311a913f625e84fc8a7f2d0c4dd81570a7e4d040fa49bbaa2e06c496993e11375545e8738b42a6f3126c9bc547d8f9650ae0d88f01a8561a2a5a1d47d1e021f2ca8b86f513e62d0aa8bd47d23f254464f08d9eaa13415421680d507b1540e1bb893a8e930d643a454fb882a1512a3ecf0129f61ffc10e838b0bf6083410a89f3225a1f2c37a95d90bfa06c4169958122923b8c728947d0d1d53fe7ab8f550eaa3d42732ce51214d05e60bc8e64a9ef0884a7b54fba3f206c44f08e4ca9ef1e9c9565341a1824102934d34125d1419e265906724d148a604a9228a107420c87d4f019e0247e49f054f3870e28e2780cd9f1e021a0c340867b1e6a358476f84e709ca009423784af0752216c3ed90932b323cdaa5acdcd1df73bec14f8f329e0353bc6cf4e6581aa52d2726d5611ac139167808e451cca3932a77d4e926d535f694d8d7d177d53a68609516a9c3027c1fb54db87de006aa6cc4ed0ad20bd29fcd27723b24fe2a6ac49d0a9d420e8419620a993127424d82fa942316a450890d88dbb1b3c36e859aa98b14f4ae854b78b0202d2a3bc57108c94de62b48a62a5d30bcc97482fa92cf071cb3249598cb2499a376c00f07b107eea3b81fa86d71bb49bc896706d62562a56c04129bd407e00b901e9a0b34041d88d689377440c6824927937602ac49347498c521d22a52c2572145527e0f580b8a927055c17d45e9aaf617a2a42d021010a1a7a682d5611a094906920841ea8ff06c421f547d883e10faa3cc5e1225951ce8d791e48a0314040295471883a50e606a91e4a86b3a246b3827d1e754fee87f8f3aa7df15242cd46fd8dfa0c722f4c9f307a6319c2f4831ca42b198c90a4dc587b200546e249f5864e0ccc4fa52d3836202e290ac0d7058937160d892d307b1370e90a859a99ff370c67f828304ee37129e8c5e327dd0ca64a1832912ed441e02a85e50e01407e00a81c515153f567b08f470556374274cd45d222901d601280749bef25d42fb89769b8737dc682827b1b8528c69e88a309b83046c16d4d7986ae071202bc057287d22f66b786c984fa3a42361c6c90b0a1b0a1edcdc107b51ee60ac88bc8ec73f546bc82811d311c2631982350f72148480f837b0ec6441c45987090f0653828f8ca8b23c9251621189449ecf032ca134a058936153a4cec54b23e212b21bcc379133a17dc7b38a0506e628f2714ce2914b5289651285f71445303660683d89c530fa450e49c1a2d61dda4cec3790bee26724c0c9c1130138767148e1ca2c307048b04f67933a269a606d0ed0bc917664a0841a857708549fd408185760e2c1c39439057602047b391a318524a6c5ef861115ae50d402f8c0d0bb20ba41758b45185e300c16e85a727b22feaa1cc9e117fd3d9e97f82bb810250d404180f11ece0aec07783dd0f9a15fc01994388577020c04080ef057627e47b342bb81060204a1a8f6701de0f7402f80f100664d2493e81b1037244ec50382baa86f4ee438852858c3e2f027b3c083010203bca1a83dd00b6017c07480f100664d2494281b1017612a45408cb30c0e4ef47b3485990b23bb2a11cb45185e43d45fd53dba4ee0b6a9e5cc8709c14636017918c8237046c9e55395836219029c6d0850c813fc60d886cd0c8128e61c588d517fd24967f88925090228e29c5c7a50f2e1cba99ace3508e238ea968ccbd0b324e2a280c50126e5258e72883f692c31f0c397495f92be258c21189609ca3188c728528789e6119a15dca47147e292421193328403080483182baa027156c84f4eef950a19ca771c38b0dea1e9a323c6472c8d3b763e1877697f356bc9394a53a0264b32366c56b0f2903d629d81f48103020407a90b10105089e5298f5f1f1638fc9ed8f2c81032fe407a8227250e00dc04093490d9932b68d6910d0ef9089e0418bf901ea089c895803701024d2402d87ff006e431c4b29625296e32b25fcc0f527c24ffc3038b4da77a3d02529c2791dba3b8c71593db1ddd20962ca85910c05208e3368f408c8f49cc830429b9bba38fc7c58f2d1ebe07443ab93ac852f06dc14b40f5844e03d48a2869e81eb2fe4942808301ea0cfc19c8703044e4a1c01b896505d20b74411915f12ae0a6c4d18a5319662f943cd856b104a0d8a1afc941082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c5018bf7894206a20d2c37706ea274a0a7c1a7029e052c12281a51da658bc24c91a50b2648bc10b8bf6a45f1e740f881b3066e0b6a769c14f228a052c24f82f8834b053c24c936503493b466bc8ed10b4e3b4a6bcc5a50b42167c76a45ab8b563a442cf8e8e944b02846bc47439306443414a87430a090de61bc823b1449406e32092eb20353daea4480f6829f06c4aa68337034e065426b84cd048a45140a78d59048a42bc917826685af0b5c2cd414fa28a053c7b580f6829f330c01f81b1234a03ac2c780bb087a49f4a43814e9ed703240658a6d84ce35621bcca6f0bee29b21a8c38918060de461141bf93ee44a47b583510b2a49720ddc1bf03751f5ea268ae70fad41767b08f8d1e5e43d47204e85836a40d482e896285373e2414d8f52863f411c742831e9a5f350469782a11a6904c67f781311cb535466a882a11ac5538e78d808b1c0951aeafe8e830b4a3d7a9fcd45b239533fe05c81e916351afe35f898e8f6b0ddc3da49cf817200ec67f49c99142141a486c47d08e23e02212c9c9139e10944864e039c063ab20cdc19b010111b623684aca5db384468882811b714b0630e95370f4d48e62dd8f6898234b64321861f243648741058c109ef711d47e44aab8aa6155c2ac8aaa945f3dd4744827f1e7526b612b826e930326b44c08a2e9b27538c7b94c939ef611dc7c34909856a324a1b5c90906d51d8e3b192391b2609fc69c5239850609f4760520d813e51aa735ce6b25d93b5e2fe8ed687bf0f7c9064b138c6e2c4a28dd65d0a35408e83093f88bdf197c2f7465b8ac6196a795cf2b20454236312908c998b1354662471da5821c7285dc23f21752d2691c8b48a9030d0450b4ad5815e2b52309c613262d3b5e3e58ed691af091446b520da4ea4832003c7d3000d197632e94808d4b16d4352525781365902675d2570d191f5e92993eb0fae33aaad4c8c10d8526661b48998a95754a4a26545d8586338410b8a32a02f48ac0f94ff382aa050c00d446d83e206cc0dc846c9f9b40c47e64bbd977a52aa6ccce671b32405c7f9545b8c42516c9034fd7ab4210546564fd1a62602e491382da9f8f26ec02a45d98bb24852298cfd11fae3f1c2988df2a1df1f1c29995c6a11b0ae4a1346f98b2e1be4a2e4e97a20a416a6c4cef3228e41021b2d08d06c92a866c490ee81533a5c0548fbc8a37146c55054d3882e10643c995a88087004c02194d2a9b3083ca6c55eba0aa106432f83d8abcb16f4af04b6f96de3dc2af0c4d507651ece81f877d0f65377e2de8ddf0765530e20d88ff2985573eaa78bc720a9538e6b580dd1bb5532e7bd8e3d08f63e1a9f4c48d29c53ade2bd87d69d67532c20f4eb180264fa2549ceb115263adc2d08eb28a0312fc25e850087f3085c20e83f8ab9b553c20e55bf9ebe38fc7c592d71e59370e0508dc2ab6b29742fb8a5eab5f069c04055ab89861392a8dc17909c94aaea8d80d301ae0f52248c491255556a6107857e9c9f03ac72745f38eca1dac2f955a589063d628ebcee91eea09ec6b34ffd9ffa475c9b342bd857a23fa386c1530e1914664d58a410a3229127aec5751249096612c93bd1dd53d6e7ad8f6308e63d72ad0d1ad12821df2ac9d405291b11d4a4655919d063d7c1408d64ab0727a480782f8aae307843c5556fa232033499c556d81964f0aa61c419082e0354a914e8595160c2c74242bda35a55ec47e94c30579294e7ab8e331ea63d1c79185a114a60eb2ab2cd1d1aca357c87a8d70aab7085c10781eca2d345a482d4ab79d1a3e0c1408d6a8f7b255c8fa47b391fe099c8ca8061083d196e32d87b30f7a2adaaa7c0d12c7554f6030841caa7710740688baeaa531e4caf75517823619e29b3d36705f1540e3c895ec8bdf0f2c2f754f7a03a536411484f70c1153a62a79331033e31ea0f0c1e703c2014aa14c5df0f2936ae6d58344a03742d43bb4eb1952616bc2d290009d5f50a41354e679d62399c7575017850236226ccd0ef1d620a046cc500f8ae2447a7f9d0171fe53abe7578eb69fe73fcc23990009d633b3cab68eb09ff30874a354d99a0363fe423b900e921301cc4844d899b3236242398d8ea73325b40398918a547458ca3a515982c6202a7b6c1b90a0d19be2fb866e8f17003c3c54e6788fa11c476448378c3e20da70dc33701010e8e1d192a29b633a9c70d81d31b61397ea608f6d08d528b65b48a2c92730cbc49c4e558c4e42b26a2d205224533fe0f28b1a8f5707a40f187aa941b0dbc1bd8a0c940f399c8ac8e5f08ee39524dec735027126ee31483592cd219e2219c01300324e6412a417182e210cc6a28a068867367c219867b02e217ec3e58bff0e2e53da219cd9f02e217f467f84330c6244aa219c1711a8a10cc33884d909a617ec50f9317137641b44de4cffa9d2367a4ddc9bb05e905c667f8433029235142198cff047a541c4ef81711b3d536610b82230451521600a84b2a683440c6e64cff82e24b4c0d8910319fd038e11c80e2a227282c52d96431439351688984329133498cab24171886622646a286870cfe06c4a5e8171043e08f410a9479029208740af963f2b8653642ba899323fe514420f86771cc922669698d45268210cc09e814d12b21a0c0d88899290953be55d9020a68310cc6a286830ce241b49699041113316e4302889913453bee12495068017) (ReplayFast.packedGroup 6 0x9542c7914512ca03b40c981a700ea091450b84dd037e27f48af91e90fd623a483f94872359285e0ce80750aea33ca0dfc35100f206ec12a859300ee03b441e914512ca10840ce8193034e01d40d8846d037e0e1ca99815d0c26252c0a741bf80ea0d4403c81bb04aa164c076914512ca2854210819d0326069c0d881bf1296184c56b8c23134309e45ff461380ea091447489a0837f27ec1bc8f4083770d440ce81a7036206ec50b860683770d4464b80f103263cac9588c87037606fc30991ca992f0d4403a80ed01e2325c92384d1295215d40ce819300f201dc12281b11e564ac447491610c123aa49de8a41291a3e0a3f5d2b101da01d43f54c9786a2064c0788f2b256201d426e80ed034e091464381bb11d206fc2a3915b20fe376c74694871e0d321e77383508fd755ec0dd88e9037e13ee643907e86a30914725835109f603fc64b945906821faa27dc35109b6392c12284fb1ca600f441d90bf218250bc9c5858f1d6e063c97e4eb78362454ca9793c70136393a729c1b11ca6392c1228eb70076063c868947b231602649c04eb79ca613ec12291532a0e05b4ab190409ca73bcc27dc34106a309141a884fb01fe516406380c9221113ee1a887411c9613ec41d803d00ea091475b857525fa063c7294eb786a21d0472584fb007a01d4122921f28a11fae338803b231513ee3f583519c9609140ca8351192e13ec01e918a89f713ec3cbc1b10c0d13ee1228351192e4924857833723cd0d460ca8e4b048a06c430384fb007a468c41d833d23161e5c3cf877506a113ee725927d032a067c03a920325fe43cc12285810362181c07584fb09a215d452094a10c2e4ef4a0c44fb866e181c21e8d590f660b0427d93369d6700ec90f4e819e9e3d447a38a991e95394e94c8cf29c97091472584db1719392e12280f70192031c5019109048a03dc0648eb301f615d40d88607019601d40cf905714da451417594a1137226ba6a8c24501ee03240638a03221133cea508a4097cf070c886435d86ba4c62575c76d0ece4c621aec35d1af92a4e87190cc94c34c8c83a4a5d9f7a3f1423b8fb6944b01a400d48b1814222c402a4a0d9f96580472548d381460fd2281c50307ed11b64f9931709b9053e4eb8a0b14ba234c530414b801e427a098c0a102360d5c729411f91b2131a03ac46d014e01d403b811f0296053c0c989551c8e3d240fc8b0b026111b608f814b048a06c42368cf315d6515cb0a8be713ca136430393bd1ee911b603a84d901da091408f846d12aa2ce42b7838717ed11b60d38075823e3adc05780b1048a052c26681c7029e01d4b17952f04aa0bac2c982dd08da078c243812512ae2ee4353d423180d04c6243812480eb047c75b80af0162052ca97814f1d6e047c0a584d909ae02c412281c708de05fc0d8860700ea03fc92480cd12ae07e44f281030a86126c3208a9311be04c203ac33d023e3adc0588195029e4bfc879922b0092135c0d8842109b2181c190846f02fe036ca3583792b2201d46b6411f823e283403c80770d4e05bc122838b0b02360c00d4a0d82a2535c353c11f0d4e283485880e900f201dc26c883d13be27fc7994a0d834e1a9a4e1cd511add267655c88d191a240042d38ffe91a3167c2d0900285af417c16b47d78f2e49423a1ce331d023d1c4e18f228d4f047c0a886a724fa360c89b92750ce2136426b84cd029e09143f5803d1076095446882f50b26026416d91d922222672353c11f048a06543538743007a45923a1c6a70362553426b9183141a4f32353c33d03620c840a884d909ae053c0bf84210d4e0bac16e87428d4f047c075833d036255340a884d909ae13340a7824525fe1abc35386e10fae2da446f8f548d4f356497f80eb03620be4769933924fa1ecc47a81b1144a1a9a8b2cc972315283606689e48fd706c4a0f407580ea00943f54997a5fe462a3a1c60706f256fa09fc03d0175047e1228743023e087406380c9019604fc8a980ed126a265c1688ffc932f047c10e87430192031c09f84d922a6032c4fb81b11ed510cea2d898a823f06c48fa8079033a1d0c08f94df05f616ec370898b2395047e8fa8193033a1d0c122811f071623a434f896505ea521c4d1411f836213648fa860700f201dc41e8193033a1d0c12290b1037e265c4b2825505ea164c16d811b023e10cc601819706a1265e303930686e328344db8371132d1f5e2dd86e10fad43568f582f49cb339647fec317063617ac8cc4f6b8c0e09625fbc9df17fd25369e3841e8fcb25347a14743834e3ada14dd3bd0535161e2c389ab21aa2912162d1b7058a48548b244ff8b5a1f9227dc4ff09f61d0a512c11b06ae28945fb95169da712b49b384ff1ff9253e090894e9d6f135c759c24517192fde29b8eb6971b06c47b580fa929f028c27f936c829f09140a78ed3129e2fdcb1792c6929f253c2e28fe4929f3b4c75980af0162052c0a78245233e2e344a78e46a58f052c5fb849918c13b4e8a284a11da6064c75980e900f201dc0a7849f048a0bdc41e8fe52316360c2c9838b05b53ace769929f029e3f948a2858f1d6633cc575913d260d3ace76991452a3e256c0768fe50b1e01e403b82450362133426b8193107a4b1c959843d1282568475952c783264b1c4745487871615bc08d8a249da73b4c590814f03621364a0f4ed3848a)) (q (ReplayFast.packedGroup 6 0xce41118f5328c64d542df82dd0866517461044038af60d1438d84d50f4e549435389ae876326e488d939c86bf26e44d5430dab424e241fb42c19b2a0ec4688429b868a4bbc16d426385f22ea413182c1002e0be45d482db0806444496c426399b217ac7e3418d9b5e284a04ec09d0076273ca4f80b701724f5410e818d02ae098c33e829b087e48b426f429ba43a0a6c19c84cf19a90a6e271817b0689098e10e84410c824baca94894c841736b468082811bb90276105844705d2472c2bd85750afa41440cf82df0c424a2c13195290eee516c39e925d052a0054593809d198a014c185945c84c71904105c2df04c6082c14d82e923950a6e21f86370c7219f4a2d829b24c601a45ea86f68417098c33e819f041612744c994d509be1514278814102a613e4aa7922d03c1082e17491cb04c60ba416f820b067219f4310883d053710fc1868fd7284d082e131819f05be139c2728157028a0564105833527d2503c128829a8417067c27284af09ce12340ab846f0cfa0b7c1a2921b0416083c186903f257254842838347137e222a186c265087d0a6e51284c31b85099620f8fd706bd098e0cf82e905be0a6c8e585750d0a1ddc39b916d0e721cf42be867d20a24a2ca2d82952a42497481c826304ca3314593429b8aea15f40cf82e925b21d242c8829b0672472c26a928b0f1648da14dc6850cfa15d421a87490b224b642be82e9239643940cf834505d20b7c945829b09c605140ac8d5920c60c348b888b100a50a6e264829b281d1d2625592d905d2179666c91ca8a0340fc3d984fd098d0a6eabd878b09c62424280931e848b0a6c621829b047e071c05880eb015e179482390f3177212a4915877b04c21ab481082dd228a06c4122426184c24eca2f2c29b015e03ac058823f00ea06c41a2917702ba43943c787930bca49dcade84a905aa591c32289351c9d179614d8075068a43940ae80af01d602c494890211bf21d2487280b1116a07e21d0c3071ab10a6e14d8335132e092c2f283a10f262e3403a803d0176462c04d8cd50362130c727429b8bca265c8a282dd064226cc0d8829a936710840d8803d01760de404c80fd1ea5265e4d9807513de0d122f2d0e500ea0d144fb89ef05fa0b7435385e5132d27de8a289ef9cda35624f6c421266526ce125833502ba234453649a7a9463d82468c0c92c65186646890031fd6395c7d18f1b0c324f624cbca531e8e00bc719498b849a29ca3dec23f03e605040a987bc92df28cc20a854a92ab0934066843701fd250e50e8375135d0d96573898b06c906960d28a3d06f6269a49ac06702f923a684484c926c5235e26494c0916b0964915475b836227923a4c07522ea2ee2353c5752941096603a81b12a3610f2122c8df20b906ee25f8fda828f32bc8c4413b8eb21d6c7c641319f0a1d5c7c340ed89da1d2402a407993de25bc0b4894280ef37242a3407581da052403b80ed043231ec05381c700ea480c97f8b0b10761a9a03bc0ed029201dc0768079015e02c4723952e80ef01dc0d8954c80f303b403c8955033a556c59c4079836201dc303872d1aa101de07681311c8e04c40ce813101da091403b807914ed04c607681310292051c12280ed0262057c1a081b1215e49248928258826304ec09880ed016251840dd815f107b40fc6ac41bb826201d409d920301d603b405780b1038e05fc0d8814902be518477983412c621abc915879d177206cc0dc949b1cbe51ac55b81bb288a3aa4a4696652b6a3d7a0ddd29104d24bac8104131826204ec07680af01620524a97413180ea04ec90180eb01da09140d88195033e1abc3ce8bb9036606e41a0815f03760be491781312b9640820ddc1b1234642fc2c88593177e429c23581bb1d011faea2194fa8f7b255c0f0413b827603b40d892fb26ca55ba0a3c671230504ee076813b028e1ef2309c217294e56122f2c9ff16d21cf43e387748a071a7c65c91ca89f717941ec446d8b1e42fa203caa104fa399a1fccf3b1eea09e47744351880e028c2819318850b38a44f683231439088e4da85f7136506ee30394a12b6a03f678482a11f1103b6076835101fa032c07481bb0cca517c2c89427134506ee1a880fd0326091407480cb01da069c03c8077036206ec9838825284e472a0ddc0cb1cb2099a07ec1bb09a603b41a8819d0326069c03c8077048a03f41118a1512ca4514a2f883d2c4a4e2c2c78591177e2ce42c092b3239a24d41fc91990236089c45a422381da091407e8351032601e44cb41bb83620d4430380ed034e01e40dd82170446032c074828528be255c2c7913d02e60962142c0cb018e06c4303828523523a3c6ee882926a10a160d893bc83770d440d381bb21ce03b40c98079048a562c8c5838b17ed06ee1a880ed0326069c03a84dd037601e4122846d0196255c14289f729623ff2236c9fd00ee23a4236826d207e165c2f58613098d11b64fe8075048a41fc27d811b11ae58b20ddc351034e01d40d8846d037605747b541bb86a201d40d3846d036206ec0658f6a83770d4407681bb28be164c8a2896500ea069c23681b1033a064c0df894b17ee184a0dfc60713f656d47a041bb86a206c43038ee681db0d440ce81a700f201dc03a8245084203b40dd8a1512ca451412a883d0b2606fc26984db06864e2c7ed894b222506fe1a880790376) (q (ReplayFast.packedGroup 6 0x7c410b806f29f21f5c3bd82050f8e1b8435e937314a50f4603a949b0dae0f421d0c54103e607d48ee857d03e206cc7a480f100ea1f1c03787790ef6570c39283a129360f4637086df09c60f4485a43a180de15043bd872503e647742be81f1036601d410b82052af60bac3708e5f14a6138a1b0c57d043300cc078855c80df07cc8ee857d0a8207d40f88219036a4d7403781b10c6e1a0c9c28403173210fc0b8406fa3ba15040f981f50afa07c40da935d03661f1c037901b0b6616fc17d89bf07420362037c54103e607d48ee8663270a50242be81f10f5206cc97581b526ba086424b8d130f8e16ec3b290850ff601bc370807528ea138c37f87a505d629041b08ea88f4b290446a8ba48cc74774220822383e647742be854103e206d410c821703ea10dcb0e84970f8e088c9ae901b0b66100a263c77d242a198c5ee91b6892f07cc8ee857d0a82187c81a81f083e7131c8ee84970c3e40d42be85410f4a4b7c0f947a5892e5874ae584c723ba1024b0e84970f8e150448487a50f3e1dda3d2c4c723ba125c30f903502ae15f42a080530376369c3d281f2942f06ec02944978f8e26cc50b90ab092d285e26387c70a82369c92b8da7098e47742be87c70a8207cc3eb9225036a258a4fbd17d075d26ce2a0877a921b3d6c4868c928f4b4afc3bd4773822643ca300cbd10ee5131e2a0814902ae131c300877b0dae138a300c14902ae131c5128d1323ba15f42a095b3142e180427186d71dba2f4439c915c8d7b1f1c2a081b109c61b5c76e8bd10ef616cc80d460182ae150482887c705da28cc3bd95290eee06c4975879f0e721804ad78d991481131e68991dd0afa1504ad98a1702a61f1c35e87a505da28cc3bd87772a06406c21b89570f3e28f42638053234e46fa3d2c6bd099e344c8ee857d0a8256cc50b815702a6052451290512b9227dc21b89570bd228e44d987a526e126ce51e84a911aa544c4d94a53a3ba15f42a092250fae131c51ecee1206d28e68ee857d0a8256cc4ab8437099e1f1c26084c3095228e43bd87790fae1b7c02990b507a248aa51cc5e92b964ba4a79908493ef57242a086bd0f52133c0a991dd0afa56cc0a484412a9e107c26183cd202e28e44e747a98f421ea4a94908529f11af668991dd0afa1504ad98a170362587451985e92b921af22f4c5e9263d1af60d88a33099e052451286bd11aa305235ec1b11466133c0a991dd0afa1504ad98149144a41443e3867d0c6e18e446c86bd11aa28f40f98219263227dc9344a3d836258ac6be80b722d2421c0b88bff224928ce8ee854105da10fc3bd4a2585de1504a56877a942f1f1c2a0848d092e4a8a4fec0811de527de251876520f21fec27149ef8fa6461a4e0c21d248126fe8d182f893771f142da87650c6e19ec5bb93ee9373203401b945293673ee47de8fbf15323eda4d7c0752be5265e8cf961480af07ac02b443da8fe10f24c9d2d914cd253634e810718e124d621a907c9213187c92248b5810203ea458c075010203fa44ec07509c518eea268b290c75222e0d888de907b1b84778480d80ea02023d8c5b511391e2e82480e08e9306c4a0b407f810201d403f46018b662dec30047298e521a1c30346fb88e22a7a1dfc2b5077d1a962ba947f267112ce39086a4800f1884a6f8011096639842df82dd071a06c40038ba30cb23b5c8a5945d255913e6961953d04dd13c65248917084e28fa21fc433000e2b5c61195af04f62b62003c00708671a0c86842638026005c03f4007a3c2001a06cc9c105f1027602c80d8800f098c04e9311000e16ec1758447087e1a14406872508661b84589916d0bde1372219c6430f4e30746ac4263813a001c17680b9040a4afc121931105d615ec2ba926103e251b410b8223235e098c5898d5886c3523455b42639d5e3562111d3110b76110432092eb210a511c3d8841e813b001c392809d0b760bb417582630dc21dc43b5876509ba088c33e863720f1098e003809d088e20342dd82eb25b21792111c1f51372088ca31409d800e0bb41b04007800e027413191a313dd098e003809d0866111c33e8685087e468c17c8ba92622098c42989bb213e498a131c2631ab110ce04e8007080702e42ba857d24c215ec989931103e248ac01e82f913de0b6c35987770955098e98891ad1fa22d620a3c77d083e085c107821d158e43e2003c09d000e051c33e868504c616fca6f800f183a311c1af4263813a098c0fa83b084c71e2c21f8007013a39b43d9840905f2051c342867d17524a1435782630b1e49e413482d5235a0a6c90e83b1a206082a1b0c57506bd051e223857b0aea13e40a3418d9e5a357c1408e7c828f001c04e857521ca07d473689b908060d046ef84f0800f0274219878b107a35642df8007028e07d4342842106424e741d887770e7a27fa0a3d4df00220b742df867d0d0a264c62392630f321c6c4148361028e0634a74888b09b906360c6939c828f1c6c3cc8749028e39ea003c67d0d0a0cf419f84e709ca22c48348007095a1e9c25d86fa916319f44c98c11111717bc910483da28a35623c5c575013a0d7a3a4c3451cf2138a1afc1f506bd13e62df901a8867027421983411bbe111c278c17f0aea135c35395b51f1638fc6ee8f831ebe32049704433888e15d421994ab0b7e3562219c575013a07d487289b90806) (ReplayFast.packedGroup 6 0xec62dd9342873f18842d9867b252e2d2456385e30e7a33849d143878e5a3bba123d3e1216e27820a5c2470c82348c0a5920f0105052e8728d23048e3444320838702964344816844723ad0e1e3e490e721520e7c816844722065584686414b848e19043e492eb070e0ec42df94df216a0cd40a543b1848e434432087c91a4634448bb83b0848f348c5a8921d2206486c691824701065584680471189321c42691c1b12815344632087c927c933ce78f8e08916b01d445a4cc5804600b4691442992e6241c214897490170c944054cbd997a3b042d18eac997b16942d88fec9973136c0414c7985f6280493544a5a56e13cc2cc93fd08d631e42524c97880a1a92111c6410882111c11180b89927190422084470446440a4dfc5e3137d321e06e891697cb2f9403f4c8180ba01fa638c03327a931be30f84f3197a533400c846b0f46164c3b78685254130ee02792c9251d2b9e2d9903d0bfe50a457349c3a9764af402c805b17711b5610b90352bd513e612b84f88a171b5483343fd8b662c9a18dd07f062227ca004c8670fb6013c1fe800907890b1635481ba8277087418d90c8826346dc90a950b058901ee05c897b00f503f6a7f813b026101ee01d80b703360ba417181eb03be07940ab850b00f64a642c0809b012a30ec63791a30c62164c0dd8f6d1d0203f44e182831b3d31be2858015217e311e2c7826a80f7077c0a481e5033600ec03d4a7994f23f347ef4a7994f23f6423b8fca94f340c42398fc88a1707940cd81df2aa6014c0a0815703d60b8c17482ef0076442c8d1877b14f2129c00d95d722d2026c3cd850b188e12fc9ac4c47a532284c7404a799516480453c926697d707ac3bd4ab59f361d547cb4741833600ec0a48a988317062c0cdc19b05d206cc3a0419b97d6066c55a4bbb820e26ee0ea898588fe46322f9c5bb137617ca3d5c19d1d6252ec273943f00b6016412189a48e8b437c0f58a328c7716cc573863a8cbf121c94e4417a92216d4354914886cf310c9b28a030f790ae606588b0845305241a0823d071206dc11484db087a0ae459c80d126ba460215cc4d90452136c03a84470f960ae40b88a832242478cb1342b9a24605b426d8229087a01d42238657047a1364a83826d0f961bc45dd92608453136426d8417047a0ae4114865f0a8a1d1c03a84d306ce003432392768cbf06dc29d922703da55541ef4229882e136426984db036e0e2411e865f0a8a1f0c39e82288cbf0ae426981b7047a0e24896865f00ea136c26c83670e8e00344c287fb195e0fbc25490452302106601e82fa882f08f49304367836e0e244f4944306ce1af423384690e8e46f48ed8597225a191a1b3c9e907123b942a284f306ce106c1ef912d10fa1654a1395ea87bf105c84684188573136426984db047a01d415c89e90fd627a40db81ef0d7a4c4423383d50e8e46f432391da8573136c03a958707be13640db8389047a0ae435781f103da408c0068545244e40a451742b9843a136426d81b7071208f403a81f103da408c67f87ab001a00cc2a286710e7a489c15c8cae87bf136489081b7047a0e2426994790e42136c1a3807502fe1c0c1ef92732b0e38e47bc8f590b5a120c01790d708ba3c9c4f48f7087bf1c9c26c9121047a1c5c39684db07be311c50a807517060e24ac3902d20de1d141094c4780ea05c4610d02d18233cec6b382771dd12fde7fa900308f6395a5eec07513f92ea603a83450716418c7e98d7a815302a47e2470d8b5a1b1a0adc70d02b52e8e30f95249137226c888495f80ea06c44af4b9f85a61be25bdc629278e088439f80ed25cd173634d85cc865f1eec197936e96ef1dc424d8b9f09564b6430d8ced25b92d6617d82f30076527c0f5807525111eae98887ab01712ca6a9d9352964f18746374ac78d0216cc109854928921812550c9fd0bc6410254cc0750332063ca5b4a778b7254e2246c48d223d29ce303914b02e129b601a819d1a55294e02e8a39806601fa519c1991d65289637a8960937f1cb48aa40078022001c41449b389e62502484c5b92abd028e0518b3e8fdf2a2cab147338e660dcc88047d78b6a1c8424d840314c51ea64b180190f451e963e286888ef349b48c846ed80de139a369c64b0fdd1b2e0378a188bd3055c27345418f22574a201c76d0ece15a49f743d1a7924da21aec1b1229607ce041817083670674040406f8f8e01bc0d981f307a21c8436986cb14cd07ce03785410ef606cc541835d080602040f985e9243a0d122f4c1b300de1f1c0b89195222a1a2a0f9c6e10366100c271961d03e641fc2f493f3298107ce37091dd0366100c27185410afa07cc0d886bd06ba1f1c170820528ea0b62201d1dd0afa07cc2019057036606c40f985412c0607d2201c1b3036213443e386b927c6277c201435d836619648ee806f03e615f43e3854103ea07c4912821706ba46ba35ec013002e4c4cb2446638b6e452a0d9c1f30a8206cc0fa449787660ed42c786ec8807286c48b8a43131e292a0d9c1b300de15043eb41b3a3ba06cc21b81f3040a15043e3806f0ef253e492b857d03e2085c20f95c3163600f42c0935d07a21b7c85a8bd50bc235621e8c06f13650e862db95388367477422081f323ba15f42a081f103661f1c03787790ef6570c0fa80f11e920e841e8957b23ba15040f980750afa)))) (q (q (ReplayFast.packedGroup 6 0xb741758f3105621d5c06095af000e2fcc1748285189a0e0c3818245074e0aac6f543a7a0520a8478843839cde3e82142c2dd05d63cc41588757018256bc0038bf305d20a146ba8adf15820e0c12287031cdd0e0e81482a11aa50d4e15082ab1e1e40a46f2428585ba3c940e580c10aea0ac416e82eb1e622fcc24185a70eae32ac73787030d36072c2878f29090e0a12158c2dd1e45072e16e82eb1e62001c3bd81cb156a29320e5c00705d61dec16e8f3103963ecc3ab8a4c83970b741758f31000e1dec1a940c185d60b745f982b1000e1dec7988383064203048a28f311f3e0d4c7c740c18b4e072c7d880c11f31072e241802f0b4e0eb443088c1074e3e4c55a81ca874f120c01785a7075a218446087570182072c7d443839f363ecc1a9c75914990ac616e800705620d4ca688fa286a70b741758f31056253447c787571f3a3e843368007149a292493687a485632fcc16e82eb1e6241ec42d88830906001c55c802f0562042434d8e9b231a540427f835302fe071c381874b1f3629fc25784e521ca2da21a9cf310d36120c01784ff0eae3c8a158c2dd05d63cc45f98483005e001c15884871f5a3ebc7ca8fa70eae19b427f858b14210ac616e82eb1e6229545f941cb8cda0e9a049c487250e006404940c18eae39bc01784832ace2184460870d0b16420c3db86970d320a8443288070396229c42481d504be599429780c10cda19ac62592d4818313bc9dd949506f9023e87a92d7045620b499281ad259a1a740838483005e03041a986110b1a012c3fe85cb2781012e025808f0fb10306374838302c6041c0178843108a210441c88e704121e345ae93f10182172c334860d056219423b0c1ad0ec223ec47988f912e2012c1044d51895e12ec9478fa49a8720b499243a7874e284216bc48305ad34e636388dd105a0dbc9924af795ee1372681cf9b03a237b2665d3ad129a00846b2433d83a6075419e8dfd1c0237fc6658de294c3042453048ed8d3a466a19ec027004200bc684428589ce0cf419b82848483004486341ed848207b23fec7fd11da4fc2560cd03055635da494c5a70b5a3f8230dc1d1004e041c34e83491a8604da16bc5ad020e1a749824197a80624a2003c665228a468c0038bf3032e34040e88d62832f001c16e82eb05d25592003c0070b7e0ba40cb843f23460b5c121806f03da190432192d909561f4430d8ac10e3645540c442d785d2468c0cb843f228a0b7417582d7205a512a16bc00705d2468c2df94df00220b5caad8197087e451416e82eb12fa561ca2542d78c3e2ebc07a8642832f468c003806d05d2310a003d1a300da16fc0038d39288e190497590d129be003c16b9365239a065c135939c9a7306c416bc007234616fc16e82d72206373c6e38d391b9513fe27f95f69a2355dc48547a989e653343d44ce58b4234425f9c2e917e633947204d39869234e216bd15125b20b5a69cc91113fe0cf4aba4d118eb211f46554ce5a3460ba40038e331c5a0a7c6d24ce18362245a662c5a70d8e45ec87e407f80be01fa5f9c2e917e638ca655c6c722f6238a5f9d14505d60ba472182ab17e60b747178da51c6a1a74655803d218242fc71f858f198a56bc68e4cc581322d14012827b2c9e38ac71e82b520c62ee405d4bf385d238cc1508e2c978f35fc1508d569753279403789aa83fb0c2c89241d983fa22bc40881d89703331471080211a7103963db80e496a30ce43ff4b499ac23cd479b8f412b2a339256ac597072a09b2519c4e709c6439c83f88d4940b09dc715448f814e01b4210933a877342b48539247091200e40788409060640d46348b3923a601f45f9844684b7096c24783b90022004c96849fd813e553c1fa48f1879216244784115822a50fa3b9c5430a7653022a3c7730a9e151c27387c32c511dce24d8a050eda1d9c9968054822b04543b9930e93c707a40dd8bb885730ae48cc474583361d124e7c19b146527060cd89ce906b066c41a44a78336129a086c19b0219161e3e38586934b00e490b499b8f42270215bc2b72131235e068954091a34dec07bc1b101ed1f2613685970b1e3a5c13340b3807602cc389c1e503362692366cbc72a11010e022804289fb13f48bc46738e424de20b0c23f02c107ee2f081fa8b0f1ceca5f44c58d2210fc345442391ee0a4a1f8c291052a4a4c47b43b18cae0a6e0d89586852f0fdc90683f084cb235c8654007800e537a0adc42313c503de320815b049a0a5c06583b100ea1f1c04082b901ee15d4a3681f78e7a1dda0adc0750102131432086730d9a1c4c14b936503ee032c0ad807517024f0cae59343056e10841c68265263a4aac81f86ff28021e548dd89ff0b0d09961c68cad04ca500416a829b13f91c4e4cd82968d9b0a5c931956d0ce71314320829702b60ec407980f111a24bac3399263087919ce8d1946d0e7a03cc0658075056e09b4859871328aa13945d489c6898b056c32088b528da203492491a32686163c2d9927d1ab2500413642978c8201d404082970c420a4c00a867326864bac2df826f1ab10b0eaf484e2852f188414980a12802481a0adc0750c4208fc32092970586214c14b8293240e509c9ad805300220054a21910f093a3fc416784c502b50b0e36680cb0c8208fc1d88621251654a4a368ad505851b3603a8641252e01bc2a1932d0d99) (ReplayFast.packedGroup 6 0x7740978fe9012612ec0e48fef07b6037477b80ad009a1f82097c99d030206b467c8bf703ba11ec7ff8ca9194e07440108107009e30ec3f387dd0fc612bc4188869100607249669325264e04bc7f784b702d20d2c20081830fd90776a71808d13663faa0e4c46f17ee33e42ba81c91fd23ffc60381d1004240740ee824509c205fca74812f26d2200422187db275107767ff857503923fa42e78c0706721cac38d8caf00ee1ea43f58619056e073613d8ef6839312ec57b41ad8302074408384832319060634e8021020e384c702848319ca46341d68353039a216c3a988fb1a85024e25d809282c7012c155804b011e001c1759145133a03045f9808902c6120c6e841638eae1a740108d391299023e00382eb1f1a0bac047804b17e6058c0e381d1017237820b1cbf30182041c8a282eb1ec6022401090d910ca201c097817f2ac2023e8a28181000e0bac0b1899d00962fcc06082e9217e16442c9808e8303001c175816300962fcc06081072b5e0b74174899d1ec626ec0c08f86811f041c7b18c2f13763e1c0d681c7231a11bc4a589e31ece023a0d6c285011d06066178c4326ca03ec1228575067e25bc4ff416383624e3a047c2a11e19012e1758f57228a2fcc060808900963d1c241808e8097451402580890182001c5f98fe1119e3f842418c89191624a434e8021020e41ec93d918d10b6060c0c0950109fe20b43d787612649012e00381631bfe00f4827800702c637fc6448c8b01821a745f980890042041c7f08929090607247f38cab11c643d496b95010f5e216c0e3818303021c144168285264a1a8478b81ad0096425430a85cb0d7507260038163218237fa0b1d14517e6058c2418f4682c703045f980891e8e023e0b18c7d011d058e34e80212c9e4b5ca80808f02fe1c0c64186b70cbe31fa047c5a70d3a008427f907b2a021d443a6885b011e2172044cbf30182041cad7800705d60c848a283550562361c5748ae5125235fc24181dd050e02246838285038e4632044c483005e1a740838cc521fa49ec8c687510e9a216c430822b039220b446092cd264a2acc0b1920b0dd2210c4228841107208243c683050112183412e41ddab5e45141588d7f06aa0bac6c38bf3005e030434e964f0906001c4948ae515d2041c1908d550c2241ec93d918d10b62184115882d0b1a230496693250d8e058c1a7834d0ea20dac15181dc86d71bac409880f107222ec2ea8304867b06c4303824485630d545f980c12b5e0bac158833d0542357219ed1450d3a1d5c5e3802f09061c34470886321f50ac61aa914517e6030408395af05d60ba419e836b0eae0df49d682b086fb071c1428d1e86d7363c6ce85a913750cf61aa95af05d60cf41b582ab1a2d0dae1aa82dd039640a414281b12886237a19ec355228a0304ad78bf305d60ba434e85a70eae0dac46e86c708de120c6908c0706fa0cf40e590bf205240ec2c88f6713c50dae1aa9145018256bc5f9882d264a0d1c0e5836b06fb0aac684436b8eae0dbc9d64355a28a0304ad7800717e60bac6d08d851b1a0dac6ad835521e90dae17580072b5e36845f991451b1a120c060869d1b0a0d249928831105a201446e889f06f61c321aac1c703a20a1468a4353805e120c27f433d850a2f1a158c7570b4e0304ad78bf31b1612046654285807a436a0e5cd1b217d0306ad782dd0396001c6b980c121822b020e5c2850396030416e91451f1e1cb430381b106a50a165f982dd05d63cc40e580c106420a141588909186e30e424180210b4e0eb442d87db0be23e4402783c3251a19342c485d72a024c0427f42b197e60b741758f31090600840e585a7075a216c14287db01821d5c27f858905624a3415590c11bcd0ac648480c0850b030448482dd05d63cc45f9802103960a143ab82dd05d63cc45f9848309fe162c73787030396169c1d6885f11960304303828b8cce18d2142c285038e155c16e82eb1e622fcc24180210396169c1d688611182216c44187db018217c40038321186e3e44027828b1f2a04242188d4b0b9a12c4274874b156a1d443a6854b25aa15d42e98f9307fe0f12145c2dd05d63cc45f98483074a56bc003828b067a3e5c2438a40851743040604285895e2fcc01081cb018217c416e82eb1e620c8414582dd05d63cc45f984830396169cb32817f00420eb4432880720ee030400382e90e5a43047ca8285090e138a145c5a7090646340829665075a2194403907710921d5c73784ff0dce0a2c34c889311222104472870f0f760a841aa837c850b3cc43bd81f5050a3e5c1558de8850b1d544e241cb818217c416e82eb1e6256bc0038bf305d20c847cd8d77189e3144010914512121cb47d18fa50b5a120c1d6804f10b61f6c15883c7095e0a1401e8d0303961dec7d981f50eb22712158c4830b12175c2e9950109fe1ebc3a792d4850b431c06041cb890600842d683ad10ca201c7cd9077231a59947d7810302fe121c233846909c2105490993f50af208140d8921b06d5030616e82eb2b5e001c5f980c103960a147da8d7729a23e8c79885a10906238c42d888310ca201c43088c105623ebc3ed80210aea121c6a88383020611a434a950109fe1c0c3a584e10a9e05fc4b34383a31a450c0e3817f00ee1cac27042b18042042421890771a9613a40e3874b0aea152a142c1cb29a2)) (q (ReplayFast.packedGroup 6 0x4c5c8b3833b00ea0bfc3e5834b069a562417286710e5e17f4ac090c722921e9c007871d28e50d3698b834b1cda1b6436b82ff0f960e54390899322ce0bfc98b834b1cda1c843e583950db245241888a668697012c37a833b05fe1f2c8b382d1072a4c5c173814d02920b8c397916f22e217f4ac089cf18aa45243d393190c52256a17fd317067601d417f805d0696178c50a834d25ca0bea1a6c6d90c050d2e02586f5067642e498b82ff00ba01d451c8a9b2b1231e436c871f0c7a1a7a17fc6f524760cec0af82ff217224bc1eb43059ea60a0c6b142ffa62e057c2f1872114ee3b6473689cf0d3d0be65028d1c85eb3a3c1538f8885bb53bc34f42d780961c1a0b3c79902cd0a6e14d89e4822b012c08a42b7809633b49bb42b1ab4210f2157c54d0a9508be0258cae845b08b4117895d00ea2452150c04b047a2c3a14fc62f299d0a26083898484f31dac3b68d6f1ad6358c13c8d1d0512359448182a71a620b944dd81071abd0a266b1876b1ade1b8415392991a6109e66b1876b1ade0bbc1538d3084eb012c47a840504ba10f472a8b65098215ec98c425d880a4c6a03fc211010205cc7734039807201fa0b9c2112b5e084401b817304ba020403a826312b10976108808102e6498c03a844102e608441fc808124c601d427841738096084404081a3006e09542c8819302e6537c03a8b1b1345089e26d84d70dc5087e0258b1a8423356410f8211050609dc775421f9ab2351c6b682790423001c6cf420981ee02e20fdc2f9000e0bd20f9d2732c8e0f7a0eec65724e651c20e6c5171af9072e2db93b483931b6ca49419ba206060e03a896882e7012c21141458cae07ecae0412383a6201c3f8913f00e604ca08bcc5f2c49031e0c180c7019600f40648c4704a9031e0c1803d28c2060c003803d12ae05cc06380e900ea045c2e285b90246367c5198145044d048e03a95472a21045e85f8182818f060c06680c708da520a063c183228a032c063821d041e03240c1803d05ca2c1414780070736255c091811702060334075894b0336275c1478a0b05123bf477f8f0b1c5a0dbc2d4918c833712b4025918b0a72150c85e8a130f0d060e06580c70362066c8468f672b1a072402581828393066c06580c901d2031c0d6d33d1ab1066e074951d0336509414080cb035a23fc56680eb041e0ae42ca94f50336509406680c701b63a4473b866d085e0fd474341ad81d235640cdc04b01d2547407580cd0196031c1078217036247c442c91ef033609cc51b419b809639541fa948b03071c1c54241818e92111a0b4cc7717b5058e0c281d30265012e0258bff000e4bfa025c04b228a4e5a025cad702c62684603816315ae012c13a8b7c82c7058c1c4838d18062f7c903929b18520aac58a416382c6066c97f8c2318062d140038bff043e084450a8ad90352061449f839102d22b5c1578c0307120a7c3bf895282d30e241c683691279058e0cd92ff000e2d146018bff02c62fec9528b0b05ca30648408c2e82c7300c56b838907160d2417f89dc827f06c40f941378aea126c54186a5081604dc26e84df236e1c8438f8725135e05c4959858f0b2a50cc34541378d4a102c64b8575093612ec26184c1079604dc286813f274a1c840b194070ff6111c3b38545130e16ec8e9416389361e7c50c932e827f126c2ba8c9709761a9420584c1026e14342068a8300ea111c5c9879f258a4cbc3b8813f02e24bfc4848c74827f26e497f413795d64cc2097c5e31d3103068a486590df246ca048c4bb25ed023e3df8c64811306149c1404d820e3cba003d145000e012e047804b17e6022401080c1090616b498a4007809a43040038fd4809b0304047869d00962fcc0448021025e01342d3875701220d4c1508137129a071c1428efe826f04dc0488bf3011e030434e804b009a1d5c1a98efe826f2fcc047847b08de024404480c10d3a012c0268757026e0d4c603812f05ba0ba41429029039642fc11f81b72076582c2c79261019609ec5dc89e320c63bd209bc1370096023c026875701821a741a98bf2826f3d7c048cb21025d0136097803d209e04bc01e808f0182001c5f982eb133a02440268087026e4c9441888051676227a09bc0c1011e1a740258bf306a60dcc87a404d811e2fcc241804b011200840608107000e024c09b804d027e20b4966932505fa0d240b183470395058e78e903f1db504fe42d907a826f041c3ec87e31002237441782d68127013c84d4091800e0bac4ce812f0182023c5f982e91ffe05a49928831026e2fdc0488bf3011200840608107000e1f9c026804f1dee583c7f4409185d20bac0038bf7011e2fcc67c846f018205a4992883110de0224043813f03c602447f485cf264e206c30583e1256e3faa048c00705ba024c25d8feb203a02441b18162826f2fcc04780c1025e05a4992882d000e0bac4ce804b026e02220b4c04b0182001c1a3834902c7072c78d41378d3a0084083880111ba04dc1bd86c6825f0304047869d00962fcc0448021020e001c1759145133a058c0c081d1035a3ffc097861b026e3c6c40087db02d23fa402785cf264e2c7c2c683fb07c241847f5416997e6012c0e880890042030404788ed05fa001c81f81cc825f001c0b18bf32b5e0304044804b011e4514175899d035a06040e88021020e0b741748cf917ee) (q (ReplayFast.packedGroup 6 0x135c26d84d1029215ec1b0905b20da0a3c0b7879d0ade461cabc925c851f1104aac8659078e01bc14791870cba452c95a81b721d647fc02a428f80de18541c8416d82920cbc2ba81f509ae480c0b681b5036e08541978575029208f403a821f26ba0a3c01e913300ea10fc81043919eba29020b6c50d065e15d41b08149047a01d4220857b00de12c41ee856f00a605c40b6926107211436197857502922f8a1e3c3c70ba6103c22086590a190d86197857b0aea052426884d7047a01d40dc942d0a6a0d840ca83dd074e151435e85708a8b141c20489c886c30cbc0a48575285a14d426b823d037215ec26884db00de01d41b093132a0e15c42848507130639549ea83d7086a00f417b87b11de514d63cd88f51735102ea0c8a40865f0cbc26d8607065e052426884d700de08f40e38075081614d40dc9127285a56c43c7850913d2190446f931325ee4172205c32f0292134426d84d708162a0ca7e8a491482292c2fb941888170cbc0a484d109ae01bc0e3817f081627a423384650026494c1da905d2b7e525ca10440b865e052426b806f0816237c7bf934d279d102e197806f0c810cbe0a484d109b6135c0378c8f065e1a34255840a8a1b53c4a0984668817478c23293bf279d0cbe5588c8f249e052426884db09ae01bc03a85f1275e0cec95a84651296297c48c8a57143a1b9c11b832e82d7135c11e84d1081613fc2c783b309b601bc2ed816b0aee18340a4894b0ea5102e0b584d10a6a01bc2bb84db036e160402f840b02be185a205c23d02d615dc268806f0a6a06dc2ba91b7072a176430981e3042e25f432089a2872b1c541e98395036e43b20b5c4d1047a1b540b58217081a1c520b5c4d10daa09742bd814909ae01bc11e854500a6143420a816b081615c428392610b01151636a857b09a201bc0db81b90a8a0f4c87683948a8b1b542bd84d100de06dc0dc85810816052411e84d7001e0ed41e384db0af215143ab45798daa102c2bd84d100de06dc0dc858100be136c2c990eb02be15e236ac4d109ae08f436a876111d256c41da83b3042e06d40dc800f0b220fdcaf546d58292134411e80750ea2064c02f92b325e6165436a81ef0f1b00cc10f4761832a08f42bf87930292136c26b806f0ec21054031878d20aa40d42cc8b8f0efd1e3626b876100c6134411e81950292136c03783d30b2e176c3bfd22f03f51d8626883d507b2165436a84db09ae01bc26883d90bb6165c1ea8195047a15fc3c7814900a6104c5cd84650eaf24943a9c4d714811d4611e857f0f1e052426884d7035219c489b816d278e318463385950b2e57ac0dd8509214d0e461c890ed13591d3e3ea93e28e9b00cc0f1838c8e931f44345471d881a017c1504715882a0f52387ca1505ed1c3607d81b10c82031e06380fe8e0f01bc26f411b847e2c94b1a81fb0236006a37bc37513311bae3198cce8c5b095c4d6859b220a18b236cd4cb0db238ec2398e428dd33b0c0e98e228cc3198482d46d9a99611d42408f808773104c258404b80960ee2252c04b094907f602581fc87e3012c1f845478096151a19ec04b06791b1e0258dc0858b012c16246bb80962dea357c04b18dd1ab602594068a17012c28546a180962cfa34cc04b0f5518ee025863a8be7012c2f9436780960d9a34bc04b13851a560258ae68cf3012c54c40578096015a051c04b014519ce02588f68807012c201421980960862335c04b16ed19a602587d68ccf012c563465f809633b21b0c04b06c1197602587ee898f012c2634651809628f2326c04b0f7912ce02584b289f7012c27d4501809614020a3c04b028d091602582448377012c0dd40ed809603b231ec04b2581186e0258cfe8c33012c851461780963a1230ac04b24710c7e025831e8c23012c735460d809653da304c04b201d17e602595708baf012cac141e1809607822eac04b2a2d13f602584fc8ba7012ca3b45cd809639922e5c04b0ce51716025952c8b1b012c5dc400b8096002a2c5c04b2949162602591f08b03012c60645798096441a2b8c04b22f115a6025901e8ac3012c4b1411b8096046a0b0c04b02c1157e0258fda8abb012c7284221809608822a8c04b1fe1153e02590128a9b012c9c6454b809628822a4c04b20f115160258f688a73012c89a450d80962d9227fc04b225913be025918a89db012c92544e9809642ea260c04b21e512de0258c548963012c59c447b80961bda236c04b213d110e02591248863012c589442f80962e62215c04b1515108e0258aa2882b012c43e44018096211a1ffc04b0ff50fd602587a687c3012c3d143df80961e521eec04b0d5d0f6e02586ac87af012c33c43c7809618221e2c04b0bf10e9e0258580874b012c2b8439b809615a21cac04b0ac10e46025855e871b012c2ae438b80964fb21c4c04b118d0e0e025855086fb012c2a443738096185a1b5c04b09d90d8e025842a86ab012c1ee42c780960b1a112c04b0449086e025821a8427012c109405580960152029c04b00a500d601a9348869f012c84e407980f2292450d89eb101625a21a6c04b142d0d2e02587c50e7615221a1c72d027d0cee95a8a628453026403a80b9067608a438f87150db219746be433b80ea026405b8033262202e4902823d2a0e176c19d902904da34b219dc72114c6166481d8bbe85ff0d0c02586f5072a) (ReplayFast.packedGroup 6 0x4514110c2a91739044660483a501be009c61885570aa64b2c249825304420444548843d035e08848a284952b72221c452825f09320f5224ac4cd099632dc0f08bcf092a339c2db85e311b21cfc2ff84992606142224ac557251e020457d411189920442110c5572242491c9a68ce704422bea129c8731282094c24a82a317e11256264934c892745144368889114e56e412f809e88c32a3422b8a94881f103c54443a581be30c401383a51811103e2aa85570aa62a4422b8a9687d7121c2ba8a88874b15649948877114e097c44495b90aa60e9467182a921ee2eb206fc3eb181230c4013802b2b4e120c60d80df168d07862ac855720e1037e06f846f081e4abc25f802703c234ac02082a916fd103e2ba843d023215d42aa8553029a553c25b84f7152d078608c857503c210f40a9954e81bf037c60f409f8552027a1f5c46f2532037c013836107ab0aa45d64221a51e32da06fc46f186211f4240802718124a6482882a91679009e00f8c3101be32a4013846f044233c4240905116d9088600f9299176e44844ec83eb19ed009e00f822119ee037c6548c3107aa33c4828914516da2edc01381d3040e33a4244924707d70a0458143d58aa60e962ba849914b5088600f80df1952412c2db8b6d26fa009c67881d3003e412c5b68c312c9a33a4103d34f2b71037e61885ad003e081c660822119d212ec12d8cd309d2037c237847d16da447c67884930b2e4abc27b819909fd096e25d840507aa2aac4a7857d0829088600f8207198230c42d6847709d256e46698889192e21849708cf0840f007c0158c310b5a15642aa85570aa6081c35b8cd319d2015c67892e108fa216c43087db114e028c1e18527160601240e9880d25ca2db204fcb9d175a096c5d340578aaa154c2798575152d00a624e83a50c121fcc25e84f500a9007e0148c09186216b400f820700ae2c5a00fc01f198e30c402b8b2b005232541108b5b013e33341b0c5530aea291a04fc5550aa64b8423e885b10c21f6c44188a72b72149c66481c7013e32c40518a6d15e9027e04f847d25c2216c44195b919921d2c25591408443007c6098c310052015c00f8b170442168406f8c088443103c1b0822107d610cc6684221890612046528ca10b661a0c34a863b0e2e4baca23822087d70fac2d684e887d7023465286830ab2155443f915d0e96182c54283eb0e0656a443b440f965a331c64c85ad01bf120c2744029803e015c61885bd01be103c2308cc719ba00a49d78cda88c3037c2198c24881f2cb41b0c4331669037e1dd8b4700ae007c8f1846f228a16f47f285550aa64dfc5ab80df05022e744108bac81bf15542a98af510422bfa014c5550aa6037c43b8889114e00a45af84812b3900a6413849508de56e466b401f982e187c02b8c3122ba007c2df85bd263a00a204fc5550aa64b8423e930880532c5c6128b7f1812303c01483f70d6e11bc23e8c1b0d5e307a00fc61f22ba18fc3218b17184a027c56d801f181245141b0401f803e06c42aa85570aa6440c35b806f183629a4532845708c2103a04fc1b10d0a19f430f85570aa6027c5d7933f0e7610d42a48a6489d3037c4389210881f19f434284fc84bb12ec12e43f7abee0f1e84583c08447088c56782831765088e13f827d1601015e60b805707ee187c31f85bf214a088c07883c686c30a045bf4057a70a3024609822309d230c41b083f70c821d2c02b846f17c22c1c43b8889114e56e42078c1b090e307a02bc0eb01e6156402b8881086e293a02bc07508fa143402b8c1e8a1b120c5a344e986c22fbc63e829923462e82207c5550aa61492201c47d09062d9a111c3f70446305a1fbcc1703621a0c61283f723462dfa1fbc2812c062b6a1b0c361182e03dc3c2868320520f1e56d8b7f050230921b0cc1701ee088a197c0371901028e2ac85572b1d027e04f80a2856347fc3598054851f55e495a8a630b6a179c2014147a63e051a0f6c64d03d908462a6896081fb08fc03a8081051e0ac419780b1015e0d84860883b234642fc82382110b1e0ae407584e90b1a14e407e8979065a289a1b0c32f015e02c403a808106420a3c11f8c051542410415c90470982287cb1582fa865f01d4040836685630c84885429380ea020411f870c851f0c84885820180ea27820dfc0750362279c03a81b1065a0c8c4a441b78a6e0ac20cac1b314e505b61ec8413071105ae60e8200829f08f403a806f09ae13440a4816b065e10842ba857b06c20f1c0b68435032a2a0c1da83b32b6200442c881b707ee1df436c814e832b1d3c0a4832f0aea07d4197823d032a05bc1d3935d02bd0656197816d086a01d426d84d10af60d8411e84d7078e05242ba8293299a3aa4ac981bf065e05b421a807509b613440b5857b06c20a3c11e84d7078e05242ba8293299a3aa4ac9840f00de10840ca879d029d0a4e197816d086a01d426d84d102d615ec1b0828f262201bc320823d029215d4914935d0a1a163c2ca859707ee0a4c29a837d0c5a084229ac06f24c243b2286c075065e136c268857b06c208f40a4857509ae0f1c2868ea92b261d4a286d0a71a9a1732147c0d70efa250485385cd0cc235320b6c075065e11040b686590a1a0d842bd85750292134426d84d7047a416c836828f02de1e7429a946d03e914d603a850d065e11040b68659047a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c24585550aa61c84259825d0e96028c2d495a3013e00ac02740a3803e2db41778bb6813f33d400f83ab003a027c5ce82ef16b5027e12985590aa6026c5238a3f086e02d2027ca41003e1ae43c48781090a223c475870b1495001600f848b0ab2155401795670752160c2d4847f07c6001412e825319a61294678400584a60014668404984a615642ab80a30786012451c8ada8097094c2a987db10b633d48629567159e2cf40868a6d01ce077c523824306a900162528cee8003094c000803f273e007a000c0050002013c5a9400180960014acd888d110a201c43481e1178a15642ab8275194a027c2e7817f00020f2204fc559194a4c9c0408aec80970014237804f009611d4650809f187a04445c8801f18e60a9c3358ca882230b9400f409f800a094c237804f009611d46508c7302121a8c03e888d110a20cc43482cd068e0d245f4946d1952027c03a9029054e2e4204fcc990aea094c00f8557013e2bb49478ca50e424e9204fc0f10d2d013e0028c9904a6027c03e888510d207845e2804f05662bb2027c01f0ab2155c027928f079232942e48a1e813f007c1738c3c8097094c00f86c516a50016002847108f2012c03e888510d2027a025cb4704a6007c181811100950c0e00f82e71891012e1738c44800b001442d87db1106566c04f40058aaa155c025844f089a00142c283ac80972214434804b013f0f040f08253003e027c1818721194620345a084a30d310c0e1298b6b19ba2f5c159c0f125f1027e0f080a315a6027c13acca3003d012e442886903c2028c00f804b04ea2c046518ad284eb012c442886903c2007c13a8bcd1946337213ac02f0096221443481e104a609d45298bd684eb07841298a5304ba43ec5ec425d84ba007a138c5b50e42455a12ec7210d0617cc31d425b88f2566a129ca8f182e156451f84370aaa291458b90dd220508863b8849b0d0219ec3908614840f16d4343821b026f0df430240df83a626aa04fc3c101462c0203ec6a3021e115202bca83003d012e1e3918e804f04dc00fc027003e2c5a015c1c70a55007e02b802b00ae467c9dc9203228a1224025801f19ce0a045d3401f803e01f45978cee803f007c5db828119ed01f65e48c308097015c60b920309124ee403e801f186215542a9804b15962db45b18b6701e256e43aa881f110e037c5ad404b80ae305c90193b9013e03c40258057240612248a293b9003e30c42aa8553174e2edc5d695b90eaa207c4438b9d01bf229418181c70a51012e60b80f100ae480c24493b9003e30c406f8ce90096338a06fc02d0aaa081c53081c702fe4af2025cc1700ae480c24491a50b224ee48cf801f1862207c5e4804b1991027e02b801f186220745818bc915fd01f68288057804e007c61880df00ae01f404f8b2319523284240827116a5027e03e805701be009c00f8c3108fa100c6788b3300f62eb41538c8280fb01f412d80250442037c12d807d004a094c02b825d0076007c678809f27aa3332110cc310b5a0ebc43088a7003e15542a982210a4a1d64645425d81be096c03e8025186209d41b1836111060accadc801f186209741108c2a84bb305c00f8cf119c6027c12e8ccc86c7096c03e8025186216b47fb42b3803e30c465d8221198109d600f8c3116ce08845b6425b80ae037c013801f186215542a98b23195232843aa825b114609d212dc027164630c400f8ca901be32843aa80570aaa154c12d8275a61a14a212dc01f1952009c59180571152238412d827180f60aca12dcc31110656e464e87db182e007c65480df1942207c64a807d16a6096c12e8c9084b715642ab804f11e101f602b80df004e007c618807d164632a46508aed04b6207c6388c9484b701f457680df1942009c5918057186212042398b5304e2327203ec05701be30c412d807d08fa11dc2018aff19c609c69728a6d04bf016c02c871280fb096c02b80df003e01f46788aff04be2d9c03d8bad0062027c666809b2c0e077c0f2814106c5097e00f80df19e2015c017809f18e2333203ec25b003e30c412f802f04422c0c00f8c31005e088402b807d19ee294c5ec95af18da09c450a8bb680fb00cc618802f0442007c1fb8cc100be01f40bf819303460e9c00d810324f5097e02b825b04ea097c03d8b4684bf007c6188bb7167a2b3c12f92e525f2228c02f8b730fb607845cb4275982e007c618803104422db441a8b0284b730c402b80df004e007c59b8b33159211f45e4825f04a6228c01780310fb62c34ac48b1103c21fda02bc27500ae096c60b427581be09d460442b385662e4213acc31074a09d423e8c1e84eb009460b8c3104a6027c07980eb0442333413a8cbb0146422cafb42218b5a08821d2c01f18550d86051908b20f5096e0788ada84a730c42d68027003e2cdc599822193ee097a088c03b03d6127433c811481bf0d8460b409fab4621c487d4057804e2c5a015c46f2405009e013801f19be0aac63e40279862009c04f802b2b4e306c618802701be027c01585a7075e0aa443088a704be216c3ed811104b6015c65d8bad0146078457f832f17a5044601585a7075e2184453825f09d2154c1f58ccc813f009c1d28c09228a044404f822107aa037c013801f1862155c2a9875505520a8c5bc894108c2161c207409fa28a1124287809e822330241d280270222) (ReplayFast.packedGroup 6 0x5c427086370c721da446c811f00aa196447f411181e202d40378111010207843e2822303ea0bec2a193af218e16e40b98171001e18dc33d90e9069d088e3e2806f02ae25ec82582f302e2178c0b9867b06d645b20f0c0b521a207844bd869e83c34f4c890877b0a7607eca6093ce82230524b1f8a1505f503c606591a10222055c0a482df01e210fc0f083870cf626fc88e8daa83c3044407880cb087e0b7c00380b515de07849d393f883c3032c037902c82e7315c2734111800e02d434f8111016a07d400380cb0ed210fc31b866719d64e9c81d8291239504460fd80b503ea1dcc00380cb00de1d2c0e380f1087e40b40f040f1816a0366003869e816b03c406c800f007e00ec01e81fb05f602d4088877b0ee6032c8d0894b0a1e4f4c190806f02e5086e1908173a05a23ba088d2eb070e09b403f40b581e20364009803b03f645ac01e82fb001e032c3e29369087e18dc3338691274e195405a40d981e2032c088817303f603640f4821b0446234400f8fd10c36165c95a8253a0c601fa111c7c5019649b42a08c530ef20dac16383f11fa1086e0b981fb0222001c07880cb04364dec81040d982e607ec088800701e2032c3bd80d904372344ae58fd081b31f1498980d883c33a2471c8b6f1ef105ce08880f1019646840f5814102ae2fac0a493d5249a0d1468987c328ea057e4868a40822303c4065806f022201ec0f5814102ae0524179916b1dba139a088c0f1019607ec17d91a30ef649b481481e303d2489c08885d520b61b1c3e287c308864fd40b9411185f6468c3bd80cb043a186a078c0cb01e2085c107821d0222057c0f0861b03e1078604a81eb164a540c03091fa82bf04440788095041e085c065815f03d6050416f95532a06553c18f415f86720cdc08880f1012a083c10b806f03f607c4168853b0a86006c03193ca822303c410e820f042e01bc019803b007a057c73681f116a252ca078c11101e200ec20c40f181e20444037922b034207840bd821b03d6150c5ac81fb09c209542dc83132171086e0bd806f2b86055c26f41e18b1a014c3bd81e5243106860b782a082230ce419b806f0bd20ce470d8007019601bc0fd8e6d06120b3c9d9858d25221dec21f8111070e04e681693cc822354a403787c522c6495cacc95c1053646c2078c0cb262102ce05982fa8197032c08880f1016204e40d081e1043648643bd421b83621b5c36f94611b110846ac993352809078609c823f2b6606840f081f9037259140888f49019603ac03a91a100de0d1413082110dc20b8499082d909c1084608891a1019604e40d0823f2b663d2403a81e1000e03c40378d7b04b1078600387c30dae0ce406c41a18222032c0ef84c1047e04e4075865102ae01d43834139819604442a180b1015e03ac2c6864500ea4aba088c23f00ea01bc0408b8c819722d40c880cb0162255c088929105aa510a088c1910272032c8d0806f244e044458c80af036255741f98e55214a522c542853b043654fa088c19101d204447ba8d6701fa0a0479d80071d11064611f88b0827308fc09c4111847e044409cc0cd11610446037875a821b103402940e78cae522c00a867b0caa196405ac26b00fd028e32c86f9232a05c204bc641265a08442734091948e01f69ba89aa80af122c97b404f87ea190a00fc057009e007c39089bc80af1c9400f404f8cfa007c2dd83ff0c3a2402025d2290879007e9c281b1003e4c44341867d009610fc5e887cb0a9e05c2015c72f17a21bd49ed4027860e10ea00fc01f00fe007c09c865903624c44a91401f8cf60b5c2fd83fc800716d41cd859a800300040c88271003d00060008003197e025c0868281172d000e0138097021a013c03680030ec5009e027809700da0434013822318d5009e0138281012d009e013802b00ae025c0868253003e15642aa855717662e9c5d680a308e22cf401d84a3149e295c52c83cd080a3f8a015c04f012e043403e802b176501f604b806d009e583c6a44057812e043402b8ca505022e42027c04f012e043403e8ba10502337203ec01f0ab2155c392802705da01f46778b6b08fe02d4673848b0976024455484e3024210341ee40b5821a2ecc12d888910c21bea03ec01f05da009c3928097016a306c0518b6708e201f205ac253003e15642ab848b0976024452884dd09c6004c00c8437029e02d204bc10d0002007c2aa85530222039c04b8af115f22b3c01382ed15fe2b2c23f8a9f10c2229c29381d515d106460008c0e812f00046078c1704a603c404b81a103220e9c04f40e78002094c0f08ae118c6039c62e41e1821a088c00081e1196a017c51c825283c30784086800104ba09fc5cb425d81ce094a0f0c00104a632fc66e80e716010446086800104a6007c08891cf193232445c880f1012e069c62c827f19490446129801f13222bb2086c2531076007a073c0f10093012404f40a388f2567c471409f81e2025c019904524e2053c38e843c812f017ca5d407d803e238c42d888300fa0b845a5400b80ce005c01d81df03ca002a002c25f24d5000600080051835013e02b8c08800b015c0028c0880974d74024c095012e1a82015c283170d001600f8c17000a168c1e087db10b6559c02582ef168d001600f8c1700020124436886b0fb6229c43a885b19ea00140158bb305de2daa015c00519ea)) (q (ReplayFast.packedGroup 6 0x244c8ac890e82cf02040038c10808b467c82680450d3d054e2b4826c828313642698468825f09743204125a6ca280c0f640f5866a48d2001c003040e178c39e956881db451453940c18ce2412c0b840b38e5a0e72031c30d0f6500ae190801500c6495403187cb002a0c84015873501663b8c1fa861d0c4249dc07a40b380c60054190873500561f2caf18097171202cc9bb957f17a2316c8b786f50b7e432434980f509520bec0e485d703ce24344a340b3802a018c19089bd085e00ae040832100c6005404b8171228a16f43e59051171212ac8158621076e0bdc009802a802b0054031c3212bc64f8200ac0810642018c0b885e30e2e04942fe83210102018c0b880c1064206c438b87210bfa1f2c040806302e2178c2ad88ab01da09ac09793a3001e00540bb80610622431c059895a81db0204190806302e2178c2fe87cb0ab61cfc38b809702820c4407693c920b60014613414186421c5c45587cb0ab617f405a808100c605c42f1809720fe29f409d91b720b632b43148bbf18c24d1435293c88183452416980c0824b09a48d993d12ae60b5c455926e816b0204190806302e204948a585b92af2178c8aa827902ae05040a9917109ce138c810824302f6271c05a412586421f2c85491ec80c7018c0408321228a4102031c28f0bf61f2c2db80970642059c33f919f04ea1bd42ad873f20964df46308a7d06d603b4ac082bd024a018c21e416782ce09d613a956282cf412c14786f506421f2c2db8295051e1f2c190914502cd0a56aa8868f268e04ba147c32104f216dc825957922961bf44f9821509ca265c27142798642442c46a4219a78a0b5a0bec6330f6905e607b91cc80b73dd41418d6680b3067402c805b0bf1018e81580632bca45ca0b3c7210e2e0bdc1fa854a821b1f2403f409f9482157c48640638b6e5782024c78b282900163e581b100c6043498893132406027c2fd85fd0cfe0e6416b81710e42001439f804923ca10f41f0916900760e42092c1250aba189c20491390dea416c21d4125883e1df4a1c4005800a19fc914919f0bfa007c91e87cb05ae1c5c39f818b2b42107c10b820f043216240b8410d813e018c0d880b92182072204fc06300cf007c92a40638e5a0d0419c806309aa480c52081b126264c443928575099e05f44e094a080c71f2c00f942a80931e640b38d7c80171cbc5e886f5087500160d887cb00924144002800b25a607940ef84230f36018c0b891b72af6130c0864063803e1f2c396868a80171bc413c800b25750126024801f0f9606c426a84cb09b206048db868b233e0d0a024c01f0362480c0248019002e4c3c04f943d0f96005c13c8055002648ac91e80970d164f1c2fe872d24ca1cfc0b8812501da0af2024c06324061f2c0d8943d04f2015402480670bf617f488b872d24b64f1c0b885010d760af2033c7cb00c650f400f868a80c7480c00f81b100ce018c02f8069257616340b8834100d2017c3e587250ef60a3c2678178851f137c2be8435040a0e5213cc7990de613ea13ac00f209909860d891b3068a1f4c262418b80aa1cfc2b040058316001495e425f8362097604b80b884b7138cb0c84dc84b306c4b01421b9eee3a240f0c2a71e9902460488e74813b1c8495a85b5043607848e795af06ba122c50f84cd19462a740d882630946126c50a82f105b6260cad782f106ba068c54e85df0caa55e495a809d0d0e0ac4076821923950276ad78a9d0362098c17882db0bc2195404e88fd17ca0d6401986670d3d0276ad78a9d0362098c17882db03462a6c12c803304b612c404e82970289096e1ab91ca84b306c41c6835706b6199c810421b8dc2078665195af239e06c439085b50366287c95a835d1536098c19d86550bbe17841a58a9d0346145c99082db2a1e0bc40a78037038a0e320bcc179087906d612b826a82e73b047f68fab201640245da9004812f025c0b9416b9c323904078c2a71c65032e0b5858a812f078404b86e10dae1b440da80cb00de08f40a4821b05e2096412d80f11fa24dec019945084b7052411e92252b862f8c9309133074e1b1c019927f00ba0c7212cc149043608f40f0809701961dc4ae1878d2265086eb1c8149047a05fc0f080970dc206d48d082e12886086c3b8924d2b66397c1088a0b0e860da450e421b812e0b84a2183372c72052411e81e10dc21b5c0da821b0f8a1db4ae18be32b660e9c72f9021221a2efc6598595150a44a413c822304b238647468e871d1e11d42758aaf0bee2ab212cd515054e353c17a42239d163d3c1538f7e8437025c170944303c206d410d94f9244a35f4810421b83c2032c03791a1036a025c36b86e10292143c95496392626397c190828f1e0240b410d8379283107860da8173047a052463d91810a0506d604b91a100de259417782eb1076518436b86e105ca58fcaea955b001e004427094430cd61db43b3907f08da23546598a2a82e71b2c04b4001800222ea088c42b04d903d621d85eb04da521415f40f1aa0e05bc019861a816b19cc14a409781e202d40378111012e052411e8c7b03ea07ecb1f82fb125a06d42a18773006e199400d85411882017ca874097812e055c078811100de3fec273409781e2044405a806f03ea0aec0fd80f505f6150ca60914502e6025c62084e6812f150c037809682e702043e28b310ef2) (q (ReplayFast.packedGroup 6 0x2b406f939313161eb49f089691486286c5b4816523fa01b407d40df805a13c424c94d3228a018c0f98ba312b502b624c84a100c600b4b0a8a8129a613c410b958a81371a3489785050a12085c8488c3480c7018c406960300c501aea0d88d480c7018c8cf91451de5018e05680e92772018c056803f273e01ac04b873b270a54fc06f9249198646ea035c06301de026c901843d091203c405680eb042a00b401f91a500c60704035859101be1c6c395833906a21eca078ccc30a0d026e0778063007e02b400380750642467c01692490136122474e858f00fe0ae41258981156d026e28485070f36026c46688a081df02b414980ad00c606e48cf91a50982163c1294063a33e00b407780f1234a037c21e85910672018c03f40f181de02b4003919f005a44ec14d93cc81df02b4074c07501ba037ca2c9437068a0934458803f277246949c9858f0f220ae48e340df815a00fc9cf919f20a255ac12240dd89aa480a056c03f20a24ee405680b92b86090c10f40ada34a164c9c293b920a2001c01f939f233e00b405c95c3015a03744c48f010f96507206ec447027102b65f195c3047a1dfa02fc121286100e600b8468805b00e48d2858f278e480c01f802d00be081c12e80ef01d20584277402d80724e1406e802d228a3be201cc02d015a00e424c934d23c63dfa046d2d907b100e60468039228a4144a8f902501ba02b454180df01e203e408585af112e0a9467d82811b51042e1528d170502385207cc0392a3e478c06e91451a6a273481f40f183ea03c46d889aa81e303c46d181d7135503c60ea89aa81bf07d42de83b7228a0b0406f8db91d4e38940e889aa81bf360415282811c21023606e80ad1efa023414080ad01e1023601c85bd076e547c0568a831a0900e606e80ad005a023480a80df0072365a06fd14505023b1a06ec1e7224102360169145269a079c04691b7040e3502046d34d03ce128423780dd005a451454184af0072042c0468e1305023452046ca83228a00b405680dd269a11bc25081e7095e00e408584c901f2065c0e984eb011a037c7b68a44811b13ac046869b02461134443887507ca0fec14d843d1cb5074e1409006832f2a0c01680dd269a11bc25084af0072065c07ccd2901f236820cbd2cb269a11bc0cb80df201a3c6464341979c82048e34d810902464eda085cdbd1c4e3b5407cc1090d36114444688071469037e70b80df1c850376056802d228a3b34808934d03ce4064140827f1b3656bc7ee40ad8976122424b402d807200b490183b3076a4d342c7800f07b212ec6ec914524064d341548db705563a92016d145150600b47499145093200b4746802d01ba451405692cb1d1102b624480ad005a03c48d2859d094211bc06e9145077a03e413c83fb021634dc70f8b711d4103e65c08e21112e3a8a078d1451d1500b654184a101e200b40fd40f1950612848a282fa805b2a0c24484a10932079c05691a50b3a451407c819703a603c40168897218634d20e9c2a71ead065e1538d8081f318bc11140ad83ce126425080dd228a2a0c05680f9032e3afc1548e08832f065c7058db5050234320cbcf791d121d54a768e3881f302b48a284a103ce1264244846f01ba2a0c965827907f6065c07c81ed1c86074c4d58f6d270e3dba0f6c46f077a169c3aa810b1d0e53b471b40f98c5e45141de8b0901f236cc0858dbe81f345146f0862f16120ef408580f91c0d042e3aa869b0c1e13ac9c8887710ce230444488a71192272c229844d0a4a14b431a86e7021608c425c4197a04a4bb431782a91da23b2c7128d3d1d9e3aec084869b0c1e023499488771112114425791b7102e39c2056c499091245140568e0d05523b0a056d1450912079c0f680dd032e02b413a92cb05523ae213ac2a91d7902b606e8489228a079c0f680ad1d7a0a046c840ad950611bc24484a1228a12640f381ed032e0234307862f1af2409413a8ec90dd21d5413c83fb07ce21e443b88670fe2229c46480ad0a5e036c2b1828b088d09e6474843c84eb0a046b44197a28a36dc1408d0e81f333f4140957b1a1a101468540dd81ba079c07c8197053e40b212ec9a5099a081a0cbc25d007248fa07cc25d01ba108426488e9032e033407c82079fca163c959419781ba126426b89a50c5e079c13c84d504ba081c250846f228a2a0c31785ab032e4ef413a41978842364c0cb8f8284bb03740f3825d0932451401c8ab684f323a43e8893484bb46942ce820701ba079c250846f1506097413ace3f1f1604243aa869b1a9601fc46e91b71106552a12ec66d01ba079c31794cf1491081e06e81e709121084317868d292e3df20f6cec50552383a0f3c5b70bc24134302800f0996496a06ed1451506480c1d983b5269a4484923858f001e0f6425d81e71b6e34ec76280dd0cda338452441e79efa0a0468241c98dee0a720bbc0970c81059e50a8167000e16e4878817082cf05dc0d9816709b601d48168e390e42059c94f84db00ea40b47ac802f04c605fc0e787031ef216b422e81411ee105de0b384db000e01d461041678b72517c2dc9145104a1bbc003816702ee430404086030bc2073c29f82f903ce1c840e441e7885225d448390e7084e27844b58ff90ffd07260c28d711aca120c52084d5205905de0408007024e01ec171839d063227849fd8907123e) (ReplayFast.packedGroup 6 0x3dc1df4021805e359c01081851e76001c0178d670042061479d80a7017a26fc10d40a7805e359c01081851e763dd400382811d11016e7ba802f01de4f32010c02f1ace029c74491b901d2008c0178d670042016c40180a7026a041c7938103026603c435a80bd286a178c183859b05b6445414683a281e3008c2438f7303aa3d32074c0a71d1200bc6b382811eea16cc060c1e11eed029e02d8803005e359c01080a705ca04d40838f26814f008c017808901de3dd42dc80a7005e359c0108f790112037c42d87db01de3dd42dc8f5900463d9496b8f27018227a44b684af09a6424c8a58ee8818300bc093808901de3dd42dc8f7900b6200c4608d670042008c2438f73018204140038f3b14e61c0c26c84d50266058c361897303aa0ab202dc05b10c2008c0178d671d1203a47bc848b0d5203c42e082811eea1c8497a86070dc6004c50f834b264103c654f8f5881d321840178d6700424f3405e94350e5a198c06f405b90c200bc6b380210046016c7bc90f701bf57dc7ac40a7ac1e24240b893b4811343dc011405b8b860bac017805b01be1c84539405b8046122c94c4023805e016c0118f79093e02242e180ef1eea1c840538a72818304d471c40a7800e022601793cd00b6008c7bc84a3093e029c71c4023805e359c0608e8904fa3cec01193cd017a1cb4331402381823dc434d86b900b600bc0118e3901124f32011c02f279a12747b9802f1ace3a2413e8f3b1eb2008cb2780bd137e3dda060cf710d361ae402d846f005e359c8a28f5901de00942d68f75011238e424e8f731e9a1d645ca405b81d238e40608e8900b600bc6b3827d1e764f3405e872d0cc60222074c02f1ace030474491b9005e030405e80c100b63dc47bc904b1eb211dc34d85e31eb23a24543870322aa086a060c02f018238e4077897b1ee9030602d80c125320222060c02f01d1016e7b8805b01e20bbc0608e3881e303c407cc02f286903c602d8f7105da38e423c8f590b82409c0038aee80b700bc02d8007017a328c9e6405b9ee200bc6b38f3b286a016c13b82ef0e4244847748e391eb2061417285c3228e0bbc71c8f3b1e4e1a8c5c582fd23f227ea06fc0df005f56bc017929f01e100be0d98e39005e03c6517803719020fe202cc49d00b103be2f880e9800e037e02d8f3a818311e494c8f58814f00bc04487210b6a0302044c02f1ef2022400380a70b66086a053cf791ee200bc6b38f590b5a029c04480070183452c05e40899eb23dc423c81091ace022479d40a78e061cb41cb8f3a805f00bc7b8809d1ef23d64084808102fe49ea017c02f013b1c8404e8606805f28547ac8f79090616b4ad78f3b101a00bc94a8b830102098c7938a530bc61ad40a0915515f9024e23794a122622432043c7b300fd00d601a80792a66080201ac56b07be1da43b7808700ea06c401a86ff0585021e0d885b3288e024203cc09700f2024c060876f0ee21d2c9bf80870d4a15d4223807520e614dc24e8487299238c42df80a7288e03cc95f803d07be266c2774087a6fe01e43b487710e96021c29e8537093a121c71880a70172082495f9533299215ac01e961f26be0a6c4ff8fba814f37ec6f88df50d360d4a043d37f00f2024c060876f0ee2021c8398075205a037a043c0932b961dc487790e71482021c6f789ab06ea286a043c0b91b0601d423595f480f303043b7877100f255fc04b910300ea54cc04384e721de46aa043c0e926fe1dc404980a70e9614f424394c90b7e021c14d853081d31dc4049876f018201e4abf8097220601d497595cb0d4a15d483994c90b7e511c31f831b0c3e18f4aee4079812e03a407780f101821dbc3b8807920e503c60bf819a81df1dc4381850f0e9614f424c849d220638c4a9980ef03a226c41f4899e81df3f147378fb681d3025c88180752bd2227206fc0b91be5024e0d88097012503063b7876906fa16cc30282d70cf6511a043d5cb25d6511c31f83df0c3e4bc4366407980de01e4043809381724d0203cc53d23c6439c3b890ef099e1f0cb128a250fbe136c2e98a411a4a01e2043c7710ed206c4ae5811705ad00d632086f50a9a289200dca0d2c023dea004c00900ca178c136830f143e07ea004c97b0bc601948f2946f20ca006c9e3821d041a46bc253904b006a00242f1806523ca419410e91af04da0c5489582130d0630ca004c087014a3ce46b08e7f1e6a44ac79b80230b620eac341885b001250d200dc01b0076010483295390b6644aa00dd06500ca51bc089904b0bc609b4187817b006a006c9e38603010e16742c985b50b7212346b08e7f1e423cdc79a8f451e7a008c0878477012502b69de86072391026e876837c81230b5c09b404588660112008c06309421264008806d0536132426b84d50e2206c4041829b249e25a4ab089ab1496286c5218d271e0501b60088499094212240168657273649cc20e821701aa01b40d7845b0136085c284879920d6018c10781ef043a00b494f91e52b025074060832115620242036c02d0022195c20e95c129c216542c8862700da0b5c302406d802200b4ae0865716521a32008c01100da40b2008c06d00c6122424c802d0536527446687a10f261e6c008849f015a5894ad780fa80234a7c8268d19002214242b040ad8f4201d4031802d28ae5072036c49900c6132426b84d50e22)))) (q (q (ReplayFast.packedGroup 6 0x1a0c0039021271e19fc94981630d06001c3969579087a498c06b869f03622efc4e080b9243a1e746bd4163a71e1a0c33f81b1000e1cb4abc85750afa0fc434f89c124c202e20b0c80d088d050e10a81fc814708340514141805e2b8a09cc22b04590276245809c82630bbc3bd412185964d2a08bc7c30c01028e10e8650813b0874162408f859e0c5a046c66501020674a40808100ea199430395792c064ab41cf91ca80bb0204ad7866500ba067417d407d9c92281c13f8e1c80bb027403f808100ea023403e805d0d0a111a02ec5bb0102017403a808d00fa028c0d3808f022e187421793ea822f16ec12b81b5141e3364263843c811b16ec02e8081034e023c03a80a3044d01f602e85bb010201d452980a300fa1c7c04684cd236e005cac3896503e6472a03ec08100ea028c529896500ba16ec0d3808f0242067465191cf0cd64b6403e811723d209b45938a0f06360c44237848b0262141405a81730ba232f413f8cf31c063a54710851b0511023e2cb808f04d9028e02e8a53065e1d943b5846d04ae16ec04191e10bca023e2cc86ab23e5023656a86e280fb16ec96c86430cbe2e3a036d4e71b9900ce09c803300ea01f439d818321c2286c036832527c24d844f5406d806606c42b1850f0272023403e80a31356438450d8a4903060a6c210808f10a222542b586e1119a0ef40a0812700da112422b84b5148501b603684ac828304e42b1829b084200cc03e850f011a028c0c181b11356438450d856b2c3e0fbc46686e11492023c42888092bce290c22b83cd00da1ee4256407d80fa028e0198563053603342108190811b00cc09c85630536108404681b901462334b0f83ef047e1054287807509be1ab4066817502c20502051c5630a1e04e4019808d037201d43cd8c690146117c26f4141847e10044bf40a3847e0a6c06681bb0d5902364d5851f148100ce09c85630536143c210902d00660234520851f0145023639d865724b202341f686cf0dba0d2c675408d8f8a1dda019c563053640b432b81390aca159c2878421149a148428e89ab14820504521803302860ef404688b70642286c1c28851101222548fb89eb066e058a046c321028206e432b814b14360e144288809011a058c58e91b482c70c844b4956123bd0236007808c8287108414d902d0cae107446b80d51fe62f8a019c421053640b40a081b90cae04740a180332a0a0514939841d041e03540b181ef10f6055630c81708067108414d902d028204740a181b90cae00cc20e80b511ae083c10e80d503de058c43d81711a8a4b642f187e909c900ce2c78141023a050c0dc91b7079e05c401981bd07723ac2019c1b908b6055401981f482ab536cae741438cae050c0aa954f2b9a25f40a283cf07de3fca0b1c20f0d79051695991b702e105060dc865725c6115c64285070f321e3c1f7875f1fe60f2c39f824f005a2fd209cc513148a145405140e381c6410c0ff9557115d04d628f8e6303b215b2099c37b0462148431986eb0f064402063c0c701f5048e0d89223248d04868829522802301148908011002d01b6210806d05350476541914520a20bea08cc4210536233481640ad8232547c0229145015a06c421f8ef2815b04642de83b3228a4df41dd8063008a547c210811d26ca44644d580ad09aa10f40908ef2815b4ef40568f82824300bc19092332665047608c85bd00c60edc1d984892a3e2a0c682844709ae558208cc0170b7a00441d94117a5b23362089c62125020a42087c1b102ed04162228104821710f4084c29b002d0416816801681f3111c00b40f1a2fe5762077c0b5002d03a631286290449037e3e68c2c819720343e585fb0bfa098c04181b30e421c5c39680cb0cfe3f3c38782ff07ad032e00b85fb101a020c2698717153617f43e584210196195c0c581448197203404184db2b0d03063e595491e0102f653883e9144d02d6210902d2b82561a053c1072319028e04b89aa81131f0c285405b805e439a020d0b1005f001c01781b100820cfc303833502ba2aec2ca826900fd010601780f70d3d00be69181b1067e181c9de9424805323fc8ca841c80470bd47a940218842004200bc02300b65934011802108de016c04480a31ef23d64241847d1c723dcc00b803b008200a495a86072af244c427a866715f900a67ac8021004611bc02d808901463de42418e39002e0104017872d2869005e0108f59004611bc02d808901463de423e8f73090638e400b80a70e4e1cb426980291e7634ac86f80b528822bba053c0211eb2008c237805b0112028c7bc847d1ee6120c71c92b50c0e55e489884f50cce431c3a28afc81471c8450f833b26420d2c30340898046005c010846f00b6029c009811908c638e4044957926163d64a6e84831ef2105c3344017805e008c010846f00b6028c00b811d0242046404484dd0c0e138c12487d12c3206a480e8007019602f2044c02f00b61c8439680892869028e010846f004627a402d802f08d21ac495a81cf05ae1cb4b2680a2814f178425d926507a6005c23485930d624ad441f82d6811338e40108f7901125692010c05b004238e40178d6720963d6401280a701821c0c3908f790b5a03e406f82e310c24b6c79340c1814e008471c904b01f216e40ca40a7805e008471c82e91d1203047a682a50532375c78280bd10a6) (ReplayFast.packedGroup 6 0x410416b85b90e7a004c8d1803514062b4431890d4802716e49da82d70026577c120944e80270b5c39d8131218e004c044400b89961f0c2b586d7036246dc8b7800b14ee3b6408a400b8f8601140058179036e045a08ad4c92ba103763e1856b0dae057c02a873b2172025c520804500ea06c40e7805b012615442a34087948200662b5822f0e760ce438d872d0f861b5c022877b093a10f40fd916b0032158404340c59f120a0c6b7405ba28a018c08e80210d3d0116210805b008a045406e89d5086e28fc327812d0362292450d807511be01bc4d591d1109a20ac062828723da52d2096c1b11492286c03a8969046647b433a41158042001c022869e81bb0114126880d1cb9027e2038a78808b01140d8938f101a011406e8075013e25a206ec021036201bc46f80071df1027e4d5880d008a008403a81b1000e3be446f809f022a2904096932a813f0084a624045830a011406e805b086e203403a91ed1ac2027c13d957b1dbd027e03a880d00b6061402285f123da3cd40d8857509aa3cfc5a489691436292452081650f7e11fc0b4404580b601d402291ed1e8101160c280eb049a06c40e780450aea133c04d84d5013d06160d8860700b601d49f08b4c82ef07ac01d849d139e39ca069c0210f96034c83e411f84222902089c21113f5006e00d8e30820712dc09e81c481371c843cb8a830e4216d404d82ed0329026e04d8a1f0bba1c84abc85970cd202e41af409b943e177439095790b2e19a413885b50206044c04b95c303ea39a42ed811f02ee139433b879d214e181c04d80b50d0e005a0bbc721143e025c2ee95790b2e19a408981f5020609c41028243214e498420f809b0fa205da089c4a302921bb42ed4103943e177439095790b2e19a410e903313822f8a074c5e302e1009e33f821880430614010810300de440c0c28021004e040c07490d1000e01bc05c8083041503a6010810300de1f1c01381850492135c86895cb23c603a426d857f09a2067c335853308ca252c05c95b5124e3772081c641004f028c0c2843f000e01fc01087d1030a46748978027036a044c98891ca8043008400b80e9830a10fa010c185205a028c14d8185205a1084010818b09564b640c8846f01d206140418657000e01fc88e946b2b22530c1308025141e0bf418383ad117e063442d869d105a0b2482c83470206497c47f826b001e5732074c18501d106460c2902d03221f2c27380e9a3c203a20c8c185205a0a6c32b954483170614816829b0cae1084a9540218b7a00841d941858362061400380f723950616087838725d649f432080f700fe1f3c135416da29644543e58b9f2292156a088cbf9005103a607480a3066e06143e28691236601fa074c00702222ac40748bca822305b404b92d9047a0cdc1a0811122aa01fa0b6c07502da053c0dc8837016a2ac4967416d830a025c074816d0c3e58b403f416d829e08f400b829b07624474acb807f2c5a01a42f6903502d9061603a843e8053099c030802881af01d406b417b927224c20b0c161101a22b40414177888205ce278801682c320348168161002d038e29080e280b3016497241378b22166430f842c807312ec01c926481df23fc0ee40d38e3222aa051c0070146034c074c72d0871034e00180d3000e06c4074839f0172472a074c5f1026e0f42069c72d012e001cabc92ad014706c434f902101d22aec5df86590e5a4a4c001957d02e60b841ab80a3077e0ad49ab8d7b00a608f495d40a3a0421a7c0748bbf000605cc1ab93c915762b7453d86590a2e55f400b81b124c641b410780d3145228e4a7280ef06ee0dd4051842482e7408434f80e9177e2aec32c81b10d1e40bc05c40e9a04203a4abc40ef8d3e408455d9263215a196444c80ef0d4a1a3a077c1b10fa21ca4077413782f605dc09b922529f2001c0b99020826f1f142da87230ece04da0bdc0d902ef05dc1708007150605ec1768f831ebe3d4c7968e3f28d62eea0bdc7710b761c942488a830c820884176849b081505de39185bb2af217cc321417580ea4f820afd503006a15020abc2032325046e887806524c102de3ba80790eed028e0f8806582ae028c0a484e3016e02bc03280c91649019605b8725015e077c39681e500a6046c032807e816f0524051803b016e270419c8cd48147055c0f581df02be028c05783831649057e17681eb00c6270425f815e8213018c0b8404b836202e486091a323a64874003803d03624dec93b804b005605da025c1b1007a02dc04a9311245605d486091a30e92042411e838902f6165c6e2804a82f700f40d89311016e02540d090c12346474c9bd9277262601ec16d883b03f505de04b8a131e650426860868d0b7e05d401e86910f8a1f440d8868d27aa4c4c25595cf021105d68a2865321824b4c04b8175193e1a320bac1b110764b4c32c93e700f607ec0ba90bf17c6570c003879b24ee19642c98177047a2ef489941778cfa00ac8a64175836201ec41d81fb000e1e6c32c93e725a649dc01e861b03d24c4410e90bf0b26311c363817102de02020b9c7c5039903b62dc800701d900c6273804708b1009601280311a61058e01283ac8007000c396938f0d06001cabc82dc81af053c05c40038e5a4e3c95a86830d0e19fc0d880072af2035c2da82ed0006172cb3694690d3e2f8c05c40d7a71e)) (q (ReplayFast.packedGroup 6 0xbfc52540e982de03aa013c38f2742042c07484d701c9005611d8015071e005c19093a1004e57c200ac0f1002a05bc11d832101d700dca5e4015871e03ac0788a4d0ac61f2c37a823b0642005439786db23aa137c1b69411065a2542078c563071e28b2075d3a1047503a60a784d714820e3c9d08a4b1486039e11b838510aa212c007898f0d72161c62985191412112c52240e59482293452589170d7e290a06fc5a50b3e3aaa06ec7d3001e3c0206dd02d01f1035600584468053002c01440d180ea27c4020895f037e0c9c0ad40cb85360102045c0db011625c40948ac2818b06c407b85bf22220d92061c1b1006a190205fc07523d902ee36b815f12c102d6406800b01fd004e4068012815f4f8406f89e0814f252c4fd409193ea0ca2047c973066629ba046c00f001604ba01bc08f006e4ffc029cab1274100de0d8960327fe068c048808d0216195c9ff81b1001e098c0c98053006e553a029c41f00a652d45f389408123003c0488037806e44aa048c1b128a5023e065808d001e51f2046c1b11972023c08e81b1011a4ad41318083033a134426b809b1c6211a46928a40811b0234018408f811a439c3e8800f0362020c26d89df032657fc347408da7fe067426b812314821a9c2ba812327fe135c0ce84d11482023497b8210811b06c4131407d817e292a03bc00f211d01be5a7817a80db003c320405f801e1a3a02cca15065e01fa027c08f0b8900c6007868c803f025c4d587650ee21dac35c800f0042511c975854d07fe1b94525814b04b604e450d831b13be2eaa007c021015a007c3e8800f0b6619ec048808d01d22c9a007c01f0fa2003c2108031029e013a018c00f0842007c3e88031009f1a440d891030172003c05786571ba6039c0618dd48063007c0078421249e19ac03784ab29721f4489380ad0042439c5208031226200ac5628a5c806300c4010801f001e1084a5c806f015a2904927866b25b212ac3e89127009e16fc0c4404f848601f402f846504ca0d3425e813a806306c400f800f0842493c335806f095652e43e89127015a00840b88eb100b211ac9e7401f815e003c210829b003e4b6432b841d24e602b48cb8021014d007e0078421015e0a6c32b81b1016a2ca409b87c50e7601b4333807e801f005c007809704be1a0c0d8802100ba440c6808ddd05063732007c00f002e10d43428657015e008403b877d083e035405680bb25b2007c3cc813f04de156c850401f818a02bc00780770cae107c10e801725b2007c05d80ad0042035406884350d0606c402782b70b7e16ec9ee8c790061031600792d9015a195c0578077083e035410782170efa06c401092e502a9007e05d800f002e02b434280210cae02bc03b841f01aa087421a81b1003e52ec2728171078a051c25e830100aa4a9ca0887b28177003c32b80af00ee107c06880d50042280402e867080ef017400b86830c3e008405d864280db02bc93981370cae18e439d905309f1003e02e80ad002e03142df804b04aa52b4007843d004205c4873806d25b24d1413694b51df647b2036c6830362008403b87df086201b452540c5802e1a0c058c0211de502be01080b12af6031405880af16c102c602e80b0809f1a1402740b18cae02c401085b30d020244acb861d0a9603c481f80c48163008405888ff018b02b40b840b18cae00849559263079640fc0588685063602ee2df8ef281630084ad640af804218e401680af0cae01740b8806917aa11ea057c02d004255ec053c05d02e102265b4889b13fd01de037910280b746dc03f872d0822059c8204029a4e600a2022c913065a241a020c00b002d004e07d800b8082002c02280751431002e03a804500160104010877b101a01dca63833c8017029c020953300ea002c00980f723460222009c0412a66029c005804500ea139c272805b087a004c03a80ae80270334020801301e642fc142927d007a46b42c9889b188e27cc36340afa7c24daa053c2fb0082002ca99856b0026011403a84e702b2045407b843d014e03cc27780bb2b5648a2053c07501134f84a5a40778016010202dc77b093a07ea020c041008a291a020c0410842016c00989ab02661484b1b81b11445016e009842100ea016c03b808912762d544d44077836201dc51d40898026016c03a8045126e06c43e084210ae622e442b91d1144d016e0ae824b13f2004c21080750362016c4e8893b132a274c11a808880b7060c0ae824b13f2016c21082310362196c2b988b3118a029c32589db0666237c33740a78842039455340898bee1b4a043c733208622bc408852123820a8c48240778842016c1bb91c50a4226aa02dc1b11549004e00980fd008a10840d8810f012e442c7a18101047628c2009c1c700b6203401080070112004c237807701360b8475a9591031a029c0b5407780422034001807680270224003823f018a004c0ae808701d616340a180dc802702244068c43000e0224062823f01d602c4057858d03c6206406e84ed00250376001807e818b08fc02d81f92b6606e472f811e811320340328366810f20340924077848a004e009800b101a06c446f80199f1235bc1408e91018a001c7a14013a72a002e3e186d700b60114406800b0042001c3968019010e025cac888bf08fa01dc55b400b8ad61b5c02d8045101a06c406e800b00fe) (q (ReplayFast.packedGroup 6 0x4fdc15380a92b4102860a7809501b101f60a481f504be053c0518149156208f408d8a13000e071c04a817f03ea56ec7198f530372037cad780631ac6360414085111d3e11bcb32401f8b76007c03e401d935602ac00e4095801e027a034c00f21a1013600789ee807f49f48f2400d8146412c00685fd0e4e06cc0b8868f0f3619640b6400d8366412c0b885e3001a18142dc803f006a34cc9f0957d21ce03bc085403f80e206cc82581710bc618142dc800d0136139c01f803b1ce607ac927403f8bc618142dc869e801b06cc825819f031e06640b8800d298607740778069019e2802006c741007e06cc825819f02e2178c0cc8149024e026c09e814d22e255e495a84b70356042c46989ab2412134487381390a1e588c0268095001a27fc0ed8811109e4e844d58139072502560a4810318a60aba026c5e30c0a16e405093a117d900fe0d9904b033e05c426d84d3236e07740854033978227f425b402f80fe00fc019802f009a0254185810c815313cc7454001800205ca04fc00101b5023e00080e4808b0004022408b80020412044c0010181021e000874c810b00049cc40838002060203dc00109e101d60008c9280e30004360406f800201ea026c001043d0106000931080730004042403580025582019c00116e900be000937a8053000412840258002245a00ec0011255004e00080b8801700847488f61009a3e12000c1b1149200940d8800b11be0002005c0251499000600e880d12aa00740148001001601d44b4823300260c840d88a3f0c924ef446d400b80ea25a4009832100161f3426a9127148220544d5400180521efc1bf8025003a09340098321001601d40178a4d006625a45228a3f046653ac3988649109a213c46d800111860ddc0be875d0a1e1c146dd8a4a80670094445402f810e0072014c013005e286a012c01d101a2554005801d13162e14009802f0642010403a81b1175225a450d8a41148a1efc0c3401d948e004c0178321008200cc73a4013802600740a080be802700740d886070026020caa38029017a009400e81b10c0e551c1bb8a1a804b00a400e81b10c0e551c012801301063f0c5248633017900a600e81b10c0e551c40687270e2e073c012809b0082002c3a5877b24da2ff439d873d0052072c2f093b50b7200d401c89ff038e08fc5d490cf07161584b0f403981523eda01ac487007100a600e809b004a06c4936808302320102012c013003a026c04181b10c7616cc55f8035295654cc0448f3e8027007404d80830362143c01280130c7616cc55f94ab2a660222012c80d001603ec00e81b10c0e0094aa3801d0e4e4304287809b036200a4868877b142500a60fb939518290096287801d0136002c0d8801301ee429431d8abf0c0e1e1c8748edc8027004c00e81b10c0e1c0c860880d0136002c0639041047e0e84549808b00de00941d78861118201c40148f4480e301c4361406f80de3cd2045c01d2182143c406809b00ea50ec04f803b1a5501c6a938755117901be741827d1ac900a6749827d1ae10076041801d019a032a00ec01d047e02d200ec01d101a0c1403f801d010601bcaa38029101a002c85b892f28b256da014c07513e240fc014808f01a101be00e8071216201ba038d53302e901be0418075036206944c6949900de326c3848330803b203400e8ef3101a002c78a401d803a010406180bb2a8e2da47e0401d901a020c005807517ba451406491a329be03dca568d19003a139c71880c508de01c44ff953306e101c60d88a49101a01d46f78d631ea63c4c7db8bb10bea37dc42d8071011503260208f431046030e0d88a48811301040058075036202244669464811f0cb4191804100ea25140df40898082002c0d888cd065a523a041c80d001603ec04780c303622924041803d21ce0934020880d0016516407f90d31e823ccc1d380c90cda3d0c414810f0111030e8608082811f439c126880d00164e846dd80c3018d020e041824d101a002c03a8aa10571021e406895481072034820407d801e1842026c021009a3e3454f8865100e001c7aa81d50fea05fc0408ef901464e3a026ca9f10ca201c2d8800700420b8404d816b00460a0403e82a7009a26ea03ecf231ac6041c040817f15e501ce007863e80a3003c3a440498ce6490c0f9958d29b1009e0078778802b0054a338026802b012400a82ff00a50126013801506421f4c85489ab00920104028891d010e04ac4884051809201040418015002e02ac0718973011e01cc0028d008093012407a89788093010400b80150666020c07a8a75136e248c00280ab2a69005600a8a1b0092005c02095e300060372024c0492762009a024c0490082009c5588973123a01cc04180e08093009c02489b51562010448582391a2224cc9dd88b30ff2055a024c07d004e1f4c00780490082241c490812b09ca244425784e7010e0dbc237892300a220f448d40e1866a3582024c07d004e1f4c007804900e625a2024c0e3015608c402480e114ea25dc3fc81351166297c2b6883d14d501f655880279436005600a8a47004e0ce4013832101e2005c21a80eb0082558403e8a3e81e30cdc01340eb8082245a013c0eb0e061eec00a8017008203c448b8a47086a134401340f181d60e3c38193a10082020c72640eb8082245c0758041010625a4196918481d7) (ReplayFast.packedGroup 6 0x80090015000600280010006035c34f40038002000c04a800709ae136c00680b906bd00360108bc2800f035c04a40038292000c000869f00724082001c02501290006000800300de0034003936a80030004006c0950006003c2df857b05de15d403e400380060024036800d0007000c008800726d6453401e90db0132016401740118006008404a80ad00b2004494187528023008404a84d1029e092487380ad000619c426b83731e662e944a140038642000404a80ad21ce016400180110ce2092426884d709b63bec1b980bb0225004600980008007016400080ad012a07ec009832121ce134426b84db1df627a40534001800600441908001246a4e82008c0270021004e004806c80230004001400d80060004004c009012e004c4b4869f000e48d450d80970026009c9ef936a801301a400680810011003e02e8069001100360468021001a01d46e6400d812a00848738069048d002e000806d0005002605880170042025487391a30012002c6b0848f1b99002e9d084db0089002605891a3002e008404a90e721fe4e8426a84db003e02ba000c00111bd0016000809e800700140018d6e800b002c7c4800505063d0a002c00505d20022005c001000a002c7a18a7704ee3bb2002c00500170024003869f00ca00ec03790db2041002600680070d3e000c6b7800f001a00447c4809b1f1a3d847208321000e3a441398eed0012269c0908f2f26ae018493e858d0015004600185f10031003e00680070006004477c400d8002000c6b78f43001a0a0c13b8f8914ee3bb2006c0031ade00163648f42800702040008059034e05843f240018006028c000400380621084001801500fe46cc3d98004800300040118029001a1084001810b002a1eca000c023023a003487385750afa003c6b0803509ae0004520801b03520274722400fa3da136c01989de801b000c011800f2986042c873800d0006003ca61810b0fa2008c0198076801f008c014400d806a47b46b0400581421f440854003803a00140019647015602fc0184005800600c4002800f12b600ac00190610c8e4434b2389410826030404381c301360f740068345059e07ea015c02300060014006802b014a4184323910d2c8e00b42f08171008e0514088923120fd00ae002800f12b5000e001801d801e00144d14003800a003c88689410c564eac00e802b0fa602d484b9449017e000c895402b803a418421a89ec803b00ac830910d12821d1c0e18409086a4eac95c803f006e008c190800500d612dc00e953101850076a86801c807f0c848fc402b80560c848fc9061275644344a0874700564e8401bc00f05ae0222015c94120c2008c88681c3081200146e68d0107ba00d2011d5af006d001612c802b0146008c0188005007e00ac04180b5068a108400a403f806215d42be802b0fa20014210802304be003c00a8345000e0134009804100ca0814ae1811b1d5e0f6c6974023804600ae01580050f96017c015803f0bfa1e6c32c816d233e05c201fc067005700ac01f8d61009601c473f82811e82026c17d403f80a6018c0b8803f0bc600ac8a591c30b7201c417d403f806210840318171007e014400a91b2807f1394018842100c605c4015846f095e00fc00a903e807f00c4210800f002a02446b08f351e863d0479b85a92b2a058a015c013007e00ac01a8d60807f010c3a091370092018c0b8803f00861d040318171226e0124018842124fa0054133404981d208f422181088087097c1c091af0452010c02582fa80871964646947a8047008c0094033849205bc0d48025833e00062688249029e053409e84db031e010c2ba857700aa009401986230b2a16642ae80a90e0200042ca86232b9a0fb48db804e804b136c0a884d1029e01245588a1b1482014c0128a431496023c3dd80e68093010c26d804900da483c9d080788093010c2bb85750e82063c2688249002e01ec20d804913450156021857509b6003430340438086136caed93a08087136c09e815109a2053c4d58a410086119c02b848d0b32164c0398587149a292c2918abc808705446058a41029e26acaed8a1b06ea58f2014c11d02e1006e00d8a40804f015436b87c30086571426d802717a2091c05b4027808600a402a86d7099e43bc013802117fa1dec39b87390aea016c04940438052015485b86d7004e02540458c41018a30041a084df0bde0354088402980aa42dc04b86d70f86163c02180952c52150461f8c412a860d04014815300fd010e02a80850b2642dc36b8021000e1dec61f85c700864f5a042c4db2b8a1b5c3e18bd1015e02da02ac6d70e5a02143bd80550b720bec0bb869e80ab1b5c05e80850ef6179c3e1871700aa1cec41281cf276a027c049c575002e0a5c216807a810b179c3e1871700aa1cec39e80bd039e02cc04b86d7012a01742d983df09aa136c1d98093010a07246b140c5a98a027a061c23d029e514203bc077229d030632b80d2817f016407640bd801e315a05dc00f295d02e6010940c801b003c00640b5801e0caa055c00f2aa102a600786888143003c3454079804201e204ec20d0139021e007957c80fb003c80d4075801e01d2017c1491685008e11e807d0142021c0a7810b066e001c0a48095038e05fc02080a32a324084011802f00fe564400c816b013206b469f903f0f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35267 : (runProg 6 (evenMask 217) (s35267,get4 s35267 0) p35267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h94 h100 h102 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u20 := (R (R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have good : Claims4 f s35267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,Z7767,(R u1 Z3 1)⟩,⟨(R u15 Z734 15),Z5656,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1984,(R (R Z6356 u24 24) u88 88),Z1984,Z1984⟩,⟨(R Z2695 u84 84),(R Z6991 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3692,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z986 20),(R (R Z5794 u38 38) u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2155,(R Z6512 u94 94),Z2155,Z2155⟩,⟨Z2896,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R Z405 u88 88),Z3882,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1362,Z6019,Z1362,Z1362⟩,⟨Z2340,(R (R Z6717 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3068,(R (R Z7402 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z567,(R (R Z5025 u38 38) u102 102),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6180 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6835 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R (R Z5713 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2030,(R (R Z6388 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u113 Z2733 113),Z7046,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1085 22),(R (R Z5813 u38 38) u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u108 Z2177 108),Z6555,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2930 49),(R Z7240 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4866 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z6060 u94 94),Z1394,Z1394⟩,⟨Z2364,Z6738,Z2364,Z2364⟩,⟨(R u108 Z3111 108),(R (R Z7489 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z608,Z5141,Z608,Z608⟩,⟨(R (R Z1656 u88 88) u94 94),Z6207,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),Z6883,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z7594,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z787 79),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6416,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7093 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3787,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R (R Z5898 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2223 108),Z6595,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2986,Z7275,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z491 90),Z4980,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1436 90),Z6107,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2390,Z6762,Z2390,Z2390⟩,⟨(R u127 Z3163 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5161 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6244,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2575 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),(R Z7640 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R (R Z5773 u36 36) u100 100),Z960,Z960⟩,⟨Z2122,Z6464,Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z7162,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3848,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1318 90),Z5983,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2291 108),Z6652,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u90 Z3010 90),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z517 15),Z5008,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1495 u94 94),Z6144,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6794 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,(R (R Z7529 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z704,(R (R Z5599 u38 38) u102 102),Z704,Z704⟩,⟨Z1887,(R (R Z6295 u24 24) u88 88),Z1887,Z1887⟩,⟨(R u113 Z2623 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,(R Z7695 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z7820,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2007,(R (R Z6363 u24 24) u88 88),Z2007,Z2007⟩,⟨(R (R Z2699 u84 84) u100 100),Z7018,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3703,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1025 22),(R (R Z5798 u38 38) u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2164 108),(R Z6525 u94 94),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2906,(R (R Z7208 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z415 1),Z4756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z6032,Z1370,Z1370⟩,⟨Z2344,Z6721,Z2344,Z2344⟩,⟨Z3086,(R (R Z7408 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),Z5048,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6188,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6842,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R (R Z5717 u38 38) u102 102),Z758,Z758⟩,⟨Z2050,(R (R Z6394 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u113 Z2744 113),Z7052,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3747,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1095 22),Z5817,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2181,Z6563,Z2181,Z2181⟩,⟨(R u113 Z2946 113),(R Z7245 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,(R (R Z4873 u38 38) u102 102),Z460,Z460⟩,⟨(R u20 Z1403 20),Z6068,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2371,Z6746,Z2371,Z2371⟩,⟨Z3115,(R (R Z7495 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z612,Z5147,Z612,Z612⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6212,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z6898,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),Z7614,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨(R u79 Z791 79),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,Z6435,Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z7112,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5955,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u108 Z2269 108),Z6607,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2991 u26 26),Z7282,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4988,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1452,(R (R Z6116 u24 24) u88 88),Z1452,Z1452⟩,⟨Z2397,Z6767,Z2397,Z2397⟩,⟨Z3175,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z676,Z5171,Z676,Z676⟩,⟨(R Z1791 u33 33),Z6260,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z7646,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5779 u36 36) u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2133 u97 97),Z6482,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2860,Z7173,Z2860,Z2860⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨(R u90 Z1328 90),(R Z5987 u94 94),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2295,Z6667,Z2295,Z2295⟩,⟨(R u63 Z3025 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1502 22),Z6156,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2470,(R (R Z6800 u24 24) u88 88),Z2470,Z2470⟩,⟨Z3211,(R (R Z7537 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z712,Z5606,Z712,Z712⟩,⟨(R (R Z1896 u33 33) u38 38),Z6311,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2634 113),Z6967,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,Z7739,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7838,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R (R Z5678 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2015,(R (R Z6368 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u49 Z2707 49),Z7031,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5803 u38 38) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2168,Z6535,Z2168,Z2168⟩,⟨(R Z2910 u88 88),(R (R Z7213 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z429,(R (R Z4839 u36 36) u100 100),Z429,Z429⟩,⟨Z1382,Z6039,Z1382,Z1382⟩,⟨Z2349,Z6727,Z2349,Z2349⟩,⟨(R Z3097 u44 44),Z7420,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z599,Z5055,Z599,Z599⟩,⟨Z1618,Z6195,Z1618,Z1618⟩,⟨(R u113 Z2526 113),Z6863,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z7579 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z762 15),(R (R Z5722 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2054 u38 38),(R (R Z6399 u24 24) u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u22 Z2757 22),(R (R Z7083 u24 24) u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z284,Z3760,Z284,Z284⟩,⟨Z1148,Z5853,Z1148,Z1148⟩,⟨Z2203,Z6571,Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z7253,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,Z4910,Z481,Z481⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨Z2375,(R (R Z6750 u24 24) u88 88),Z2375,Z2375⟩,⟨(R u63 Z3127 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5153 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1758,Z6222,Z1758,Z1758⟩,⟨(R u49 Z2551 49),(R Z6906 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z7627,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z810,(R (R Z5762 u36 36) u100 100),Z810,Z810⟩,⟨(R Z2107 u33 33),Z6443,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2829,Z7131,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),Z5964,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2275 108),Z6619,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u90 Z2998 90),Z7290,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4992 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1470,Z6124,Z1470,Z1470⟩,⟨Z2401,(R (R Z6779 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3188,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3188,Z3188⟩⟩,⟨⟨Z688,Z5191,Z688,Z688⟩,⟨Z1811,Z6272,Z1811,Z1811⟩,⟨(R u49 Z2598 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),Z7667,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3661,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z972 20),(R (R Z5785 u36 36) u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2141,Z6492,Z2141,Z2141⟩,⟨(R Z2881 u24 24),Z7184,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z392,Z3868,Z392,Z392⟩,⟨(R (R u90 Z1335 90) u94 94),Z5995,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2319,Z6695,Z2319,Z2319⟩,⟨(R u127 Z3049 127),Z7340,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5016 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1509 22),Z6168,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2478,(R (R Z6805 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3220,(R (R Z7546 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5613 u36 36) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6327,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2647,Z6972,Z2647,Z2647⟩,⟨Z3380,Z7755,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,Z7849,(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z5707,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2025,(R (R Z6378 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u49 Z2719 49),(R (R Z7039 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1081 22),(R (R Z5809 u38 38) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u108 Z2173 108),Z6543,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u49 Z2917 49),Z7231,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4861 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z6048 u24 24) u88 88),Z1389,Z1389⟩,⟨Z2355,Z6731,Z2355,Z2355⟩,⟨Z3106,Z7446,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z604 108),Z5131,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1631 u24 24),Z6200,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6873,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R Z7585 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z767 15),Z5748,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2066,(R Z6407 u94 94),Z2066,Z2066⟩,⟨Z2790,(R (R Z7088 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3764,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1171,Z5875,Z1171,Z1171⟩,⟨(R Z2214 u44 44),Z6580,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,Z7266,Z2965,Z2965⟩⟩,⟨⟨(R Z485 u26 26),Z4919,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1424 90),Z6100,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2381,Z6757,Z2381,Z2381⟩,⟨(R u127 Z3152 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5157 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6228,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2571 113),Z6913,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3270 63),(R Z7635 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z922 20),(R (R Z5769 u36 36) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2113,Z6455,Z2113,Z2113⟩,⟨(R u127 Z2841 127),Z7136,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3831,Z349,Z349⟩,⟨Z1273,(R (R Z5974 u24 24) u88 88),Z1273,Z1273⟩,⟨(R u108 Z2284 108),Z6632,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u90 Z3006 90),Z7304,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z505 90),Z5001,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1491,Z6136,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6790,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R (R Z7524 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z693,(R (R Z5469 u36 36) u100 100),Z693,Z693⟩,⟨(R (R Z1815 u97 97) u100 100),Z6287,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z7674,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z178,Z3670,Z178,Z178⟩,⟨(R u20 Z979 20),(R (R Z5790 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2145,(R Z6500 u94 94),Z2145,Z2145⟩,⟨(R Z2885 u24 24),Z7190,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z401,Z3878,Z401,Z401⟩,⟨(R (R u90 Z1339 90) u94 94),Z6003,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2329,Z6712,Z2329,Z2329⟩,⟨(R u127 Z3057 127),Z7395,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5020 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6175,Z1516,Z1516⟩,⟨(R u108 Z2493 108),Z6822,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R Z3227 u94 94),(R (R Z7551 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5622 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1923 u97 97),Z6348,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2668 u36 36),Z6980,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3395,Z7763,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7768,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z5660,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1990,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1990,Z1990⟩,⟨(R (R Z2696 u84 84) u100 100),Z6994,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3697,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z990 20),(R (R Z5795 u38 38) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2156,(R Z6519 u94 94),Z2156,Z2156⟩,⟨Z2897,(R (R Z7205 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1364,Z6023,Z1364,Z1364⟩,⟨Z2341,Z6718,Z2341,Z2341⟩,⟨Z3071,(R (R Z7403 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z576,(R (R Z5026 u38 38) u102 102),Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6184,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6836 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z754 79),(R (R Z5714 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2038,(R (R Z6390 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u113 Z2738 113),Z7047,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3742,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1086 22),(R (R Z5814 u38 38) u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2178 108),Z6556,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2932 49),(R Z7241 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4867 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1399 20),Z6063,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2367,Z6741,Z2367,Z2367⟩,⟨Z3112,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u108 Z609 108),Z5144,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1657 u88 88),Z6208,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),Z6884,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),Z7595,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z788 79),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2080 u102 102),Z6420,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7094 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3791,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z5915,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2224 108),Z6596,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2988 u26 26),Z7279,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z492,(R (R Z4981 u36 36) u100 100),Z492,Z492⟩,⟨Z1439,Z6108,Z1439,Z1439⟩,⟨Z2393,Z6763,Z2393,Z2393⟩,⟨(R u127 Z3164 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5163 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6248,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2576 113),Z6920,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3291 127),(R Z7641 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z961,(R (R Z5774 u36 36) u100 100),Z961,Z961⟩,⟨Z2125,Z6467,Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z7168,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3854,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1322 90),Z5984,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6659,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3012,(R (R Z7310 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z518 15),Z5009,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1496 u94 94),Z6147,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2454,Z2454⟩,⟨Z3203,(R (R Z7530 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z706,Z5600,Z706,Z706⟩,⟨(R (R Z1892 u33 33) u38 38),Z6300,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2624 113),(R Z6960 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,(R Z7727 u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,Z7827,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R Z5665 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2009,(R (R Z6364 u24 24) u88 88),Z2009,Z2009⟩,⟨Z2700,Z7019,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3704,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z5800 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u108 Z2165 108),(R Z6527 u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2907 u88 88),(R (R Z7209 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4758 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1375,Z6034,Z1375,Z1375⟩,⟨Z2345,Z6723,Z2345,Z2345⟩,⟨(R Z3092 u44 44),(R (R Z7409 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z593,Z5051,Z593,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6190 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6844,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R (R Z5718 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6395 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3756,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1096 22),Z5824,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2182,Z6564,Z2182,Z2182⟩,⟨(R u113 Z2947 113),(R Z7246 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z470,(R (R Z4874 u38 38) u102 102),Z470,Z470⟩,⟨Z1404,Z6071,Z1404,Z1404⟩,⟨(R Z2372 u38 38),Z6747,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3116 108),(R (R Z7497 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z618,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z618,Z618⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6218,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2548 49),Z6901,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),Z7615,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z792 79),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z6437,Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z7114,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5959,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2271 108),Z6608,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2992,Z7287,Z2992,Z2992⟩⟩,⟨⟨Z498,Z4989,Z498,Z498⟩,⟨Z1453,Z6119,Z1453,Z1453⟩,⟨(R Z2398 u102 102),(R Z6768 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z677,Z5173,Z677,Z677⟩,⟨Z1808,Z6264,Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),Z7648,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5781 u36 36) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2134 u97 97),Z6483,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2862,(R (R Z7174 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z383,Z3863,Z383,Z383⟩,⟨(R u90 Z1329 90),(R Z5988 u94 94),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2300,Z6668,Z2300,Z2300⟩,⟨(R u63 Z3036 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5013 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1503,Z6159,Z1503,Z1503⟩,⟨(R Z2475 u44 44),(R (R Z6802 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3214,(R (R Z7543 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z715,(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),Z715,Z715⟩,⟨(R Z1897 u33 33),Z6312,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2635 113),Z6968,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7839,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R (R Z5679 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2016,(R (R Z6371 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u49 Z2712 49),Z7034,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z218,Z3718,Z218,Z218⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5805 u38 38) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2169,Z6536,Z2169,Z2169⟩,⟨(R Z2911 u88 88),(R (R Z7214 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4849 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z6040,Z1383,Z1383⟩,⟨Z2351,Z6728,Z2351,Z2351⟩,⟨Z3099,(R Z7423 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u108 Z600 108),Z5056,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1627 u24 24),Z6196,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),Z6866,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7581 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R (R Z5723 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6400 u24 24) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u22 Z2768 22),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3761,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1153 u24 24),Z5869,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2210 u44 44),Z6572,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2956 113),Z7254,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4911 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u20 Z1414 20),Z6087,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2377,Z6752,Z2377,Z2377⟩,⟨(R u63 Z3128 63),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5154 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6223,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2568 113),Z6909,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z7628,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z864,(R (R Z5763 u36 36) u100 100),Z864,Z864⟩,⟨(R Z2108 u33 33),Z6444,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z2834 127),Z7133,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),Z5967,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2278 108),Z6623,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3002,Z7291,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4993 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1471,Z6131,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6780,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3190,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3190,Z3190⟩⟩,⟨⟨Z689,Z5192,Z689,Z689⟩,⟨(R (R Z1812 u97 97) u100 100),Z6279,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2606 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3299 127),Z7669,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3663,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z973 20),(R (R Z5786 u36 36) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2142,(R Z6495 u94 94),Z2142,Z2142⟩,⟨(R Z2882 u24 24),Z7185,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z394,Z3873,Z394,Z394⟩,⟨(R (R u90 Z1336 90) u94 94),Z5996,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2326,Z6696,Z2326,Z2326⟩,⟨(R u127 Z3050 127),(R Z7350 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5017 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z6171,Z1510,Z1510⟩,⟨(R Z2479 u44 44),(R Z6807 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3224,(R (R Z7548 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5614 u36 36) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6328,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u20 Z2656 20),Z6975,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3392,Z7756,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3463,Z7850,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z750 79),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2027,(R (R Z6379 u24 24) u88 88),Z2027,Z2027⟩,⟨(R u113 Z2727 113),(R Z7042 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1082 22),(R (R Z5810 u38 38) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2174 108),Z6544,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2920 49),Z7235,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4863 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z6052,Z1390,Z1390⟩,⟨Z2358,Z6733,Z2358,Z2358⟩,⟨(R u108 Z3107 108),Z7451,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z605,Z5135,Z605,Z605⟩,⟨(R (R Z1653 u88 88) u94 94),Z6202,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6879,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3254 127),(R Z7586 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z5751,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2076,(R Z6408 u94 94),Z2076,Z2076⟩,⟨(R Z2800 u102 102),(R (R Z7089 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3765,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1174,Z5882,Z1174,Z1174⟩,⟨(R u108 Z2217 108),Z6587,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2966,Z7268,Z2966,Z2966⟩⟩,⟨⟨Z486,Z4920,Z486,Z486⟩,⟨Z1430,Z6102,Z1430,Z1430⟩,⟨Z2384,Z6758,Z2384,Z2384⟩,⟨(R u127 Z3153 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5158 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6232,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2572 113),Z6914,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),(R Z7636 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z926 20),(R (R Z5770 u36 36) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2115,Z6456,Z2115,Z2115⟩,⟨(R u127 Z2846 127),Z7156,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,⟨(R Z1287 u81 81),(R (R Z5975 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2287 108),Z6639,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u90 Z3007 90),Z7305,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z507,(R (R Z5002 u36 36) u100 100),Z507,Z507⟩,⟨Z1492,Z6139,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6791,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,(R (R Z7525 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z694,Z5508,Z694,Z694⟩,⟨(R Z1817 u97 97),Z6288,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2619,(R (R Z6955 u24 24) u88 88),Z2619,Z2619⟩,⟨Z3318,Z7677,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3689,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z980 20),(R (R Z5791 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2146,(R Z6504 u94 94),Z2146,Z2146⟩,⟨Z2886,Z7199,Z2886,Z2886⟩⟩,⟨⟨(R Z402 u88 88),Z3879,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u90 Z1340 90) u94 94),Z6007,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,⟨(R u127 Z3061 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5021 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),Z6176,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u108 Z2497 108),Z6826,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R Z3228 u94 94),(R (R Z7553 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),Z5636,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,(R (R Z6350 u24 24) u88 88),Z1977,Z1977⟩,⟨Z2678,Z6981,Z2678,Z2678⟩,⟨Z3397,Z7764,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z7800,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z5661,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2004,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2004,Z2004⟩,⟨(R (R Z2697 u84 84) u100 100),Z6999,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3699,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5796 u38 38) u102 102),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2159 u44 44),(R Z6520 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2899,(R (R Z7206 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z6028,Z1366,Z1366⟩,⟨Z2342,Z6719,Z2342,Z2342⟩,⟨Z3073,(R (R Z7404 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z579,(R (R Z5027 u38 38) u102 102),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6186,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6837 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z755 79),(R (R Z5715 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2039,(R (R Z6391 u24 24) u88 88),Z2039,Z2039⟩,⟨(R u113 Z2739 113),Z7049,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1093 22),(R (R Z5815 u38 38) u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2179,Z6559,Z2179,Z2179⟩,⟨(R u113 Z2940 113),(R Z7242 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,(R (R Z4868 u38 38) u102 102),Z455,Z455⟩,⟨Z1400,Z6064,Z1400,Z1400⟩,⟨(R Z2369 u38 38),Z6742,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3113 108),(R (R Z7491 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z610 108),Z5145,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),Z7603,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z789 79),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2081 u100 100),Z6423,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7108,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3792,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,Z5931,Z1181,Z1181⟩,⟨(R u108 Z2225 108),Z6600,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2989 u26 26),Z7280,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z4983,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1445 u84 84),(R (R Z6114 u24 24) u88 88),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2395 u102 102),Z6764,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R (R Z5164 u38 38) u102 102),Z669,Z669⟩,⟨(R (R Z1788 u33 33) u36 36),Z6255,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2577 113),Z6929,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3292 127),(R Z7642 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,(R (R Z5775 u36 36) u100 100),Z962,Z962⟩,⟨(R Z2130 u97 97),Z6472,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2855,Z7169,Z2855,Z2855⟩⟩,⟨⟨(R Z378 u24 24),Z3858,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1323 90),(R Z5985 u94 94),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6660,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3018,(R (R Z7311 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z5010,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1497 u94 94),Z6148,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2468,(R (R Z6796 u24 24) u88 88),Z2468,Z2468⟩,⟨Z3208,(R (R Z7532 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z708,Z5601,Z708,Z708⟩,⟨(R (R Z1893 u33 33) u38 38),Z6304,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2632 113),Z6961,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z7728 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3439,Z7832,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z743 79),(R (R Z5671 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2010,(R (R Z6366 u24 24) u88 88),Z2010,Z2010⟩,⟨(R u49 Z2701 49),Z7023,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,(R (R Z5801 u38 38) u102 102),Z1064,Z1064⟩,⟨(R u108 Z2166 108),(R Z6528 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2908 u88 88),(R (R Z7211 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z423 1),Z4767,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1376,Z6035,Z1376,Z1376⟩,⟨Z2347,Z6724,Z2347,Z2347⟩,⟨(R Z3094 u44 44),(R (R Z7410 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z594,Z5052,Z594,Z594⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6192 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6846,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3247 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),(R (R Z5720 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6396 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2750,(R (R Z7068 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z269 u38 38),Z3758,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5844,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2187,Z6566,Z2187,Z2187⟩,⟨(R u113 Z2952 113),Z7250,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,Z4908,Z472,Z472⟩,⟨(R u20 Z1411 20),Z6075,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2373 u38 38),Z6748,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u108 Z3117 108),(R (R Z7498 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5149 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6219,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2549 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,Z7620,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z793 79),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2104 u33 33),Z6438,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2823 63),Z7117,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5960,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2272 108),Z6615,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u90 Z2995 90),Z7288,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4990,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1464,Z6120,Z1464,Z1464⟩,⟨(R Z2399 u102 102),Z6776,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3182,Z3182⟩⟩,⟨⟨Z683,Z5187,Z683,Z683⟩,⟨Z1809,Z6267,Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3296 127),Z7651,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5783 u36 36) u100 100),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2135 u97 97),Z6487,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2871,Z7176,Z2871,Z2871⟩⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,⟨(R u90 Z1330 90),Z5991,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2303,Z6672,Z2303,Z2303⟩,⟨(R u63 Z3037 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5014 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1504,Z6163,Z1504,Z1504⟩,⟨(R Z2476 u44 44),(R (R Z6803 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3215,(R (R Z7544 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5610 u36 36) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1911,Z6319,Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z6969,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3365,Z7751,Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7840,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z5702,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2019,(R (R Z6372 u24 24) u88 88),Z2019,Z2019⟩,⟨(R u49 Z2713 49),Z7035,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5806 u38 38) u102 102),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2171,Z6539,Z2171,Z2171⟩,⟨Z2912,Z7220,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4850 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,(R (R Z6046 u24 24) u88 88),Z1387,Z1387⟩,⟨Z2352,Z6729,Z2352,Z2352⟩,⟨(R u108 Z3100 108),Z7432,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z601 108),Z5101,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1629,Z6198,Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6870,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),(R Z7582 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R (R Z5724 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2064,Z6404,Z2064,Z2064⟩,⟨(R Z2774 u38 38),(R (R Z7085 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3762,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1167,Z5870,Z1167,Z1167⟩,⟨(R Z2211 u44 44),Z6575,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2958 113),Z7255,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4912 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1421 90),Z6091,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2378,(R Z6753 u94 94),Z2378,Z2378⟩,⟨(R u63 Z3140 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5155 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6226,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2569 113),Z6910,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z7630,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5764 u36 36) u100 100),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R Z2109 u33 33),Z6448,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z2837 127),Z7134,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),Z5968,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2280 108),Z6628,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3003,Z7292,Z3003,Z3003⟩⟩,⟨⟨Z503,Z4999,Z503,Z503⟩,⟨Z1473,Z6132,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6782 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z690,(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),Z690,Z690⟩,⟨(R (R Z1813 u97 97) u100 100),Z6280,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2607 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3300 127),Z7670,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3665,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z974 20),(R (R Z5788 u36 36) u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2143,(R Z6496 u94 94),Z2143,Z2143⟩,⟨(R Z2883 u24 24),Z7186,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z397,Z3874,Z397,Z397⟩,⟨(R (R u90 Z1337 90) u94 94),Z5999,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2327,Z6700,Z2327,Z2327⟩,⟨(R u127 Z3051 127),Z7356,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5018 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1514 22),Z6172,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u108 Z2491 108),Z6808,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R Z3225 u94 94),(R (R Z7549 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5615 u36 36) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6336,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u20 Z2660 20),Z6976,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3393,Z7757,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3465,Z7852,Z35⟩,⟨(R u79 Z751 79),(R (R Z5710 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2028,(R (R Z6380 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u113 Z2731 113),Z7043,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1083 22),(R (R Z5811 u38 38) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2175 108),Z6547,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2921 49),Z7236,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4864 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z6056,Z1392,Z1392⟩,⟨Z2360,(R (R Z6734 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3108,Z7459,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z606 108),Z5136,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6203,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2541,Z6880,Z2541,Z2541⟩,⟨(R u127 Z3255 127),Z7590,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z785 79),Z5752,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6411,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2801 u86 86),(R (R Z7091 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3773,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5883,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2218 108),Z6588,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2976,Z7272,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z488 90),Z4954,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1432 90),Z6103,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2386,Z6760,Z2386,Z2386⟩,⟨(R u127 Z3154 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5159 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z6238 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6915,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),(R Z7637 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z937,(R (R Z5771 u36 36) u100 100),Z937,Z937⟩,⟨Z2116,Z6459,Z2116,Z2116⟩,⟨(R u127 Z2847 127),Z7159,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z3842,Z366,Z366⟩,⟨(R u90 Z1316 90),(R (R Z5976 u24 24) u88 88),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6643,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3008,(R (R Z7307 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z512,(R (R Z5003 u38 38) u102 102),Z512,Z512⟩,⟨Z1493,Z6140,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6792,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,(R (R Z7527 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z695,(R (R Z5589 u38 38) u102 102),Z695,Z695⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,Z7683,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3690,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z984 20),(R (R Z5792 u38 38) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2153,(R Z6507 u94 94),Z2153,Z2153⟩,⟨Z2888,(R (R Z7202 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,Z6008,Z1341,Z1341⟩,⟨Z2338,Z6714,Z2338,Z2338⟩,⟨(R u127 Z3062 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z562,(R (R Z5023 u38 38) u102 102),Z562,Z562⟩,⟨(R Z1523 u26 26),(R (R Z6178 u24 24) u88 88),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u108 Z2498 108),Z6827,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R Z3229 u94 94),(R (R Z7554 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z5647,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,(R (R Z6352 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2684,(R Z6982 u94 94),Z2684,Z2684⟩,⟨Z3405,Z7765,Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7815,(R u1 Z8 1)⟩,⟨(R u15 Z739 15),Z5662,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2006,(R (R Z6362 u24 24) u88 88),Z2006,Z2006⟩,⟨(R (R Z2698 u84 84) u100 100),Z7013,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z194,Z3701,Z194,Z194⟩,⟨Z1023,(R (R Z5797 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u108 Z2163 108),(R Z6523 u94 94),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2902,(R (R Z7207 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4741 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z6031,Z1369,Z1369⟩,⟨Z2343,(R Z6720 u94 94),Z2343,Z2343⟩,⟨Z3082,(R (R Z7407 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5028 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6187,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6838 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),(R (R Z5716 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2040,(R (R Z6392 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2743 113),Z7051,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3746,Z247,Z247⟩,⟨(R u22 Z1094 22),(R (R Z5816 u38 38) u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2180,Z6561,Z2180,Z2180⟩,⟨(R u113 Z2943 113),(R Z7244 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,(R (R Z4869 u38 38) u102 102),Z459,Z459⟩,⟨(R u20 Z1402 20),Z6067,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2370 u38 38),Z6744,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u108 Z3114 108),(R (R Z7494 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z611 108),Z5146,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6211,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2546 49),Z6897,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),Z7612,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨(R u79 Z790 79),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6424,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2806,Z7111,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5943,Z1235,Z1235⟩,⟨Z2241,Z6603,Z2241,Z2241⟩,⟨(R Z2990 u26 26),Z7281,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z496,Z4984,Z496,Z496⟩,⟨Z1447,(R (R Z6115 u24 24) u88 88),Z1447,Z1447⟩,⟨(R Z2396 u102 102),(R (R Z6765 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3166 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z5166,Z671,Z671⟩,⟨(R (R Z1789 u33 33) u36 36),Z6256,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2593,(R (R Z6932 u24 24) u88 88),Z2593,Z2593⟩,⟨(R u127 Z3293 127),Z7645,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5776 u36 36) u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2131 u97 97),Z6480,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2859,Z7171,Z2859,Z2859⟩⟩,⟨⟨(R Z379 u24 24),Z3860,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1324 90),(R Z5986 u94 94),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6663,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3024 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),Z5011,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,Z6155,Z1499,Z1499⟩,⟨Z2469,(R (R Z6799 u24 24) u88 88),Z2469,Z2469⟩,⟨Z3209,(R (R Z7536 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z710,Z5605,Z710,Z710⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6308 u94 94),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2633 113),Z6962,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z7730 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7837,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z5674 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2013,(R (R Z6367 u24 24) u88 88),Z2013,Z2013⟩,⟨(R u49 Z2706 49),Z7024,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3713,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5802 u38 38) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2167,(R Z6532 u94 94),Z2167,Z2167⟩,⟨(R Z2909 u88 88),(R (R Z7212 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4828 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z6036,Z1381,Z1381⟩,⟨Z2348,Z6725,Z2348,Z2348⟩,⟨(R Z3096 u44 44),Z7413,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),Z5054,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1606,Z6194,Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6847,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z7578 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R (R Z5721 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6398 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2753,(R (R Z7082 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z275,Z3759,Z275,Z275⟩,⟨Z1141,Z5845,Z1141,Z1141⟩,⟨Z2189,Z6568,Z2189,Z2189⟩,⟨(R u113 Z2953 113),Z7251,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4909,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u20 Z1412 20),Z6079,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2374 u38 38),Z6749,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3119,(R (R Z7499 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5150 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6220,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2550 49),Z6905,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),Z7621,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z794 79),(R (R Z5761 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2105 u33 33),Z6441,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z2826 63),(R Z7124 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3820,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),Z5963,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2274 108),Z6616,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2997,Z7289,Z2997,Z2997⟩⟩,⟨⟨Z500,Z4991,Z500,Z500⟩,⟨Z1465,Z6123,Z1465,Z1465⟩,⟨(R Z2400 u102 102),Z6777,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3184,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3184,Z3184⟩⟩,⟨⟨Z686,Z5189,Z686,Z686⟩,⟨Z1810,Z6271,Z1810,Z1810⟩,⟨(R u49 Z2597 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),Z7660,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3649,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z969 u81 81),(R (R Z5784 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2136,Z6488,Z2136,Z2136⟩,⟨Z2880,(R Z7177 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z390,Z3866,Z390,Z390⟩,⟨(R u90 Z1334 90),Z5992,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2318,Z6691,Z2318,Z2318⟩,⟨(R u127 Z3045 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5015 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1508 22),Z6164,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2477 u44 44),(R (R Z6804 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3217,(R (R Z7545 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z719,(R (R Z5611 u36 36) u100 100),Z719,Z719⟩,⟨Z1912,Z6323,Z1912,Z1912⟩,⟨Z2645,(R Z6971 u94 94),Z2645,Z2645⟩,⟨Z3375,Z7752,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7841,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z5706,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2024,(R (R Z6375 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u49 Z2717 49),Z7036,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),(R (R Z5807 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2172,Z6540,Z2172,Z2172⟩,⟨(R u49 Z2914 49),(R Z7227 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z6047 u24 24) u88 88),Z1388,Z1388⟩,⟨Z2354,Z6730,Z2354,Z2354⟩,⟨(R u108 Z3105 108),(R Z7442 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z602,(R (R Z5128 u36 36) u100 100),Z602,Z602⟩,⟨(R Z1630 u24 24),Z6199,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),Z6872,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3252 127),(R Z7584 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z766 15),Z5736,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2065,(R Z6405 u94 94),Z2065,Z2065⟩,⟨Z2781,(R (R Z7087 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3763,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1168,Z5872,Z1168,Z1168⟩,⟨(R Z2212 u44 44),Z6579,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2961,Z7256,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u26 26),Z4917,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1423 90),Z6095,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2380,Z6756,Z2380,Z2380⟩,⟨(R u127 Z3151 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5156 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6227,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2570 113),Z6911,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),(R Z7633 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z917,(R (R Z5768 u36 36) u100 100),Z917,Z917⟩,⟨Z2110,(R Z6452 u94 94),Z2110,Z2110⟩,⟨(R u127 Z2840 127),Z7135,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),Z5970,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2281 108),Z6631,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u90 Z3004 90),(R (R Z7293 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z504 90),Z5000,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1490,Z6135,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6783,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z691,(R (R Z5466 u36 36) u100 100),Z691,Z691⟩,⟨(R (R Z1814 u97 97) u100 100),Z6283,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2608 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3316,Z7672,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z172,Z3666,Z172,Z172⟩,⟨(R u20 Z978 20),(R (R Z5789 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2144,(R Z6499 u94 94),Z2144,Z2144⟩,⟨(R Z2884 u24 24),(R (R Z7188 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z400 u88 88),Z3875,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1338 90),Z6000,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2328,Z6703,Z2328,Z2328⟩,⟨(R u127 Z3056 127),Z7360,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5019 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),Z6174,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u108 Z2492 108),Z6816,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3226 u94 94),(R (R Z7550 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5616 u36 36) u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6344,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u20 Z2665 20),Z6979,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3394,Z7758,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R (R Z5712 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2029,(R (R Z6387 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u113 Z2732 113),Z7045,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1084 22),(R (R Z5812 u38 38) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u108 Z2176 108),Z6548,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2929 49),(R Z7238 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4865 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z6058 u94 94),Z1393,Z1393⟩,⟨Z2361,(R Z6737 u94 94),Z2361,Z2361⟩,⟨(R u108 Z3109 108),Z7470,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5138 u36 36) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1655 u94 94),Z6204,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2542 49),Z6881,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z7593,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6412,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7092 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5886,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2219 108),Z6591,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2977,Z7274,Z2977,Z2977⟩⟩,⟨⟨Z489,Z4955,Z489,Z489⟩,⟨(R u90 Z1433 90),Z6104,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2387,Z6761,Z2387,Z2387⟩,⟨(R u127 Z3162 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5160 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,(R (R Z6240 u24 24) u88 88),Z1783,Z1783⟩,⟨(R u113 Z2574 113),Z6916,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3273 63),(R Z7639 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z943 u17 17),(R (R Z5772 u36 36) u100 100),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2121,Z6460,Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z7160,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3847,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1317 90),Z5978,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6647,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u90 Z3009 90),(R (R Z7308 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z513 15),Z5004,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1494 u94 94),Z6143,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6793 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,(R (R Z7528 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z702,(R (R Z5598 u36 36) u100 100),Z702,Z702⟩,⟨Z1885,(R (R Z6294 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u113 Z2622 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z7684,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3691,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z985 20),(R (R Z5793 u38 38) u102 102),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2154,(R Z6511 u94 94),Z2154,Z2154⟩,⟨Z2891,(R (R Z7203 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1343,Z6015,Z1343,Z1343⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,(R (R Z5024 u38 38) u102 102),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6179 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2504,(R Z6829 u94 94),Z2504,Z2504⟩,⟨(R u63 Z3234 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5654 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1983,(R (R Z6354 u24 24) u88 88),Z1983,Z1983⟩,⟨(R Z2694 u100 100),(R Z6990 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3408,Z7766,Z3408,Z3408⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35267 ok35267)
