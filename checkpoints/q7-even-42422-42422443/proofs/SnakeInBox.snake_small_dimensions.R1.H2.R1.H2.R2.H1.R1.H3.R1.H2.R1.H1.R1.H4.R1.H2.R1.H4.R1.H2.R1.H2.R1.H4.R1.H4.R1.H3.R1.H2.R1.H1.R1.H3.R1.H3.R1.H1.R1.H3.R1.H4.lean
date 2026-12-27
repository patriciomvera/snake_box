import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s30549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 6510092321) (lf 9297978751853001097240) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 1044909887320743944) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 103366038880306) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 882803389875388466) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621024313) (lf 882806688208945208) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 7084387489496965791790) (lf 2039993) (lf 2039993)) (node (lf 68725987057755) (lf 129751499767816) (lf 68725987057755) (lf 68725987057755)) (lf 115457138689183988937637950)) (node (node (lf 12550643867) (lf 1135026965952036954) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 113262583201856) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 103364025614356) (lf 16040911015) (lf 16040911015)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297806) (lf 828743701672427540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 129754720993336) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 12416606357) (lf 9298239962830412316700) (lf 12416606357) (lf 12416606357)) (node (lf 16443416773) (lf 1004413780731969604) (lf 16443416773) (lf 16443416773)) (node (lf 8389615731) (lf 945857082992246840) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537345173) (lf 981891933365026870) (lf 10537345173) (lf 10537345173)) (node (lf 7010609527555859234970) (lf 9298113871936450363438) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 9002956938666584981512) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569)) (node (node (lf 85837127537679366701088780) (lf 95667175669776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027664488512300269574) (lf 9298239982621621616704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 7305757411287486660628) (lf 1925227) (lf 1925227)) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 1908873) (lf 837755296490553372) (lf 1908873) (lf 1908873)) (node (lf 132505178595473) (lf 860288695306485802) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936103172250681444) (lf 127556503011396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361882121) (lf 954870333587488792) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520901268) (lf 1080966172666970156) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798001593970114710) (lf 1062960569982378058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7453376426261984362564) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 13087801408) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696767532) (lf 123157516910646) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 12987084341976450596896) (lf 108861046964236) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17248952545)) (node (node (lf 846764701413179532) (lf 9150593946049359642640) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7181393995) (lf 123159932829786) (lf 7181393995) (lf 7181393995)) (node (lf 7315742765) (lf 8707628905994274553894) (lf 7315742765) (lf 7315742765)) (lf 3326259))) (node (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 100066027552796) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 13557555274) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896983) (lf 134154378182736) (lf 7986896983) (lf 7986896983))) (node (node (lf 936828446616682632) (lf 1080971123422527516) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279136281) (lf 16107044908) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354475966616) (lf 6936642379230459625480) (lf 136354475966616) (lf 136354475966616)) (node (lf 141304224719085) (lf 1098989367538188362) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893321) (lf 1008919579315667022) (lf 10268893321) (lf 10268893321)) (node (lf 516143) (lf 8855301948771138011194) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 882782498953134092) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 1564827) (lf 927825091356885016) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 9298167936022699835476) (lf 7315480645) (lf 7315480645)) (node (lf 7449731119) (lf 107763548586026) (lf 7449731119) (lf 7449731119)) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3408207) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 8855274908481676066840) (lf 15100813469) (lf 15100813469)) (node (lf 43435743043599) (lf 12818939916) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 11946131506) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3020005381) (lf 3359103) (lf 3020005381) (lf 3020005381)) (node (lf 11289920813158002606098) (lf 123155772080156) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 46734814781461) (lf 936853738202202168) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 7674737348549831868472) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220629) (lf 981891932828155950) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 105564793733166) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294557) (lf 7305739390291907379208) (lf 51133398294557) (lf 51133398294557)) (lf 2105567)) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 123158187999296) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 114359142055956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 12282290311) (lf 7822347312344609701912) (lf 12282290311) (lf 12282290311)) (node (lf 6510223439) (lf 81370236551188) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 111063291478076) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 981891930814890000) (lf 9731956875) (lf 9731956875)) (node (lf 16443220147) (lf 1116988373152940076) (lf 16443220147) (lf 16443220147)) (node (lf 1098995421161226388) (lf 107758515617860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255332411) (lf 8707908139066776682552) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9298239972726016966702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 81373255860236) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 85837127663781805736230924) (lf 105562780467216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 119860592590926) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 9002857866071852417044) (lf 7181262891) (lf 7181262891)) (lf 3457325))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841543503883) (lf 954848888547016732) (lf 25841543503883) (lf 25841543503883)) (node (lf 131955422773392) (lf 945860936517435434) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712114419) (lf 127556637229126) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389081661512728588) (lf 1116999920173121560) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 927847081589604396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950551) (lf 1062964968028889170) (lf 16711950551) (lf 16711950551)) (node (lf 68727329366109) (lf 8707773037675025088580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 14228676692) (lf 31337759301653) (lf 31337759301653)) (node (lf 139101174472891) (lf 7822347328837284118582) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 127552744914956) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 778273) (lf 6862891440528599253016) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 131956428636256) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389500973) (lf 108862791794726) (lf 8389500973) (lf 8389500973)) (lf 3211577))) (node (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 13959422032) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130775) (lf 15570108508) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 107214597963820) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1008922871206674476) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 9002677715489687502856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 1099005860212703324) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805780617) (lf 981901280086278228) (lf 10805780617) (lf 10805780617)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8707773006888699510796) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 1564815) (lf 1134990677302935576) (lf 1564815) (lf 1564815)) (node (lf 7315480589) (lf 9298240000213807661152) (lf 7315480589) (lf 7315480589)) (node (lf 16175194319) (lf 11409260586) (lf 16175194319) (lf 16175194319)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 8265006119719660945432) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967755) (lf 76972190040076) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419314385) (lf 103366441533496) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85771571798154) (lf 3539327) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308953267) (lf 8043735265026314502172) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045589) (lf 1062950674377728056) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283625) (lf 7674755362948341383224) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046451145187346) (lf 878304194132918326) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94902964506261946789871642) (lf 113261375242286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321749) (lf 8707709954294892953608) (lf 6510321749) (lf 6510321749)) (lf 2056383)) (node (node (lf 1286173) (lf 83572547584016) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 129752305074196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 9150539907251877609496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412305) (lf 12819152934) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 127555966140476) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 878287699444989976) (lf 11745222795) (lf 11745222795)) (node (lf 1548473) (lf 954863182198259756) (lf 1548473) (lf 1548473)) (node (lf 12618104422856248672278) (lf 1062972120760156228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 882808887232200764) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 963877535123947578) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 9297996782744185028662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 93467883945996) (lf 1827035) (lf 1827035)) (lf 8657838145)) (node (node (lf 88521223348365) (lf 116557896908816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 119860995244116) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 8707745989688981749780) (lf 15906726059) (lf 15906726059)) (lf 3457327))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 1134992876326191132) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 12348809272) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 13556744266) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059469) (lf 878301993364799516) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 1080969471201902636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239449) (lf 1099005865245966440) (lf 15101239449) (lf 15101239449)) (node (lf 114852675792889672658419804) (lf 1062957271447470148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338296188937) (lf 16107044899) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559197) (lf 9298113876334496874550) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 7231952416195958210572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 778255) (lf 8264843990133075312664) (lf 778255) (lf 778255)) (node (lf 1053955576127045770) (lf 138554572243056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 7305739406784581795878) (lf 138554573168874) (lf 138554573168874)) (lf 3440955))) (node (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 8855274910680699322396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 778332) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 116561319460908) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 1080987063388209196) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855771) (lf 8707628889501600137224) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609204256956)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 8265096210403906191418) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 7231871355800711905300) (lf 7047274567) (lf 7047274567)) (lf 3195157)) (node (node (lf 2214830097) (lf 95667712540696) (lf 2214830097) (lf 2214830097)) (node (lf 7315628113) (lf 860280996443275272) (lf 7315628113) (lf 7315628113)) (node (lf 16040911055) (lf 7674647268860702900266) (lf 16040911055) (lf 16040911055)) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 113259898847256) (lf 352291) (lf 352291)) (node (lf 131405666967695) (lf 765693306889125908) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731837136) (lf 114361557975096) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1171471) (lf 107212047745040) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 8265123215508996046876) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443416787) (lf 1062952873400721468) (lf 16443416787) (lf 16443416787)) (node (lf 17249018089) (lf 9002920936257845018680) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268876947) (lf 13087719478) (lf 10268876947) (lf 10268876947)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 8707745983091911983112) (lf 6510321693) (lf 6510321693)) (lf 1958079)) (node (node (lf 51129237020685) (lf 9664036880) (lf 51129237020685) (lf 51129237020685)) (node (lf 14228693186) (lf 8855446067257749012544) (lf 14228693186) (lf 14228693186)) (node (lf 16175145191) (lf 7231952420594004721684) (lf 16175145191) (lf 16175145191)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 12416508041) (lf 9150593950447406153752) (lf 12416508041) (lf 12416508041)) (node (lf 7583965201) (lf 1044926379995160614) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 111063828348996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 878304192119652376) (lf 13892968591) (lf 13892968591)) (node (lf 16443187349) (lf 864793387331960876) (lf 16443187349) (lf 16443187349)) (node (lf 14430134423) (lf 1062958370959122502) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 8707773033276978577468) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 8855301946572114755638) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695248) (lf 97865930522636) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 17249050817)) (node (node (lf 720662262378037388) (lf 131951059927056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 138552693194836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1044916484390486036) (lf 16846250155) (lf 16846250155)) (lf 3195187))) (node (node (node (lf 10268778631) (lf 3285391) (lf 10268778631) (lf 10268778631)) (node (lf 128655344099466) (lf 8264925057125391384604) (lf 128655344099466) (lf 128655344099466)) (node (lf 102158438020456222141603906) (lf 13154115652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 115462680232016) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114909770817677) (lf 954870333855924252) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 14227767340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159665344664) (lf 6936606350433440595976) (lf 123159665344664) (lf 123159665344664)) (node (lf 114852565098911132447113276) (lf 9003074065242245660740) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330428900450345598984) (lf 16913031292) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1135012671898730652) (lf 9298239977124063477814) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891)) (lf 3383707)) (node (node (lf 1319055) (lf 819738698689380376) (lf 1319055) (lf 1319055)) (node (lf 6241787979) (lf 8265105228598277226574) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 7674737338654227218470) (lf 1957999) (lf 1957999)) (lf 3178813))) (node (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 8265006121918684200988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 15839256684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 7674692312553558081592) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 131954482479148) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 1135043453861691436) (lf 1581241) (lf 1581241)) (node (lf 1126021967331803290) (lf 107761266884616) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1056863)) (node (node (lf 3959644171) (lf 1135024766928781398) (lf 3959644171) (lf 3959644171)) (node (lf 1153027620231151800) (lf 8855446063959214129210) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 7231889370199221420052) (lf 16577798375) (lf 16577798375)) (lf 3375385)) (node (node (lf 4362346521) (lf 6863008534118911098904) (lf 4362346521) (lf 4362346521)) (node (lf 6241689613) (lf 860290892048072712) (lf 6241689613) (lf 6241689613)) (node (lf 1974385) (lf 8707746001783609655338) (lf 1974385) (lf 1974385)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 7084387477402337886232) (lf 10805813401) (lf 10805813401)) (node (lf 44535523139655) (lf 1062924286098661384) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 107764085456946) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1946296333) (lf 3416479) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 116558702215196) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 97862910967858) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 8707746009480191049784) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161240211) (lf 927848737299611694) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 7822257252446690033710) (lf 16711622809) (lf 16711622809)) (node (lf 53332555816989) (lf 134149546344456) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 131951596797976) (lf 12282355879) (lf 12282355879)) (node (lf 8781650092566125265038) (lf 846758098034458644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 134152767569976) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 927848735286345744) (lf 5301723147) (lf 5301723147)) (node (lf 16443187379) (lf 864786790262095916) (lf 16443187379) (lf 16443187379)) (node (lf 14295802005) (lf 936856481008582724) (lf 14295802005) (lf 14295802005)) (node (lf 8389615723) (lf 9002956965054864048184) (lf 8389615723) (lf 8389615723))) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150620029098) (lf 8855446057362144362542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1062924286098636808) (lf 8389369885) (lf 8389369885)) (lf 8658067553)) (node (node (lf 85837127663781805736280084) (lf 100065222246416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 9298276011418640646208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 7453331363877431509012) (lf 7449976939) (lf 7449976939)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 127555698213000) (lf 864776894657429532) (lf 127555698213000) (lf 127555698213000)) (node (lf 132506252353681) (lf 860290894329774122) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724918087124272316500) (lf 129755526299716) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 963877532842246168) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 1062972121162809418) (lf 15101255893) (lf 15101255893)) (node (lf 68727732084845) (lf 8707755023276515573828) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 954870336271843392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11658900734477227884572) (lf 131953610063926) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 17248821457) (lf 111060070252556) (lf 17248821457) (lf 17248821457)) (lf 17248952513)) (node (node (lf 270363) (lf 9150666003643397701648) (lf 270363) (lf 270363)) (node (lf 58829174300683) (lf 131956025983066) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389533805) (lf 97867675353126) (lf 8389533805) (lf 8389533805)) (lf 3359031))) (node (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 7822239228152575868956) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 13556768842) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 14093615186) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 1116999920441557020) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524816023577) (lf 16643981356) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 1062963868517236816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393367) (lf 1080977173353726030) (lf 12416393367) (lf 12416393367)) (node (lf 1581247) (lf 9150449853951027707962) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 8560172032700990390284) (lf 7852597349) (lf 7852597349)) (lf 3375377)) (node (node (lf 1826971) (lf 954846689523761176) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 8265123247394833252438) (lf 5033730061) (lf 5033730061)) (node (lf 110620845065368920025317422) (lf 111062083518506) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408193)))) (node (node (node (node (lf 548875) (lf 3457359) (lf 548875) (lf 548875)) (node (lf 10805780625) (lf 9150422813661565763608) (lf 10805780625) (lf 10805780625)) (node (lf 100949364644900102929465358) (lf 9396019212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 127555295051826) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3020136461) (lf 3383707) (lf 3020136461) (lf 3020136461)) (node (lf 11289920815357025861650) (lf 131951865233436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158293) (lf 101161445851192) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 7748524324844804292664) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190509587) (lf 1008913530592428078) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 8265006131814288850990) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 7231970428395444469768) (lf 8389369947) (lf 8389369947)) (lf 2105535)) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 115458653700116) (lf 1908841) (lf 1908841)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3539291) (lf 1006706695) (lf 1006706695)) (node (lf 15503646887) (lf 8855364980474223640600) (lf 15503646887) (lf 15503646887)) (node (lf 7583965263) (lf 1044940126843371540) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 114361826410556) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 9731956871) (lf 9731956871)) (node (lf 1466517) (lf 837769590141796396) (lf 1466517) (lf 1466517)) (node (lf 1761367) (lf 1044942878508122180) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 9003056044246666379320) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 13087752250) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 7084387493895012302902) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 7231790286609372577804) (lf 778327) (lf 778327)) (lf 8658034753)) (node (node (lf 86322065875085) (lf 7822284257551779889168) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 123159127523406) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 7453367392674450538516) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 13745036271621) (lf 13745036271621)) (node (lf 58827026571307) (lf 1008892084880769052) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080987069898670224) (lf 1044940128319766570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104664576213) (lf 129755660517446) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389081661512728584) (lf 1135014318682636312) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 954868679756480556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255833) (lf 129749620613212) (lf 15101255833) (lf 15101255833)) (node (lf 68727329366077) (lf 8707800059272789360708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759301641) (lf 14362894422) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107357) (lf 8265096208204882935862) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 129751768203276) (lf 942181) (lf 942181)) (lf 3195139)) (node (node (lf 221207) (lf 7084252369413516525592) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 136354475212896) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630630956) (lf 114360350015526) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3277113))) (node (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 102265050841116) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410819158163) (lf 14094426194) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130743) (lf 15838576732) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 107214866432044) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 1080980466318344236) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 93467615510536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 1099008059235991644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416458905) (lf 1008922877850550356) (lf 12416458905) (lf 12416458905)) (node (lf 1581121) (lf 136351925076026) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 936825694481678348) (lf 7852564549) (lf 7852564549)) (lf 3490065)) (node (node (lf 8191210140627507527822) (lf 6715398552731947221016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787973) (lf 9298276037806919712880) (lf 6241787973) (lf 6241787973)) (node (lf 16175194287) (lf 127554758180906) (lf 16175194287) (lf 16175194287)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3195219) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 8855301930079440338968) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300559) (lf 1062926485121916940) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107210014928) (lf 107764488110136) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9664831626) (lf 1597475) (lf 9664831626) (lf 9664831626)) (node (lf 12550824083) (lf 8265096193911231774748) (lf 12550824083) (lf 12550824083)) (node (lf 64327135043605) (lf 891816086688284732) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018101) (lf 7748542339243313807416) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981044251920580612) (lf 878307492667850806) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 116559910174766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 9002857859474782650376) (lf 68725987057749) (lf 68725987057749)) (lf 2023663)) (node (node (lf 33537051025429) (lf 8264825971336519286800) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 134150351650836) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 1515687) (lf 9298113859841822457880) (lf 1515687) (lf 1515687)) (node (lf 62127843434513) (lf 882796792805621798) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 129754989428796) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 107212584615960) (lf 13892706443) (lf 13892706443)) (node (lf 16443220153) (lf 1008906378532012076) (lf 16443220153) (lf 16443220153)) (node (lf 12618104422856248573974) (lf 108864469696582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 8707746011679214305340) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 981891933633462330) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 105565330604086) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 6567806579146423091212) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 103914654638221) (lf 117657408552976) (lf 103914654638221) (lf 103914654638221)) (node (lf 963883583311200390) (lf 123159530176596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 909808494763917332) (lf 16040943819) (lf 16040943819)) (lf 3506479))) (node (node (node (lf 1188963496839159814) (lf 3342697) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102266259726474) (lf 7084333436405832597532) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618231379) (lf 12819333180) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582645) (lf 127556905664586) (lf 16980582645) (lf 16980582645))) (node (node (lf 114908697059465) (lf 878304192388087836) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 1116998268757737516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711852185) (lf 5460866824533992112136) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419772) (lf 1098986069003305028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330320810210796666888) (lf 16107044931) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123837) (lf 8855446061760190873654) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 7453313345080875483148) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 86441664369572614215221262) (lf 8855139800492854706200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173196812426) (lf 138555109113976) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16108069098) (lf 7748515307749944885286) (lf 16108069098) (lf 16108069098)) (lf 3473723))) (node (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 1826908) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 117660831105068) (lf 5570453523) (lf 5570453523)) (node (lf 12416639129) (lf 1117015860944044076) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868874) (lf 97865662087176) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1056891)) (node (node (lf 3959660571) (lf 981902379597906006) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 9298113878533520130106) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 7748380189865518874644) (lf 7047274535) (lf 7047274535)) (lf 3277077)) (node (node (lf 4362346525) (lf 8264925054926368129048) (lf 4362346525) (lf 4362346525)) (node (lf 6241787917) (lf 12818907144) (lf 6241787917) (lf 6241787917)) (node (lf 16040911023) (lf 7674674290458467172394) (lf 16040911023) (lf 16040911023)) (lf 3260741)))) (node (node (node (node (lf 106662426919046) (lf 3359063) (lf 106662426919046) (lf 106662426919046)) (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 12819005460) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731804368) (lf 115461069619256) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 1140973579) (lf 1140973579)) (node (lf 1089973376620322962) (lf 9298140883638609985564) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14295916693) (lf 1062952873400983612) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 7748569360841078079544) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537312403) (lf 927848737836482614) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 138550143057966) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 9002893888271801679880) (lf 68725987057693) (lf 68725987057693)) (lf 9445859000902036996286)) (node (node (lf 51131384569877) (lf 954842291477250064) (lf 51131384569877) (lf 51131384569877)) (node (lf 14228693186) (lf 9150593972437638709312) (lf 14228693186) (lf 14228693186)) (node (lf 16712016103) (lf 7748461254658811691028) (lf 16712016103) (lf 16712016103)) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 9150666008041444212760) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192721) (lf 1062940778773078054) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 114362363281476) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 878307490654584856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548437) (lf 12482723884) (lf 1548437) (lf 1548437)) (node (lf 16577650887) (lf 1098987173548294214) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 9002956967253887303740) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1135014320964337722) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 9298023804341949300790) (lf 68723839311917) (lf 68723839311917)) (node (lf 12986944728738600452128) (lf 101164465455116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17249018097)) (node (node (lf 846764701413228692) (lf 136349106503696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1663051) (lf 119861129461846) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1062930883168403476) (lf 15772246187) (lf 15772246187)) (lf 3227955))) (node (node (node (lf 10268844169) (lf 3375473) (lf 10268844169) (lf 10268844169)) (node (lf 1053944579064422538) (lf 9297942725255005323292) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102157552558725185994768402) (lf 14966882372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 13959397456) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 963877533110681628) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515577) (lf 14362001452) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227672) (lf 630578720796672008) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792886373586534460) (lf 936859779342139466) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345582600) (lf 954876383787122766) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 532543) (lf 9298276005921082507318) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 846753701934104588) (lf 1925315) (lf 1925315)) (lf 3178761)) (node (node (lf 1564833) (lf 837753097467297816) (lf 1564833) (lf 1564833)) (node (lf 7315529803) (lf 8265123242996786741326) (lf 7315529803) (lf 7315529803)) (node (lf 7584211023) (lf 9002956955159259398182) (lf 7584211023) (lf 7584211023)) (lf 3277117))) (node (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 8855301932278463594524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 15838576735) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440295481) (lf 7748479288848530505784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 136352529055788) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 7084369475098456277038) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956382669815962) (lf 108860778528776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007735)) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 9298167921729048674362) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 765693306687799316) (lf 15638257863) (lf 15638257863)) (lf 3424537)) (node (node (lf 6509830169) (lf 100065759117336) (lf 6509830169) (lf 6509830169)) (node (lf 7315431437) (lf 882780300131205128) (lf 7315431437) (lf 7315431437)) (node (lf 62129856946281) (lf 7748524317148222898218) (lf 62129856946281) (lf 62129856946281)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 102264782405656) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806791) (lf 1098983321566609416) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192107241) (lf 108863597101106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020038157) (lf 3506557) (lf 3020038157) (lf 3020038157)) (node (lf 11289668611578869858322) (lf 117658213859356) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995624981) (lf 1044940128856637490) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 9002893914660080746552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 954870335063883822) (lf 14161436819) (lf 14161436819)) (node (lf 12953526425) (lf 9150422825756193669166) (lf 12953526425) (lf 12953526425)) (node (lf 6241869909) (lf 6936777487219280986120) (lf 6241869909) (lf 6241869909)) (lf 2105591)) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 117660629778496) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 108861583835156) (lf 16577781927) (lf 16577781927)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 136349643374616) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 882786897200971796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 107764756545596) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 954870333050617872) (lf 5301723143) (lf 5301723143)) (node (lf 1548467) (lf 11677319212) (lf 1548467) (lf 1548467)) (node (lf 16443416725) (lf 1004417079266902084) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 1062950674377703480) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 1080971125167358006) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 9150593962542034059310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 1098953083654471688) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8658067521)) (node (node (lf 85837127663781805736280076) (lf 7822239221555506102288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 116562057658446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 7748479269057321205780) (lf 7315742795) (lf 7315742795)) (lf 3260715))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 10469343260) (lf 1400875) (lf 1400875)) (node (lf 131956429430990) (lf 909832139498405930) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936101522781798484) (lf 134153572876356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907356971112272592904) (lf 981891931351760920) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 1135009369000722476) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711868629) (lf 1044949469739343952) (lf 16711868629) (lf 16711868629)) (node (lf 70926889558125) (lf 7748542345840383574084) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1253401) (lf 1116999922857476160) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 136351656640566) (lf 12953559227) (lf 12953559227)) (node (lf 15101206689) (lf 114358605185036) (lf 15101206689) (lf 15101206689)) (lf 17248821441)) (node (node (lf 270359) (lf 6420169582758764707864) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 136354072559706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 103365233573926) (lf 68727060930605) (lf 68727060930605)) (lf 3424567))) (node (node (node (lf 2885804043) (lf 3539313) (lf 2885804043) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 9150404801462079504412) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605092925651) (lf 14966931530) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 129756465823826) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 1135014318951071772) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1405158271937331224) (lf 16912449580) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 51133398278219) (lf 7748299118475156291592) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 1062964968028864594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520954912905) (lf 1135020368882270286) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 9298023806540972556346) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181)) (lf 3408145)) (node (node (lf 1237135) (lf 1008889885857513496) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 9298167937122211463254) (lf 7315628107) (lf 7315628107)) (node (lf 16175194347) (lf 114360618450986) (lf 16175194347) (lf 16175194347)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 9297996766251510611992) (lf 12953329817) (lf 12953329817)) (node (lf 100949364644900102929432590) (lf 882782499154460684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 129754318340146) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86321394720907) (lf 3408255) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550856883) (lf 136349911810076) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045637) (lf 1044940129259290680) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 8560181064089500958776) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 1080971124630487086) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 8855301942174068244526) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 7453331357280361742344) (lf 6241869853) (lf 6241869853)) (lf 2056439)) (node (node (lf 14698373275) (lf 6420151563962208682000) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 9932865556) (lf 66528037642343) (lf 66528037642343)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3178845) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 8265096191712208519192) (lf 15503515783) (lf 15503515783)) (node (lf 5436465169) (lf 1044916484390510612) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 115461338054716) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 11745239183) (lf 11745239183)) (node (lf 2007219) (lf 864791188308672556) (lf 2007219) (lf 2007219)) (node (lf 65426781003847) (lf 1044942872669577284) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 7453367414664683094076) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 927848738104918074) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 102266795671606) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 6272640659568023879692) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 103914386186389) (lf 8265006115321614434320) (lf 103914386186389) (lf 103914386186389)) (node (lf 127007486173319) (lf 131955220676686) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 882786896999645204) (lf 16846266603) (lf 16846266603)) (lf 3408175))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 1080949679992438812) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069898670224) (lf 12819251250) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980549875) (lf 134153707094086) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512712200) (lf 107212853051420) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418983) (lf 981890277923356716) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711868569) (lf 1062977068226936936) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 945863680062013508) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143619751945) (lf 14631329882) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091067) (lf 8855392018564662329398) (lf 16980091067) (lf 16980091067)) (node (lf 827427) (lf 134149814779916) (lf 827427) (lf 827427)) (lf 3219847)) (node (node (lf 221199) (lf 85772107743256) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 138553498501216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 129753513033766) (lf 139104396091627) (lf 139104396091627)) (lf 3359035))) (node (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 7822257242551085383708) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133604958691475) (lf 14093639762) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880279) (lf 16375513180) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812111379) (lf 1597484) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 1135023662652096556) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855819) (lf 7231889363602151653384) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606910140) (lf 9003074085033454960744) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416393353) (lf 1080980471888609364) (lf 12416393353) (lf 12416393353)) (node (lf 11806208975238779568160) (lf 138550948364346) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 1062926485121892364) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 1318945) (lf 6862972505321892069400) (lf 1318945) (lf 1318945)) (node (lf 7315529797) (lf 666607518017028104) (lf 7315529797) (lf 7315529797)) (node (lf 16040943823) (lf 129753781469226) (lf 16040943823) (lf 16040943823)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 9150449835259330035736) (lf 15101075617) (lf 15101075617)) (node (lf 131405666967751) (lf 1062972117002059788) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837160) (lf 108863999754296) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10470137994) (lf 878285499884830736) (lf 10470137994) (lf 10470137994)) (node (lf 16308986035) (lf 8855392004271011168284) (lf 16308986035) (lf 16308986035)) (node (lf 12544200348022960848916) (lf 103360469106748) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114409) (lf 909828285973217336) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182981046450943836164) (lf 12214255651) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 7748515291257270468616) (lf 53332555767837) (lf 53332555767837)) (lf 2023615)) (node (node (lf 33537319477269) (lf 85771570872336) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940565910645915652) (lf 9150539929242110165056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311524) (lf 801722103706828820) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 1368201) (lf 9298140881439586730008) (lf 1368201) (lf 1368201)) (node (lf 7584096337) (lf 936839988334166054) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 134153036005436) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 11745222791) (lf 11745222791)) (node (lf 1515669) (lf 1116992771199516716) (lf 1515669) (lf 1515669)) (node (lf 14430134471) (lf 108858027245638) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 9002893916859104002108) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 1008913531397734458) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860077) (lf 7822284278442500816950) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 6789167508031340363788) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 103914386137229) (lf 119856431841296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 131955623329876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 8707773011286746021908) (lf 16040943787) (lf 16040943787)) (lf 3522863))) (node (node (node (lf 1188963496839159812) (lf 3178861) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 128655344124075) (lf 95667980976156) (lf 128655344124075) (lf 128655344124075)) (node (lf 47834460741651) (lf 12617244732) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114389) (lf 129755928952906) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520417976457) (lf 13087506460) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 1135012667535654956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950489) (lf 6272523563778688778248) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658288700) (lf 8707908145663846449220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598996) (lf 16107724912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 9150593966940080570422) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 7748461250260765179916) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 1319067) (lf 9150287705672744402968) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 8265096221399022469198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913375466) (lf 8707745999584586399782) (lf 16913375466) (lf 16913375466)) (lf 3506491))) (node (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056162730178) (lf 15570821224) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 7231970454783723536440) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 119859854393388) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1135030259721961516) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 101164197019656) (lf 999919527894007962) (lf 999919527894007962)) (lf 1056887)) (node (node (lf 6107144219) (lf 1008923977362178134) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 8265105217603160948794) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 9002758786880050085908) (lf 6912794663) (lf 6912794663)) (lf 3293461)) (node (node (lf 6509830173) (lf 8855220865286147522584) (lf 6509830173) (lf 6509830173)) (node (lf 7315529741) (lf 9127583752) (lf 7315529741) (lf 7315529741)) (node (lf 16040714415) (lf 7305793452179133595690) (lf 16040714415) (lf 16040714415)) (lf 3293509)))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 9932890132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011597586640) (lf 12348784696) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 1140973575) (lf 1140973575)) (node (lf 12685090995) (lf 8855446047466539712540) (lf 12685090995) (lf 12685090995)) (node (lf 117112149942421) (lf 891820484734795844) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812360888) (lf 8560226100085774745656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670547) (lf 954870335600754742) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109979) (lf 8265096203806836424750) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 909801897694150664) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 51131384569869) (lf 1008885487811002384) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 828743701471100948) (lf 16712081641) (lf 16712081641)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 1515657) (lf 9298239960631389061144) (lf 1515657) (lf 1515657)) (node (lf 132506252353743) (lf 12819185706) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867123) (lf 115461874925636) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 2007229) (lf 954865381221548076) (lf 2007229) (lf 2007229)) (node (lf 14430036119) (lf 1004417079669555274) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 1062952873400959036) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 12885426211) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 113261912113206) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 103363488743436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 846764701413228684) (lf 138548129792016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6107553867) (lf 123159664394326) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023324234301610) (lf 9003056024455457079316) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277107))) (node (node (node (lf 83572548509830) (lf 3408241) (lf 83572548509830) (lf 83572548509830)) (node (lf 33538124898317) (lf 6863008536317934354460) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 13289119814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 127557308317776) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 981891931620196380) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 14630469676) (lf 35737953558553) (lf 35737953558553)) (node (lf 136353804877976) (lf 8707493781512778776584) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067245805) (lf 945866978596896842) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122774184073) (lf 963883583041880142) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 105565599039546) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 7453367388276404027404) (lf 1990851) (lf 1990851)) (lf 3211529)) (node (node (lf 1269911) (lf 864774695634173976) (lf 1269911) (lf 1269911)) (node (lf 5436432397) (lf 8265123246295321624660) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 101166478721066) (lf 7584210991) (lf 7584210991)) (lf 3326269))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9150449837458353291292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 16376127604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 7453367412465659838520) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 100067235512366) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 114358336749576) (lf 53332555817045) (lf 53332555817045)) (lf 1007727)) (node (node (lf 10537361555) (lf 1080983770423492698) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 9298239979323086733370) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 97866467393556) (lf 15638257831) (lf 15638257831)) (lf 3490073)) (node (node (lf 4362346513) (lf 8264961083723387158552) (lf 4362346513) (lf 4362346513)) (node (lf 7315628045) (lf 74773166784520) (lf 7315628045) (lf 7315628045)) (node (lf 62129722695761) (lf 9002902914162754109482) (lf 62129722695761) (lf 62129722695761)) (lf 3260743))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 8264979098121896673304) (lf 12953329821) (lf 12953329821)) (node (lf 61028197556295) (lf 9395757068) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107217) (lf 114361155321906) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946263557) (lf 3539325) (lf 1946263557) (lf 1946263557)) (node (lf 11289920815357227327522) (lf 119857237147676) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135158341) (lf 891813887665029176) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7453376419664914595896) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184537) (lf 9297996778346138517550) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605909) (lf 801715506637062152) (lf 68725718605909) (lf 68725718605909)) (lf 2105583)) (node (node (lf 14698111123) (lf 1135030264486920288) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 119859653066816) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 111060607123476) (lf 15503777959) (lf 15503777959)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 138548666662936) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 891794096455729172) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 108864268189756) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 5301985295) (lf 5301985295)) (node (lf 12685041813) (lf 954858784151683116) (lf 12685041813) (lf 12685041813)) (node (lf 134704470204565) (lf 945863680263340100) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 1098979471933538360) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848893111279762) (lf 1116999922186387510) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9224227824150619963546) (lf 9150666020136072118318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 9003074032256896827400) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 85837127663780156267462668) (lf 102264245534736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768159698950) (lf 117661569302606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 846758099980615700) (lf 7315742763) (lf 7315742763)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 927827290380140572) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329751184) (lf 936853737262678058) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104933028083) (lf 114362497499206) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389073414974177288) (lf 1080971123154092056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 12885426220) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150809) (lf 115455097012306) (lf 14430150809) (lf 14430150809)) (node (lf 70926889558077) (lf 909834883042984004) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13745439023113) (lf 13826023502) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187741) (lf 138550679928886) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564843680) (lf 9395994636) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162371)) (node (node (lf 270351) (lf 6715317487938654404632) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 138553095848026) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 107763280150566) (lf 7584194605) (lf 7584194605)) (lf 3522871))) (node (node (node (lf 5033517067) (lf 3178869) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865949196) (lf 9297978754052024352796) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 118211795902611) (lf 13960208464) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 134154512400466) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155217544) (lf 107214061027372) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1405189058732695606) (lf 1135020364117164076) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 67626072629275) (lf 666607517815701512) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975724) (lf 1062977062656868444) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268876937) (lf 963886881576763476) (lf 10268876937) (lf 10268876937)) (node (lf 1564855) (lf 116560715481146) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 909804096717406220) (lf 7852630117) (lf 7852630117)) (lf 3440913)) (node (node (lf 1564823) (lf 1116976278525018136) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 9150666047623862812768) (lf 6241738765) (lf 6241738765)) (node (lf 16175194343) (lf 115460130095146) (lf 16175194343) (lf 16175194343)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 105563317338136) (lf 15100813465) (lf 15100813465)) (node (lf 114912858300615) (lf 1004410478438940684) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347153) (lf 134152364916786) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85771571798154) (lf 3506559) (lf 85771571798154) (lf 85771571798154)) (node (lf 12282388627) (lf 138548935098396) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 1044936275599810616) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130793) (lf 9002902921859335503928) (lf 16712130793) (lf 16712130793))) (node (node (lf 10182728842672787832836) (lf 1135014320159031342) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 9150449847353957941294) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605853) (lf 846751502910849032) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 8043618171440365453450) (lf 7084234350616960499728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 127553281785876) (lf 66528037642341) (lf 66528037642341)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3293533) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 8855392002071987912728) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 1062930883168428052) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 12617220156) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 13892722831) (lf 13892722831)) (node (lf 16443138197) (lf 12214255660) (lf 16443138197) (lf 16443138197)) (node (lf 47834326425623) (lf 1062957271447494724) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 7748515319844572790844) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 954870335869190202) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 7822257256844736544822) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 91268860657676) (lf 1843423) (lf 1843423)) (lf 8657969217)) (node (node (lf 103914386186381) (lf 113259361976336) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023044231) (lf 136353267253326) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 8560172037099036901396) (lf 15906726091) (lf 15906726091)) (lf 3440943))) (node (node (node (lf 1188959098322862084) (lf 3260777) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 1116978477548273692) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430928) (lf 12819300408) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662549) (lf 114362765934666) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 878297595318222876) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 1008911876090232876) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950549) (lf 1062977062656868447) (lf 16711950549) (lf 16711950549)) (node (lf 68726792364093) (lf 1044942872669552708) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 15033983072) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 9150539923744552026166) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 6936804511016068513804) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 188431) (lf 7822122132363240767512) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 136355548954736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168874) (lf 134151559610406) (lf 138554573168874) (lf 138554573168874)) (lf 3391803))) (node (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 8264979100320919928860) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 1564764) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 113262784528428) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1008923970718318636) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 7453250292487068925960) (lf 120410684874907) (lf 120410684874907)) (lf 1139548161054703804)) (node (node (lf 6789122479188201341064) (lf 1117009268907638868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705601592) (lf 8043735281518988918842) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 8707908114877520871436) (lf 7449944167) (lf 7449944167)) (lf 3178773)) (node (node (lf 2214830105) (lf 7084333434206809341976) (lf 2214830105) (lf 2214830105)) (node (lf 5436383245) (lf 747672311309844488) (lf 5436383245) (lf 5436383245)) (node (lf 16040943791) (lf 134151828045866) (lf 16040943791) (lf 16040943791)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3293523) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 9298023787849274884120) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 860280997248581652) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919587536) (lf 111063023042616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10470162573) (lf 878287698908119056) (lf 10470162573) (lf 10470162573)) (node (lf 102816619585683) (lf 9298113862040845713436) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916741) (lf 1044940129527726140) (lf 14295916741) (lf 14295916741)) (node (lf 16712114361) (lf 8707773031077955321912) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981046451145187332) (lf 12214362166) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399648939) (lf 131953073193006) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 882780299929878536) (lf 8389402717) (lf 8389402717)) (lf 1958111)) (node (node (lf 33537050976269) (lf 7822122127965194256400) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614018) (lf 9298113881832055013440) (lf 1614018) (lf 1614018)) (node (lf 136905372803303) (lf 6936804515414115024916) (lf 136905372803303) (lf 136905372803303)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 1908903) (lf 8855446045267516456984) (lf 1908903) (lf 1908903)) (node (lf 6510223377) (lf 91265841201190) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 108864805060676) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 2007225) (lf 1135007169977434156) (lf 2007225) (lf 2007225)) (node (lf 16577650899) (lf 1044943978019749958) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 909830484996472892) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 1080971125435793466) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 8265006136212335362102) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 7231889365801174908940) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 6936696433977169445004) (lf 123154966773776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 136353669906516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 945837291782946836) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 9731907719) (lf 3211631) (lf 9731907719) (lf 9731907719)) (node (lf 128654538793098) (lf 7822203199355556839452) (lf 128654538793098) (lf 128654538793098)) (node (lf 63228026216531) (lf 13154902084) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549845) (lf 134153975529546) (lf 16980549845) (lf 16980549845))) (node (node (lf 114908697043081) (lf 927848736091652124) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 13825065004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354475983060) (lf 76974940848136) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672121417788) (lf 9003056050843736145988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428896601853558792) (lf 16644595832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091037) (lf 9150666024534118629430) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 828739303424589836) (lf 1892547) (lf 1892547)) (lf 3482023)) (node (node (lf 1319063) (lf 9297861658262689251352) (lf 1319063) (lf 1319063)) (node (lf 5436432453) (lf 8043744299713359953998) (lf 5436432453) (lf 5436432453)) (node (lf 16913400045) (lf 9002893904764476096550) (lf 16913400045) (lf 16913400045)) (lf 3522875))) (node (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 7822284264148849655836) (lf 131403384971431) (lf 131403384971431)) (node (lf 8043744303020015894674) (lf 15570108511) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150697582724241866934) (lf 7453331383668640809016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 123158389325868) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 1117024657037197356) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331868826) (lf 103363220307976) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1056879)) (node (node (lf 3959644179) (lf 1080981571400237142) (lf 3959644179) (lf 3959644179)) (node (lf 869299194305118368) (lf 9298140900131284402234) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 93468420816916) (lf 16040927463) (lf 16040927463)) (lf 3326229)) (node (node (lf 2214797329) (lf 9150368770466037219352) (lf 2214797329) (lf 2214797329)) (node (lf 7315628101) (lf 860285394489851912) (lf 7315628101) (lf 7315628101)) (node (lf 8855513644349823500462) (lf 882798991627550762) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8191291231262545068174) (lf 801722103908155412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 127555697705016) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 878304191582781456) (lf 3154255887) (lf 3154255887)) (node (lf 1515699) (lf 9150593952646429409308) (lf 1515699) (lf 1515699)) (node (lf 134704470319253) (lf 909834883244310596) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 9002947957855609290808) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 963877534855512118) (lf 14295408787) (lf 14295408787)) (node (lf 138001260044443) (lf 8855392014166615818286) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 8707773004689676255240) (lf 6241820701) (lf 6241820701)) (lf 8658067577)) (node (node (lf 85835946946058649289785356) (lf 1080943082922672144) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504854511682) (lf 9150666030031676768320) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355549880550) (lf 9002839851673342902292) (lf 136355549880550) (lf 136355549880550)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 1908921) (lf 819740897712635932) (lf 1908921) (lf 1908921)) (node (lf 123709085573265) (lf 11409285162) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 13154091076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898509) (lf 927848735823216664) (lf 44531361898509) (lf 44531361898509)) (node (lf 2007189) (lf 1008908577555300396) (lf 2007189) (lf 2007189)) (node (lf 16577650839) (lf 111057050501194) (lf 16577650839) (lf 16577650839)) (node (lf 9298289549712696230074) (lf 8707908141265799938108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 12885450816) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 116560447045686) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095471648) (lf 107761535320076) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249018049)) (node (node (lf 846763051944411276) (lf 9150539902853831098384) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7181295691) (lf 131955757547606) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 93469628776486) (lf 1941613) (lf 1941613)) (lf 3309875))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 7084369465202851627036) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 13288333382) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 129756331606096) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674566190327676371080) (lf 1008913529384468508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023607) (lf 15033172012) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475983000) (lf 81372987424776) (lf 136354475983000) (lf 136354475983000)) (node (lf 139105067180221) (lf 1062960569982353482) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893333) (lf 981897981551394894) (lf 10268893333) (lf 10268893333)) (node (lf 516151) (lf 7822284280641524072506) (lf 516151) (lf 516151)) (node (lf 133056612319426) (lf 7674728317161321299980) (lf 133056612319426) (lf 133056612319426)) (lf 3293449)) (node (node (lf 1269903) (lf 10200907800) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 9150593983432754987092) (lf 6241738821) (lf 6241738821)) (node (lf 7449960527) (lf 103365502009386) (lf 7449960527) (lf 7449960527)) (lf 3350935))) (node (node (node (lf 24740152582155) (lf 3375485) (lf 24740152582155) (lf 24740152582155)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 16375513183) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 7748515317645549535288) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 878304193596047406) (lf 14161207443) (lf 14161207443)) (node (lf 1515673) (lf 9150404811357684154414) (lf 1515673) (lf 1515673)) (node (lf 6510321755) (lf 127552476479496) (lf 6510321755) (lf 6510321755)) (lf 909407)) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 9298276008120105762874) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 101165002326036) (lf 16040911047) (lf 16040911047)) (lf 3375389)) (node (node (lf 6509830161) (lf 8855256894083166552088) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285802479628) (lf 1044940126038065160) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577380161132323242088) (lf 101167015591986) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p30549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190c1ca8fff8fea21b26bac0ef1bad35c66b88d749ffb081c1be4ffb8eea21b22c2c5850afa1a727fcc5cd0abd3fde35986ad05353fd605a80b100350e561c183949fe70d9c335813505a93fc629387310a793fb66c68e2f032e351a6e9c32f1fd935ce35886ea88f30e4423c4d719ae235cc2498dd29ae3122c2438d709fdf0ce47f6c5151fc13fae1b480ad1e6d3fa60f9832f1fcf05cc0d14fe58e5214ac75d84531046209444588831066207429e81c509613f8e394851519b607d441f81a30f131fb43c44fe184023f8275dc17b0d56114c2744eb5841605ba6edc6b30645150629385409a1f179c2f2855e99cf0d9c09a82d099c320dc439c87510e5336e29381f50a2a14f2669cce119b6066c0ce8cd299b7339c0cb8cda99c3338466c81991a1d375e1c1802702263eb41ca44798c6e11e26bacd751bb612246eb4da99b523aec2448eb4942b39146c984891ccd11e6082847894172854505832d13cd3f8629387310a7a3d9c1b94fdf871e16ec2af4fd39fa62b4c1978ac2864b0d941924fdd83aa07740b74fdb9faa080c0ee81ba9fb303ec23d4fd78b0a160438d428984360a227eac20302dd3f4e199833916c53f461c880fb08f13f3e35983249ebf1cd47af4fcd8e720dea7e5c39108f13f262b8802f0b2a01447e3c8510ebf20c43af4fc5871a15ec1da47f986c608341a9837a8f571fe43d54fc3813e09ca193c365064d3f061b286b3064d3efe0c081bc9f7b16ec03c825884ff0da413f4fbb86c6081c1bb4d319a6234f412f8d4a9f7315942ca4fb784f635b62f985ef0abd35a610c806104990dfe3a2837e9abb35746b48d6107c235b26b4cd5d1ad20f7c6b24fb58aca0e527d9c23305aa08c26b4c3e51abb35a46b383f71ab93ec61f983ef07ba3b1a7d7c21900ce09323fac8310fe91dd641887749f5b1fdc3bbc7df0eed3eae2a985550d7d3ea61b18745042a0dea7d3c745042a0df27d2c5dd06c2027c138485d8e421a942e1850b0dae1804440888310b93e8e05680e29f430d547cfc73906f93e762ee85c50c013e6e39283709f33149c396843b0a7d3e5e108837c9f2b1edc3b74f939f021ccc38d4f7d84263df23dbc87b0f6d039e2e385c315e9038607381d901c13e4605780de85930d7c1644f8f8eba1fc27b2c35b1ec937c610c821b1be13e3603783ce9f17060c0bf83ce9f1314cc78b801b02fa07aa7c3c88b0f553e16293853f03423e0e41a878191061e027c0c6af0d5a157a7bfc2111efb02b40724f7b80de0f427bcce5f07c2393a7bbc5b7079a1ad42af4f7586c60dfa7b9c1cd01913dc635886ec9edf05d42754d5f87d20f846af44218a6a02e42104f6d80de0f4a234c6b508d213da7b5c5af0ba53da629382011eca14fc7b3c7e9107720f441d4f6584020dd27b1c0f500353d861b286bb1ebf179438d4f5d8a620d9435e871a9eb719443754f59842a0dfa0e0c0ad042203720dfc1bf03aa07027abc49301de04527aac57500620e923aec87d0eb93d4e2f586189ea31acc38d4f4f8e6a1b9a7a6c7490fdd3d2e36484910c893d2604781ab036207aa7a3c1b301aa023a7a2c6cb0c891d463a8886b0c890e5e33a814105a9059600b839682bb003c03480d700ba05940ae81ea9e87182c302871a9e83122c07881148ee707d40e9853d0f16222c419469190b21dca345c68b0d221c6a79fc1590d123cf63be883d10ed3cee2f486189e7307640eb827f0e260b5a79bc5eb04fd3cce35884f69b2f01b404747fb8b3e1a6634786990e3518761c787fa8c2f185c383861c8ff716ec03c83d087330e646d482b71b2d0e6615e82b11b3d03de35d8322800b00140018f3281eb03dc07a81ea84f3026405e804b013e0e6478d82790042007c6c1809300da025c0da8e251bc238fc15f82ab056a39147018e130ac61b3431187fb0cfe190479ac7b710f6219a795c5950f2f3cac3cb42798042007c6c1809701260aac15d81ab024201b46f08e4118ae3894701823706420c3413c89ec884317d4210427d86d209f2378c5350bea1092377c6ef0e061bc2799c62305113cc609a82ed02dd1e7e29a84208eab1d543cf4f2f8f3a1ffe41887fe8ff3222c42d47498e921fe23fdc00500061fea796c7f91e5721ec425480590c22012253c38b094d1e8643d87a09007128c4014f2987ca38fa793c13703d520563a88814909b15c41d1474d8e9a21323fdc30d0c460a2a3dec7510f79128e3a687fa8733008400e801f1a7e0e2c69484a307311e663cc887d0f713c9643e8798894f129c1cc4f2386d209e2790c4a31e3f0e2c1cc4f1d90f61e5a78dc38b072d21be3dd87a390de1e8a78cc8390ed321843b44f17827604fc00d4f15827a04e400d4f138a6202bc055801b08d613dc27a85b707a13c46099813100350df61b1837c9e1f1ac40c184f69e1b027c06547598f9a222c43f437386b60dca3abc5dd086a1cb4294809f03fe14fc41988390eb21d5c411876910be13ac06483e90c013c2e02b801a9e1309d41294f0783ae07740de4f059e0a3a041f18e949e0b0f9c1fc8e7c9e0705fc0c183d28e131c24383838d071e1092780cf011d2e0fec73e4f0187d20f8c7414eff83b2077c0de4efd8e161c0c0c083249df738cc2fe8e309df33bd477bcbc9086e26e277ac43508562eaa779c03b007e07aa778c26304be34c2777c20106e1) (ReplayFast.packedGroup 6 0x1c941b950c5813e0322861c51b0e4614fa860c70f064d42fe0b990bd8d4e0c5285dc7410a8d42e62d88254a16f080439885409e4f14cc79350b58e4a42c2859c7430c3542c61b986d7215f21643f150ad83fa021484450ab848e0c52854c745212140362a0900d02b1428604090a0a1071cbc84150a79e4609fc2f78258a14b073484450a39e321502850c09f048e03247d2909f9f0e1d8a84ec05b0416423c84dc1e502dd426635583bd09d5425e3be8158a12b3c5416b440d814e1032827c51b209d424e35e84faa12308341828f74a09f07d421d80811f32413c41c81cd0ed20322847c05b04160372846c13505a9422e04f908986e6415c06442998d6e0a62843c0ab01c90a660c28299065142162ee9083a0be420681e8600a0ff208c3bf507d8dae221e3c48886a0f705ec35583148f0b1e14064507982f613aa83bc13505ad41d612b8328a0e71c8c28b85c92043408429f4f739ee60692838d05706e541be0968158a0db08242a3506b830613e2834c587076d037e0ef80dea0cf05d428790658d4a13aa831c7df1109413e0fa904ea07740ec3004d5f8d4e357c2ee82472073216c7c387cd207209c2830c18d0d7a13e282fc1f320b14176828905b8fd220ec2a050598e5e0dca82bc76b0fd14156056827ca0a70dcc13387a90fcd41463988372a09f3e64826cf830349412e056902ea0931cc41b990479ece14fa822c1730349410e71f83ef1a8d41060378094a07f0fb469f503d8fd6219281dd0330a811df63be87e8a073073418a50378baa401281ac45309d140ce41d8862a063201c3b1502f8bd609f2816c5f504f940ae2f08272a053175430a47858ed21e12813c8150fe5409635284e8a0474054810c6d7203f216441a501d9e32032a80dc8590dad0dfe1b1837ea0331fa480bc83b1fe140063fa87929fcb081c7ba4fc3806600d40f54fb7841a3dd27dac1d3108d3e7606486010eda21927cdc5e908453e162b590009eef17a4309487d8d4a21f27b7c0a101953da6391851b20293d7e2438d829eb7335c680826119d53d666a48e6f04c237aa7abc85f0c011f5e3eb883e9e971b542b386d69e2702a478947738a4e1dca3abc4ff0ead3ce632e8fe49ddf0da47db4ebb83ea3e120aec06b02b914f6394853c9abf1c847ce48918ace3d2a447c35b1ed122362948eba911700847da48898d5e3d7a441c3611f8522061ad8f9a90fb14a47b7487b83b63ce243ac7411eb121361c2884c90d70f6c6af4861871e3dda41ec0271ead20c63998f5a850b086c142437586b60dd2138c36104e1093610c824c878b0e1c1e2482983fa3c3229fc5270a7d0e7e1c2839e874b0e141d242cb86be0b2a110c2170441087e10b821e84e70d84139426d86c209b2137c36104dd0a2e10d828a850f086c14347ed86b63bba1b8c35b06e10dbe1ad836e86db0d6c1b6445d871211721d0c38507410e8e1c283a2874f0e141d3445987121162230c38908c1116e1c4845a89d714a4275440b8a5a102a3c7c7ed0f1d1fae3f687ea8faf1fb43eb47c78fda1f1a3dac7ed0f691db63f6876c83a720f40e94787907a1e1a406c83d10191f7e41e88288ed720f43b5477d907a1df23eec7df0fb91d863ef87608f831f7c3e0400d90620032417c831105d205e418881690bf218442f480b90c2202a3d8c8610f611ea643087a8903321d440c481f90ea207a42cc8831101209644188248f9f220c3e747a791061e9a422c88b10891d4e44587529047222c411481b9116206a403c88b100d1f3644587cc8f87222c3e1485790b221aa3edc8590fb51f2e42c87ca8bc721f42f147c990fa1f22420c87b10811d1e43d8746902321ec408470191221c02424c88d0e01211e4478700908b222438045e390ae178a2a8c8450aa1210e4218550908321042a84795909215423c9c8470aa1074e3c981d28f231e440e9478f8f2a074a3c5c78f03a51d4e3c581d2801b1d4c006474f8e9e00323a5c74b00191d1e3a3800c86230d74188431386ba0c4a18ac35d062913a629484e8896314ac25844b38a5612ca206c52d0819117e1c4845ea02b149c29e45398a4e14e229dc5270a753fc61008ff09bb70d946ed4f338a623cca7e6c3631f990dfe10a837e9f9f0d947e74fd987223f623fcc2fb0ff13e660ff8f989ecb1cc47b24faf8b523eba7c5c38f1f153e361c78f8c9edb0e3c7b64f7b871e3dea7aac3851ea911a629884689e6f0da479b40f786ca03da13dc36904f50a061b48280884b14d4212439b871e0e6a279c53109e50f561c783d4879f0e3c1e743cd871e0f3220fc535083d107629a841c884714d421142d386ce0b4a16bc36705ad0b661b382d888eb0e4423a432986ca0ca2191c36506450c861b283209e1301c4784447d872211f223bc39108ed0ede1c683b6898314cc26042d186ce0b4216ac36705a90ee61c683b8876b0e341da43b1871a0ec21d9c38d07650f461c783d087a70e3c1e9447b872211ea1bcc36306f10dee1b1837a86ef0d8c1bb44fb8a6213ea27bc53109ed13d629884f489f314c427c4f03871e3c0a2a3c52f0a8d3fce17b8ff29f43081c7d0439786ce0e5a809c5eb0c35404607782891f2a0452807c155201b20dc3bdc8750ef51e363c681d2a017009c1ca5009822a401e7d68394904320f441047c590ea1f12802c5eb0c29400e10580e4a003)) (q (ReplayFast.packedGroup 6 0x8dc1254ccd85ba0b8c5a24cbb836a025265bcb3305c22e32659c6950b3d325e2d78c8d8c1a174a615c021072a3e3c027424b9e36092c61847fd8ea21ff2125cc751856315c1198c4f23ba32341198c97190a092a655c6232229317617082e31559092e010838306ca1c2c38a836918ba30f42b891e70432053c60d82bf0d3a31f433f82ab05763ee48dd8c4d18a61d34311830d1086092c5824c97846a2fca646c235191a00845f94c8da3ba08cc6468c4f04661d84429875b0f6e321411a81e703b6478c8d782bd057e0ab40b78c3d17e6306c6298c4d029e0c3407791c105be0a12646c7610fee0e546468cbb091a32ca646c761189e214c8d7867f18f932161b2836706d209548ec825298574804655856b0ad2334466682b7185646e46254c2ba40232ac2b58cd123ba32dc11a8bff0042152c6468bff055a0af415f8c85192e30ac186814f01de0a2c3df875f23cd48062b28c56a3ff154c2e751fd86021a728fdc65923f315642e751f78aa6174a8fac0d723e7059c02e51f1825a45bc8f7cf3d02a9469e8d387ab110547b62d78f7aa3d7154c2ea51e9892635d28f3c02f00a14796017814f00a1478e8ee8c5ca3c316ec03c825a8eaf05ec3558756a3bf14b405381d29387270c5d5842d136d47761b3836923b7161c0218230a3b3154c0078230a3af16bc7b651d5824213828e9c40f0c390e7e2b8839ea3a312d457dc039076d27be57d82e113dd473e0a791c0a39b18b432c51cb86ca0d9c8e4c1050c6e0a6a8e3c5af0b9d2ce65cf82e1167147163da8700a387110407251c186ca0da41b18a0313de091c4ee51bf86ca0da48d851bd829e3f228ddc36706c62ad656982dd156946e61b28369217146de31180ef236a0a243df87b70eea219c08982e30c8546d616f82dd2367044c7fd86429ad30c342d38d68a36301b412943a58ae200bc1d251af8ae23ee28d6c57b076d117631380f308b946ae2508f1ea35318b47ec51a78bba18027cdc4411f3546961ae86a71089468e3e187e0a3431cbc844c1fd2111467e3a19090a33b114c1de85051db918d639d859d0c2918c631a8630a3371a9c36b5199810607c40d251978e82084c2218546a1b316c42e74815814e43622a8c8150aa1465638287130c29464e32e812d096544ce0ff80a1226615028c8c20d06ed463e0c686bd09ed44b6391912ca23b02a4055801aa0af415c1ba431382e61a9c1894215842a44728c6c4ff077a10a476d518b83fe10c487b51898cc604bc165515f842245fa85fc33f048e42fa0e0c211015a07048af51878a3606928c2c12d0cba12c28c1c52320f9460627f8e6aa2ff0bf439f8f74a0fb0cdc83e517d8a8245dc3e3c7c7107d3d8e78a801b051e0b525f4c06d1ec51a1632f82e10d09039e5f480e715e1070610882f906ee07041a8917b80da02528bcc1f502ea140c826d04d20290706056821103820be47ba8707046a09fa8b0c2e122c145de17091758256197c1654be981ce17245f45173828213028b8c1fb02b145be32e8686a2c304ac8b040ff820603fc0f5516d8b8e170c57c516b88c6137a54dc5170a3213fc54d5169897212a28b3c4250889459609281b6947b17242e38a3ca2c7145c28c8511152d35768668d5ca2c31ca4806c1fb2019457e13e82f90e0e3dd27cfc3531f3d45760078094a2b702f404b515983020d2c0db51578e4a1a9428590b0a2ab0d940c081eaa2a7060419351518e5a171435285010dad440612b85ed2201453e2fa80b90845453618a914d06e54146123832d0d5605ec8288315229b1f3c3f1514b80da45262d88256a28f10d45e750e5869e43928a2c20120a1450e3e68314938710a421b89ae9383450c4e084351385450e21b843917cd3d5e29185c30e4207d421a90c31eae4082873c84521cd3dce0f8876b0f0e3dca8a0c08303e210dc89fd0c3227b3c6406450e9a1d2032289dc02d044144962fa9124a2731a9436b51378bae352a54fc5170a462a7a89ac13905a144ce205880b107144c60be811d037144be28981fb225b405480f86d4a25711f425450218e464082894cff504fd449e1c8838f09e9449605c827ea24706040dd512188423ef4816480f8f1e203a88fc18703d544763a28546a23713e40ef879ea2271c143839112a0fb05cc353907d034944663bd878a9eaf20e437e8f56a22f077c27c51158e9a210a888c22304f63c8c3899110a227088c13f911183ca0b5a816c0b92059443e023910d843a162c121510b841242ea86bc36521ad44267e1801aa20f407c80a510583be0392881c77b0fca0dd2880c5bb0f3d43fe02084bd0b060eda824c20120913de67bc8e3aa1fb207c41b50fb904a20d287cc373034a1e1c3f450f78142032214bc73720d908be1178297003543d63a18f96a1e705f40bf8f0aa1e304240aa50bd82e642f2877c17d02fe006a85ec337217943b609581589f3f08447cf50eb830606f2874c7690f2120264128808a1cf216c30050e583023f02867c5dd013e20cc41c8f870ed2217c7d290cf0191438e382870d0dd94386392833b2159437e6a38d3f07be350a86ec66d0e35436e1de90d98bc2102a86bc6b7064a18c6318871aa1ab081c869c74306f943462f082709f7f081c7df50cf84c21802866d0cd07f20f9c71c50cd9c7e0f8c72850cb813e17747ce50c982e60cbc0d250c7867a) (ReplayFast.packedGroup 6 0x1e5c2c951a38e5607e48d152f38cbe48ca96ec1df25ba3c8a92cc041097a0eda6dec01f24b136be6d78db91b794bc6102844501c94bbe1098444a5db197c0958fb4a5d71ca40fd8540a5d310a496647558eaa4a82973c1af011d4b96095900ca5c7170c57252e180d606bc04a42a7854e0e5a96fcae305c62b1a8d1d17723460dc24ecc2df13b14b7618c8075214d4b6e18c8258a4930dc492487e4a59b07e49664a2b840228aa96cc06d1e454b5e8078540a5ab080496652d39eea081c04b52d183ca0372967cff11ece1fb2966c73120b61fb27e3cfc7009d4b2e1088f74a59303fc23e4a2b945615028d4c22323514b1e32f8688a58b00e47e252c383020c92960cad10b862b5295fc0ad1e454af610280e490e301b404947c38cbe1f0c4384c17982e045295dc00f00b94ae60ea81df01b94ade19391530312025292cc02d043e496402752b581ae024a959c205036d4ac62088f7aa55f00e41da52ad8c4603bc14552ab853e0c92954c0ad254f081406e52a581de4982438c8710d0d4a8e03a82569e27077c78949eb8aca27aa900c563240147762b091dca4671c7c9195133886244ca8d3c5dd234d461e0fa9186a25f1c8c89750858e5e42126afc3351abd422e0fe908aa51315dc944527783ea49da7ccc1ff1f31498e2819262a54315948054f5186ca3d428f1c56123c5477e1b091de9ad3097c6b450db814e436a84cc17b21314a7e0fe90c4a09f0cfc827453d8a4e14f2941c7431ee948be09e9282a2e719d48b951a9826a48ba189c3370625431e0f990c6a18707d4861488b8706222a43ac36310e91fb639887ec893f127c8d44f9b815e3e6a3fcc7390ff13c3e2988f0ea53b0be41ac529b83aa077c0714dd98ae215cc6ec5299a14e094a94bc5770af21c6a164c65f05914a56036806904f94a4e0c184f6a5231c4c38786391a1d4a3e2ab859ea51b01041d9528b83ba075c0dc52898b56157a943c57f07694a1601e81eaa50708a416b5281840a02ac0f54db9891a124c6dc527f85420a740dd527d8a6a02bc0f5527b83f2055293cc38d0b0e3e028b9c49922e549de28190149187230c2af4ead9d5a0fdc93ac3e11d6d3ab675883e51d5949ce2f6855e9f33027c21d913d1f31223e398888ea4e317143908600a4df01b412c526d8e0e1c3c373511f8a62447a183c73f060d49ae109844301c549a6103837aa4cf080c84e805b011a3c440b7526382ea498a932c1f50345498e0fa81a4a1930b7c16e8a388f0b07cc04080a10f0a43228b7c72922dd46f62b1867f237949863118288a4bf1ca48bc51e5803e479292ec357012d375e01383950fde1edc077828922ee375a92dc65509b1496678e875aa4af15642ea525580da095a91fc7611001190e321923f0b21494e0928096994b11146524cbd888a32f210fc573005a087a928c5b104b14066100873120320dd2407c80f081540ce8198600a49f00c42ba83a2a49b11fc26c524b8d3a137a515cce10d111d4609681fb0e46403c80a4497892e3c7a257c7510fe512b62b58dd68813156423e4407895e12b420484071f69029621a8a2a8147028c0528746a49321cc3444ffb9ff61912923c2d505ae0a44922c22b0abd490e1ab86eaa1a3029c8685241a066180a91fc857109d48f607d8476a41b188c07783950fde1fdc3f987b70eee483291dc5310a6a48e62d783cca46f00e41d950f98e461b6a852c5230872020c0f88721067a429487c50df8d7a063419350b18e4a1a9485850cda19a437a312c6250d4e0a2a91ac5170d0e338480a4307841a0c1c7ba5069808641a2919c5270a2618fc29e8ce10d0d48c61a68fce9ea31cd47a8522f85e60b5a7cacf950515037e0ea80dea45b00c410f445f88be205e40b87bea4571ac427952298b621752913c5b10ba548962d783d0a44716ec1e952218602138290fc4e1243a1cec38d416b82d6058c0f5521d89c219a426c521b8e66138290cc571005e0e8a201c5710805485e2b9913aa42b15c42ca52138b862ed2908c67522e5483e00783d0a41b215c8e5c28b107a0cdc32251c198921a1a8dad0c70ea61f827e9c1f321f1117e079862708bd3d168ef8846801300241454f418b5e1752635c7110e161bb2625c72b0d0e0dd4624c7eb10f11f0614587958f821e523ecc7b70fb1311e3958374988b156432c47558eaa1fda621c54f051131060c88094982f1d1c3b74249a41a0a9412482ab241e472c62b8c1b18d6314c0138f4510da1dd47a0819b18dd27ae0a78dd684930ab463e8c5718f2483c60491b90c76472c1b2870b0e2a0d8c15582a5053e092460b8c491882310c013849301e227ac7a08113029e2fc4120869d189619fc7e949eb81e21884249876f0eea2044436845f0c861914271867f0d82475c62585d7188a18341eb8c468493313c62983830c760d94385871506c6306c635802709261884078824904821a7463a867f1fa6190c7fd81148493306c125821703ce076c1b3836902de2fcc016814f022647043b791b50e8e276412489eaa41f48342b58c56a41b0ab463e520b802a024a904c00f0125481e0c88096a40b005404a404d805a053c0264f45891618847a2520385be0b8c4f552018cfe190a201c02f0805478e2b891dd8bfa164a8ecc04f23773f1c2c9440388060e8a7c7c5710b25334601b91f2986318b47e5424b9862))) (q (q (ReplayFast.packedGroup 6 0x42f60fc81f3139929969ee81f903e62742233c4e108ce137a443c6a702e6221c36b49d594ca0b744ea47d7a1861f5c85e4b55a1922d52493c9271191500e2138616a80318fc289912ca0c71c94198909920c6466a9ffc43117014e4e25c8142806300c41105377824a06fa3acc75921794cfe2829376a5d31c3c383939289b707fc99f447385c64ba2236c46d08e6136a9fec8590da135666ac801aa7f7041423d4a2b8cbe28aa9fcd3c309814f8609a93e0a7ef04847ea53b1851a4ec41924b578cbe0b7c5ab530f80624c3a515c72b14550eae1d58044a7eb0cf49d353f3929e10a44a349c793960b7c4e353f194060b7c4fc494591760b7c45b4927928a0b744934b4585ba2d12961d2c314414fbe25484e0a20f146c8834d598e321c5c07e8d58a5ff062497f53ed847a08d416b53eb85aa08e416c53e982023c2a07dc0fb024d4f9e1988a6aa7cb170c81053e3815e107a924c7290e562e625abc72b2491284e055804493ff27fc16f8a1296732d5c59c53e1807e4ef29efcb8b179e0b8c51153dd840207d40fd89caa7b748bc7b153d98afe0ec2968c1d725a14f5e00782291e2a01127d9cfb304854f5651082e317954f4e1718baea2fb45f426f538d83ae4e328bec713098245f41c88d0ea7a328440f78a78a79f1cac3978bcea79b2e2c21a8b88a60b07d498253878aae4e1a9dec7190e1e1c5c38393bca79716cc1e853c9815e11129e3c7190e2e4f16035806903d54f0e01e83b4a78316d412b53bf80ea07aa9decfd704614e5e788939700354eee37382bd0dd94ee615283288b0315dc2c08242a733080c09082ff1fb606ec02c90eea6cb1c4c105805b27324d929dbc12309ad4d9602d820b05fe179c2f585e90e264d9430482430462003c099816f276e02ac84753b78e321c5c06881eb276b06ac04a536580b6082c17f900303ca02ac0b78231024604649b28fc509ae13041c8911ca20b075488253b3851a48c49d8c1dd05a94ebe2d98f7aa75b025400a8126a757119426f53a99e3612a29d3c2e30a324b3a9bdc10d0a421c8c9bd510f83ae443a897c6a7066a44ba3acc75923354e9600783b4a747140c0ba8772a30f0e448c789809f07146c7c19186a74302a404a539f8b6a0952410c8210fd14e7600780b5214d4e6e2f59372a6af00d40a152c3885e28628bed357098136f60fd933f106e21cc394812b22fa36f48b04ebb8a323aea670c34b052a4b0a489c2e119c122ee45d82e112254e6609a82f3211a0aac0b75397823205ba624c1ff08621502440c1f3067a2204624936c8bef15542ac85f6a6ef14b484c86ab26ed072e0f783710fca1fa43bd878703954e56095865f23dd4e4e32b86ea8fb31f641a152a386464a8c19253918baa185a9c7c331155528fe9958a3ea60f062412b478ba60e1e2a9c6c1e501c9443e0f280e299c307ec99f8ce10e52443a9c5c13709ad4e269ba8242a70f156c2fb5385809e1d7c3df53838b5617429c0c6a7225d4dfe0c0834b051a0c929bec5b524a94dee0f79015106e20d43bd87810397072c0aa5379a34a1a9c19b887f0da94dde4128848a6eb15dc2cf53738b56174a9b8c2f1259549ce2f8927289cf139c205536f852a0c929b6c71f0c7e1a1a9b5c01701294da616e8ab6a6cf060491852c785d6088c963464f8e1e1c4c232864f0c7123ce1c8838d11e64844474536585fe090a9b1c2b125550bd611182f504854b1e14882d2a01f1c1c3898301201d317656382dd155d2ad662e8ab49b7b36f4963487b844621ea887d31b22c2443c963536185f20d4c1bc535f9166157a9aec8fb0abd23de47b855ea6b70a4416a535985da4232807c6490d39336e0fd810d201e336a9abc46509c11a2632e8688a6a31c8c9a85355830606e29a9c63f0da94d4628b8538a4c707d429d883501161e04931534f80e2095a404d0991012436a443c88703454d3619d82e31101441e883919aa59b0b8c966534789be4d1c270534b867a292a9a4cadf08522b5a9a3c46324214d16086815aa6870bac99c51efa3de1a1a9a0c31704a94cfe3948540a67b020c52240bb802a004405d4adda1b62b7299dc2db06f14ce61468396a66f0d4486a50f983de1c7c28d910721f14cd609784b0a6674b648534dbd9b7a4b5a7c1cf83202948fe01783a5247e013a998cfa10bad4cbe22984b096af0b8c16e8b56a65b081493e532b8a360cf4967532985be4b1a8fec7130e0e47f2993c28d24614c96045851926410b2609582c8a647013c3a5c75d0e954c860fa90458666411298fc4f909e6061c7e550478e62411c3f6531d8e524c6e0fd917ca6331cb42a051398e5a14e2857c881215e44e298bc2f925953f1e0178fc71f1d4c565c582dd16854c4e07a8142a623197c1708688a233145c5764f3fa2320552780c7312019356608081ea9aa7197c0958f3e9aa33c046ac8d5107c2354a8b5d16b09c14c3e2ba83a6a61b06340c2847aa617050416b530980220172062c1ff0a823c64062522d8aea48b2977c4a909ad071619e88808353037497780e0834f20943f1415b834e070c0d4415782b607140ab41cb8396068a983c7c505914c1628d90c31f0606a2981c4ab09bd4c065c58b4305ba288a97fc1851e154bf61a58094a5cf01ac97352fb80de024a97cc03509814bde0c68328a5eb17245e852d981624b6210fc573043e) (ReplayFast.packedGroup 6 0x16b42d784f297cb16bc2af4b759e36530c62c43c58a5a14a403385a907892bbe295852716ea2bbc19a8be4a98b1884a60881110ce4802a61c3eb18e1409e2438395204e5306294852b0c421162a5fc06f003552f6034806f0f3d0e7e296852b073d52ee294852b01e2116a1d0c02f074143f60928094a08f189c144480d8e720de2259d31921fa12ca3c5c0a7101903b6100904681d703b407580ef0f1549ae1b3866b0e350b2e32d87130596087413f4f538e82412c221926b1ea63df494a94512451488e03c9222a97311040568f3720ff010c83f54b786ae1bbaa56c6690d393bce7798230a67b021499e507f8b0e0ed26ddc5eb1e6e52b413d4db5a13241fc8cc4db19b7636c41ef8db4a95f1874a5783d0a96b18cc317871aa96719b438d8633098152c617c837ea95f02c413e54ad81620962314c62b0c521c6aa55c1f1067e02040d254a98d4a141c36854a783fa529619d8372a947046c7fa54a183fa0cb41b9502b814e40aaa4fc33d24c952763f287e9103e20ec8c98c491f1e3cb4426549b8cce19942af42fd8e7e0bf47f254998e763fe433286470d39525e17b9076a35319ac8d45495887a17a4a49c7410c354616096865d0e560dd43f2877b103e21cc93d918509161a1aa48c73f25955236396948ca91f1ccc373548d83fe10ec2a0548b85c63d92a44c35521e9014e1028441015e014c0714055840a06e2029c053088202bc7cd85e90f3e1cd430c861b23ae15ec8e88f0e80a7110405792bc800301540008052a90f15ac41e86231ff552161a59152a4d702b493554838bb642029ecc3b127b252062c1871aa8ff4a5c2cf547da0d209fc2fa93d8a8f7006c7fa803704fd1eae0fe83728c03177430087ab04e551961239464901b178440a880d04e5471629683610bc24714139547991da24044958d5f12b1415e82b80c8a8ef04d40b754759c76396c2478d88a8e715542cf54718af6167aa37c5dd108951b6476801aa8d715549e15447a88e38fc73684931b1951a62478e3ca8cf1a9c0e152699c7e398c2448d8c85f70d4417d9268a29b1c3c3818614a0b71c3c38194630c294166100905a8f5b1c3c381861883870cb4123872f0bba070c13881c7039a45320e1c7ad1f0e1f3c3f0831503864162a32d0d1102a203640687b2a8c716647c050818e5e42041b754618b3a045e39d861a8223045c0018110a8bf4a0c0ec8f36996715dc659545d833206746c0545b979a2e2419e8a88a8b339046a483e31ca5013600f804ca0a308048284f3989fa3ce24eac6b313a949263939248a6c31ce49b0535b8cde4d6a963c66f258d0b2617082c8881b17842064ce18d6e3382a2bc6b120d54c2e33a930aa56316cc95844078a5a101a407c52d101d1f0610d87c0a46b1c7c91a52f980724be2a28c0d728a1515620a9286a8a72f245e185031515514614b8094a12f04ac84b544f9c42384c1fd8d3aa89b035c30b544b87d60f6471c544980724a1a3bec1590efa0db2a1ec50d0a322f727afc07709de063a50ad43d1ebe28521f9c3f307f238eaa23d4471b2612346c154478922123c72254458c120382a21c60701c1510605680dc8a771cb429d4e7f9cfe504a961c28d1bb5072e08681caa07b39fc82c4ea3a586288a73fd03d25d1367e5268ad09b372b2c524832f157935d610883531f9934867888eb49a2b36646cf84871b3533a673984931b21126e2b28d7481f7126c07d4ce599ca124c2448ea299cb3a142458e7e99c734546718ce5090e33a268acd15092612246904d159a36122c68a543da87a2852a1fcd871b1a0f7c6c1543d8916124c71e543b976a2e942178bb2a86f195ca1b543985da04d475a54378ca61382a1ad38d220a039493e93c2a867138426b8137098150c638787070dd21934687541f865e507aa17c5ed1eda4f8aa16c429175909de13b93c0a857009c2498f84a7f718dc9fd50338b3a40caa14c1f521914eee1ed83ed1c71443e88793baa84f29ac53a8ac706662d729e8cddf04c238ca778c25d1de237b2532ca6527a150968ae92b8a7771c3c38393baa8472ad44ee5421979e0b7c5a14a6b94d60ce41978aba94d729141968a6aa83f05cc7e94b5783e62d5a9c5d38b02dd276655a89d913cd27561a68326938f271c4ea50c98e5a4322a0ec7d30f6243429e8d3dd27a11c5e38c8717158303fc23b4a4d958229341968a70938f0b8c4e350c9886a171c81d4ef5848e43425aacef5179127f68648b5505c627f296fd2df13bd249e45d8926a4cb05d42819264a8370ac412154178bd6174aa09c72f06e94d9626084de928b352433f8d4c9177251417188baa5d31cbc300517d968610bc59e510fa6e61814819910f232e4d92887d10f22fa4dcc30382970c0a40cc270517d86ae4ba2887d3730c0a40cc30385e90bce504c95794172836443c8be541ba82e4dcc302903326d6343ca0d84e109be0a94327541ba6d6343c32694198e1e1c1c3755417a6e6181c38394158426151a7afcf5f1b15504e9b986052066181c2f4938d01c2025400793c7250e084c8be505ba0b63d92a08c0f9024d503e123826ea0671c1c3898301281114ee819853aa81b207c3c1540b84024176398905ca813194c34e54078e5e17fc81e905895830ce41978ac0a48f0bac923524585d60504985935b24894c1e6ed93071f9d50164ef810d15b1)) (q (ReplayFast.packedGroup 6 0x259c3e186ee92cf07e41c6839123e11f0e2ad85d3002e1f0a3f6c4e512d60a8400b872f12da1f0e8cb80928a7b48c435982af0dd5139675b88c10a7a1fb44979327246224744b3894309ca25bc39887c292df1acc2ad95850ddd1f0e31d865312de1f0ca7849678e72081c93f47ed8a7a1fb47d089428fdb449c4b484ff0e62449c4b486ab02f60c2c1ae8eb7118214f40fd8ffd054214a44b390151066208c3a990790fda1c1c88786ed114a54cc04f80a1120a40b44ad4ffd871a0e44095812d2b11259e355817b06ba07ec294838d07221c3438790151066208c83c87ed0ea604a409684c112cd1fb61c6838f013210941de895a8a7b449c4b489710a0214f44b782fd0b2a250a29ecffd125e449c4b489710a023adc46081fb0a7a20fc3f5915112860cc417187eca2a320d442c91508de302e437851519ffa24bc893896912e223c419a9151266e25b27fed12712d225c42808eb7118207ec9ca894305fa25bc29e88370f8a53c477e8ffca9e30a0c14682c9123949fe93f8fe4a72b449c4b489710a02165275bc203024206ea73dc017012516564b8855b11e2175419d85c91d791396150855b05b60b8c16e896f123a19ac14682d30642088c92a42a1837e06f409081ed040e081410488c1128622944b584e5125e0a842ca8971067623c273bc28d2a0116564b588c1264e48c4359891d055e0b74375873529e225b2150d12712d20e2c1c7859512e24c9c918891d05420b7473a8e7707c6353a2cac38b071e1652272c1bd041225ac893896907160e3c9ca84e512e216562808d5b1d620f8c75b44e5a72a06f4104896b040e250c3988205114a06fc09088c11dfe449c4b4838d071e139447894a10fd220ec2ca896f0e661bac38784251892256a2cac7e910761cc41c6838f07224b342ca8c49084e259ca6b895a89cb0e3c1c88653057225bc17192cf1cf6139473b5395837a081c4a1832d11e147c631d865312de0b8c9ca91f12b1324749088966ab0f1bc448255858dd61cd42e945978aaa165ca7c558382fa046c0dd5581840e0d440dd557f886a170c29d4a4f95f24cac527557d840645529aac20326a955ee892928704fd55e638d84ed2aed1d6619b8758aaef52d423d5575aada0b5aab9c47f09c155c62208616aadf12d4254556d8b0619d457d556b8ba63572ab4c6df23d541360b985190666022c82654938886524aab3c33123352a4627f85190a222a42ab2c0af0882038a810c51b03ea4082ab1c7330d3a194426c55618b0619a457d555f8dba173aaaec4ed095151262f49448aab716ac2d6871aa2e304ac1709170aa7f17aca9f55599ada157c2d8827caaaf43bc10281eb01c6023478a55558b5616c482a55538c5a11ea1e5c0b307955546323855eaa9f084c071554da24a1872aa5c703064d552612b82530b720c92aa3c73b29d154e62d89538aa8b0d447dd5543815e02a41e84eab8ad6159475555418c460a2aa9fc7350c3554f694a8094aa771c14389861a80130c34004824caa73494412a807104fd0f2e1e5879eaa6f02b413f5535815e17a4220879eaa6716c49375531899641a2110c6230441401e80381109de30cac7788d308f2739cc6a682611bdd0e2615b82ad072d01860178571071200742b0821900c2169c42187930946003422a83a4a67b4cf44cc552f80e6104c1e7552d9e360fec701552b844609faa4bc66b292d0c161829190a19707c404190ca9cff0b7473f552982e60cdc0d250ed85ba43b286ec53321b9450e8a1877eaa4f18c414d552581163f4a405c5c71ca9102e1de86ab02f642642758827038e202c205431182e60c428d9c62101e246caa91cddd1bfe0c3470855218b8e4ba2a8fc2050375033659c8a3a818f031c0e380ccaa3b0d7c095878e814b10a4052551b83ba0c92a8cc72502ea143c7e950fb89fe0ef4275c53f21f613aa794c3e11e51545e3a18378a6df1adc9b755158e864b2a82dc6df20b5544e1a2951185f20ddaa87c02d2a1b159461553bf84a601c49df52418bba1cb4a46843b2481433e396948d0876433a850c1f1214134566728d14aa170e5c26e415782ae440e0fc9102a08f03cc82355098b5e0f4a8c2c1f92309541e2ce8616a847166c2af5313a62607aa776c12509b927664ec942297d715a42b2856b1dd92bde8b68af70b922faa42ec32b10b954162a9859eaa070da43a085eb0e35540633582d4a9ff0a3c16854fd8e1e0c92a7dd0ef036d53e66878614a93b10f488549d986d62762a2ed44d00b9264e0fc81fd132516563f28873103e1dec171820129e21ca48c9812d0d1245bc8b88563005e5272144d45d1a52066c69e42218ae60b142ca884b1e3a1edc1108007051153de10c80610e8d53d63a18614a9e7146c0fa912ca9e352347b39412a9df060c10481baa9db141c44654eb83ae3dd2a74cd0f0c3541360fa904c831715ec1d841878316061aa73c2ad064953961088376a9c71ad42af83c709f1538616f88808c5718ac3169292a9bf063435e8324a9bb0b6c1bd54db8be20ea42114be5871e2f92909d2131771061e0c3801aa9b308147c854d7883a107c38994d583ca1302a69c6b109f5445e20e841f0e1e445a849c18d21251ad635a86b90abd53462f4879ea99f02bc21150278ad6409aa66c52b0a4e2ef2a65c07707a553262bc866d0abd531e2618bc0a987) (ReplayFast.packedGroup 6 0x197c46688b682931d0c1958391071e13cc391852703f64054419883510b222cc19b8193029225fc4c486a50b861b420a4c1fb202a20dc4398705029245bc343865f123223361c6839124220ba49d8893091730e341c888fd2422241a0a4c70505b60b840a488b911fe4ec447e48b98e0a0d843b98099014e1c2449693b1123522ce47188cf11ba238443783610d4a51ba341c407119a101c31d86d50656005c2ad833705f20dec12b88eb03aa0c9a1bec53706fa449c93f88b30c761a7c6d0832b0e061c8c293855d0ab6155c0fd9015106e20cc41a887310b21b442df8683067a25049ae87230c7607ec80a883710e622e499d86869173197432f88f28d071c3c34f88e3119e0d844378687108a1a0c17185dd0b162504a7a88e090df0e341c8865d0cbe4e521bec70f0d3e1c343918527071a0e3c1c8817103ba077c260842506fa146c45888e3119e236c46b81fb06c204b432e886e86fb0e34386839103ba13040ea87030d3e18ec6d0837d12823fc419e88371162238c46d887305c645ba1bec32b06f9101e31d80170ab622e4203918d12820af415b82ad04ae1b54ae4832106460754381837a91731c8c29b8527071a0e3c1c8851b22a222c44719093224e13cc0fd88d302e207740ef870d0d3e1c3c1ae84250982235c46d812d0cba21bc467918d269a0b8c8e0486f8bc23d1236ac38b071e0e446d0869f0d4e1a94279893312fe2374462834521f249d47584407871e0e44100833b1fe244b441a883f0d3e1a9442c87eb09e622e446240a5855218ec28b81090e460e341c784070daa3fc429c90151282109c0ff81fb06a2225487a93e301491b564978723106a20fc42c87eb10de07ec45c894106a256040c095bf0b8a56f436a833521aa24da45cc33b269a56b44bf486f925e231435286d5066a0cec45c894109d70604ac04407925e0424391855d002e156c2ab838d26be23d40fd86a5202a44b441a832b10b206fc36885c3012623e47cd820511de06ec1de842902e213aa154c2a9024a101c28b82bd1b4d18964b992111241101e49787230c76005c2ad8407066a0cec8c6894104ae56040c0893311721a9428081fb1af6405412f845fa7fa20d2203c2ad125e157400b855b0aae0e3c1c8935f11f623d428082b71b6e36cc6ca8d9d0c4e21bc1718d7b231a095a154c63b0a6e11fc1c884a5080e0cac15482b3184649fc6db8d9501e63684352845f0c493686a79912d03f622c2611c723071a0e3c1c8912709e60774386869f09820b54a7988db11a222c4471812d0cba0b840fd91ee880f1c8c29b838d071e0e44a6e8da31b42308c6d28da70a364544458912709e607ec0b881dd03be1c3434f870f0982109446d840711ad537631d853729ba49fc6c654dd8e460e341c783912126449c27981d503ba1c3438184c129ba0cdc19888b111c6236c4a0812d03f619741bd82db23dd537639189391172234c498865d025a07ec19e91ef29ba2502ae4c33f066a234a217c38d071e109c21793e3128d571e3988725130d57161c6838f2b87111422795c1815e1092adfc6d12b7b1a9c3528932ab770d6c1b0918d121556e63978602ab6f13ec4bd55b592c241e448555b381063e62ad8c5dd12c521f61de887cab5f24c48498972ab5b1a9439286d49fa702047e941e383c61c6a7d7c66b05a51ee616290470f723c94018486f81e60a2e186828b10de3ebaad5c18106411186295852908c156a618389409f071c8c7c155a7a21e4152ad2d18d1201568e39f8378ab431dac94f551b851a0b4c168870d2a35567e1c783910e061ce42798980806315d4018559d857a0afc0df559b925248444bc55878a361404ac3559986be0d8447e50c98bba4322404c4ff10115356a6a8424a9a70e3c1c894d2ab2f195c3775595871a0e3c4b75593871a0e3c2f4843d08393d4e2f58f52a4ff454493f88e4a31b46340e08940ab230f846a5558f871e0e444959093129956369b0894092eb248c9088974914f227490888a6ab1707541bd558986a62032ac3c897125e22a28c6c9412b0a46324c2d587130a1cb44c455878e4e1ca44c1558585f25512a78c20706aa3f328c6c941002e02448c6527fa4fe261a9cac8d12422236a93fc503130148ae1c78391245547c62ad85d4a31b0e2c1c78d5d0ab64d842ea518187160e3c6ae5151a2a2143c28d897aa2a3237c28088dca1a7049425450798bea0e341c780b908493ff60ee81d7037539ee1c6838f0bd210924b7c5e90839259e15088d5128724bc10490d3293a0ae61c5838d071e0e444a3894d0a0a0ef476e8ec7090e12242298ee11b66252c26584c92422249c15c8e94925f060c89348c18a3a14144c047ed87160e3c86642a187160e3c46c82a121991f0e38784248b2b156c272c38b071e55aa150c2a1030625a40c0892f03be005c2ad838b071e13944b58595128623c412c84ff065a41447568ebd120a40bc2e94595a1aa0a840ef84e512d6060c4b4838d071e165420f918d12b516564b682a103be165445284e512d60604497818312d20e341c7844b0eae561a2cac4e512d60a840c189690ab643d44b688f10ba6171c8c044e585420604497855b1cf6465c4b688f10ba616542e3832d1c650a86272896b054216567d389428543449c4b482a112e2142c2ca42a19d6e2304272896b041206ec08482a10fda)))) (q (q (q (ReplayFast.packedGroup 6 0x484439485270d8211fc48c812b05c24c6c4648217005a007c22382c926220b841c68391242214cc1c090791cf617a44669599013207a438d865b2a3a1a1c07586230ac6191443387b70e8e05e40c940c5810e071445a894f071a0e4445b921109ce087c45e8895084e1ca48b08899113a111c73d8099018a02144744899a456109c8b08921071e54d448d84ff077a347244ac42725d620cc41188072456004c1c7804700ba4584a9a8921123613fc86d9099117224448c688a7259a23a419c88d0843f22d41c688b7071e0e44a6b808709ce4fcc2fc9211129e1ca40e2922b1132225441b8833117a253448c894710e6201c170865f26364c448b090db0d0e158c10f4899817a103645e840d25d5139e1c68391116e484445a894f038a021c915838f118e535c2738899017a1ca4915840d25d614e427f88c4881b20cc403883710e61ca445e8919128e04ac170931122c2232400f8dbd247e1032273c7290a4e3be444a88a1106607fc45e8955129a1b4448c8947100e04ac32f85db01421d4c2738844919b0e341c783910e1a1c3ca6a4895a5d6136c44a48cb8d0e197c48c48c983f64b5a463c8b5010e113c88795c4916f137c45ac1c50986252a453c34f114d22c62f48614915710dc4504899885e25520e2c1c5010e0e2c1c88657024612a2279c33924c50c4e1c6838f2b81071645e8087038a48ac4a641c5838a22c404384f30ef61f9418988b5116e1cac0fc837486272264189872b05c60dd2189c12d0a5646344a083531f4e0c4a279c1c5010e195c09688b10a560e2c1c888c7113213cc8c6894106a60c4c7d484a905b643c2189c3531132157400b855b0aae237cadd88ab121605d418987910f620be47e6951704ae23dc0ea898313aa3e94123893489e7195c1c5839105c613ca463c0870cae04b41c58391116a22dc279c4f324f522de0438f9f128122d616d82e31aea2502459c35d06c223fa3fec5630ffa2132458c08707160e4432b90d2914f1cd400b86b303021bac25281bf2a3e024a44cc1ef03ee225a43bc1ff219d1dce040925e841b02b4a954087810e13444a789590ee60832437c723294e3d9c624481b8032004c00b946c8ee70064009801728da0cec7f085010a361d464a6892f11a908364ac808705fe253c4a0820d06ee25048cf918d06a20d143a888d512aa413c476475192aa22842c7c42f28f10f0602d8eb485531d0c7f24087810e0aa44a7437d871a0e4432e865f12e90aa6154895906fa130c46a928f08fe156c1c0838b071e0e4449781250b9e25544ab88931296253428585c31b623b9c7688ee51dbe16342c792a108ae0f0480047098696448a36ac52b0a5225ca368c35b06c256921bec37d232e22821bec8bd017a564c009805d128e0e2c1c7839111aa24bc092894d09520ef42858db31a3a053c15b8e948627028404f95b4855306440a4c55b07160e3c2ea80a5a6d63572043c38b071e0e440528959029222f40439093095204241be897f27ea46343688940810f22f44ac81490a361c8c0fa9015106a21643c088330f9a0644052847f0552250419e932b274e24e4353952906263fa46d08f4b010e46da154c51b0e4607d480a88350f020dac8c686d502121a0c47f82f90e120aa4a8b889f2b6624da384c32b02b6022c47546d587160e4425446d18a361c8c0fa9015106a1e0441b877b071a0e4434189330da205543a8812b0c491b461a280170ab60b6c1bb837904ae0754aa54683866e3f9a279c1090951101e1c68391123648444ae4405871a0e44453437d8e46146c0ba81f5202a20d43c0949f231a499419f894106560df40fa9015107e149c4738361013e1dcca8e812d11e50df644c82a984221c8c80a88370ef60e341c88f970e0a0ddc16d82e902aa1d44094812b0982247a0a4c8bd0292255a0e2c537260505260fd89590e46029429b852707160e341c7839102921de43bd881b106e4bac80a84270952049443791512126449c279911711a6077438688d7234a1304202919311b50526052838d072207149088148838b071416d82e1124e551446841c583f60e2c1c884a9021204940aa812b11a1064e32f82c92a821a1a0a4c53709bd029631d80a51196262c0fd8729029224bc4c0819309fe40520c9c83710e6064c16d82e32a8a25020a4c0a51316232c31d88e50e5207ec293838d072205248c68941121e0d840e2887703260b84494921112f204b4154883306fa4e8c04c809f014e22bc4b2870926e10df61b089812b3e449c9b88171115e027c3a942a98e5207ec28c9014838b1ca40fd838d071e0e4441d927725d62604213912709e6445c0b881dd0e1a25948ef84c1025a25e20c9c729071a0e440c941498e5207ec1c6839105c605240c9c68722de197cacd414990ee21e441d87eb24ee0dc48c3832f1275029631d80a5029246341008193038a22c443782e3246907161c78391067a4cac28d8da105c61a7c35284f31189064e1c7839111c60cf428d8da10d3e1a94279897e82930aa405284070e4618ec29b838f07220df4279927f029225049ee8ff1106e20d441f887310b21fac0c988e312fe0cf4ad64193832622c443782e30d0d064e19e81c52b5a0b8c462414987220e3c27987230c76149c36a832b0d061c143a181491192231445888b5118e1a9493b833706c2177441988450cba) (ReplayFast.packedGroup 6 0x18fc352845f1da5112e030892d0ff20d344a088ef09e6235c0c08eb68327255c3948539106e21cc1ff840d00c20ef42998933089624840c988dd0c4a1acc39a834d0dd618ec34387f905be2502312c9570a661ca429c883710e610340a4898129c24db44a082db2a2a18920c9c06112660524043855d0ab623d43a58659130217542e481928e9706041a78eb68c4b255c394853910721da445488f5010a462a29ec97b077a25821ffc08709c10ae6200838f071a0ae49f141cb839614741ff88e485470524872922b11ba147c3598ddb1f82075429e894112ae0e2c1c782a32586248416f8f051aad14f639c8fcd05461baa206c40d07220e3c8498149010e157429e865911821d2a29ec1490ab614f42e986248a7b0d341c8838f2126141428f84e711ba1cdc10481810a7a06ea3a5c38b072239b473184871c7d1aa6359937e8c4b0e2c1c785959cd63ca472844fd871a0e444989211122113a638686ea89cf1444282897a83270e2c1c88192881b0184495435da21e1862150c1750a1a0ce4a924149810e2522030c08706ba1034274835d081a021c0a484e700c2236449789690a160a842ad838b0baa3b42150c8d9125e25a428580170ab60e2c1c782a106a217544a08edf1aba418c1eb809312b610fc77144e7881a021c0a488d912ae0d7438f896b0a2e13a4273894106a20a82274c5c911e1139eab3901f1fe1117e28b83d707c2117c9a8444b871a0e44908808709ad10361ae851d12ae18fc2ae808700c219642ad838b071e3b8476983e10baa3baa202c6252b62240a1ffc92f11810d7603089588397148c28f8970829306440308148838b17546ae41a39d5a3ae475983df1d7901869158060814b1d2c0284061834601840e581c5014a0ae42249079002e0644048842712ae0e2c1c78d5d0b7e255448088a10e4e432a15cc43f128d02960e2894d039614340c881a3084e0e2c1c783bd2132209c40282b907fe16fc05242b98ab60e2c1c7807d2ad507160e5894d03460184a5884432b26021c4a0832f0572251c28683bd213220ac3c48fe90212071215cc50d02f6256c6da88a48397068c213894d00c2255c04381cb0a0a0a8446c832b06aa23c415c894112b61cac1de835d232e229405090ac86bb23c42ad838f12da174c40541cb86ba072c4a08fa111a90d7604388d906ae0a8215cc017087e564c04985948397255c395836b034625340bd86ab00c20e341c888d5039620ac43c82b9111a13a4094894b2422132c45d835d0fca1dec465848b24f622f21aec9570e560d720e5c9570e560dac043838d07221fac3b681cb09ba484445d835d86ea07e445e42b980c2255c395836b129a1cdc1c68391105621e4446894b2422132c26088bb0cb61c34343863b248508560fc941283970dac213838b071e0e4426582b9129641e421f84531202228476e8ecd07c64a7a0e2c38b071e0e447638edd091236ca0d1c94d00c21cdc0438017071a0e3c14b8547282a07641078091083e068c46c88d7112e14141de842d1db5068e10a80870a1a068c452895b010610b46b541a392820cbc28689570aba156c2ab81a30396230c0e288be83971cac17181ca8347250419781f312ae1cac0bd838d07224844265892706e21fa43c387df0346426408688be80c3255c043806106ba25a44bd88f50e52413428888dd080a22a421b81ff06fa1504484883f231a1faca504405871a3e6ca44895f128210a4196904886bb253c1ae958c86fb10dc0ff84db010a20e43b490c486bb021c27f8ff11066208c84c835d20f20df4482905111e10df64ab8f3920323f8416f832d11e50d764ab808712b63ce420382df259e0cb4477430f88a64cd2164c5db0bba228c83c889a80c30c3c4ab8087071a0e3c1c882c909ce01844b6898312fa3ce44bb844f29ad018616484e720f22614030894f0d5614a483c898506ba255c1c6838f09fe10d429c883b06fa211c2ec844f08390df632e865f11721d5c202406186ba255c043838b071a0e3c1c8896912f6242429988a90a22149c21a8539013e49042ee81ff1f3220cc41c853b1f0e21143b483e907f609c435480cb1d82018476242c9930a021c1c5840108960b248c688090bb610ac1be896912f62424454851103fe44cc7cc853b00fa21aa164c985010e13f41be896912f625f44548511085214e41009133107214ec3b482c8861f2614043840d09ce0c3c447918d09fa0df44b4897b1ba62372447c9851012176c1be897b11ba413447a4809930625f4486840b88522022187c40d09ce102c18786258bb61784486430f8a5a26141ae8957010e0df44b4897b12fa24242888429227220cc41d8f870a66211c7d089411fc20c3c8684533871a0e4432e865f0c49102e8c6840d09ce261427e894d06fb0df427f842908150df61ae8957010e0df499f896a89fb1bf42ed898312fa0804214817b21f5139e4c2835d12ae021c4ad896112c6257c2938f39086a13f435584070a72197c41d88470bba240c8c682df111d1036043838d07220c4c389943285930fa48c5421f9e5a48520e2c38f072246720c9cee51da2121c77540eba21e54da062d10f0c29021e4ab8087098e07144a54087916a253c0e28087071a0e3c1c888b72422139c10f8427117a031407580bd2a6a1032075c42725d620dc43987c5107e07ec39a838d0722)) (q (ReplayFast.packedGroup 6 0x72c1c6839111660b24908800d12562284480894b009607dc04f852b025a1d4c3c787790ec620ac0a98179129e22ac0654179821201841c58391099e2524671810d0ca623544ac892f29da2532006c901001a08740a58151071a0e441649211039622cc49588a11296027c295804b03a61ecc00c8013002e0a8c136404b82f605cc3a8400d8296054403082c9071a0e4490882c3002e072c2ad825b1166004c0a2805d05b600644508049009624ac480894b0a56090c2c5859d0d2a00344aa9241129e133c4a482a307160e341c88dfb1bea121c6fe400d813e224c03086790702162c2ce869512aa1774920894f099e0c4c01885750f3a1e6c3ff87cb07460b9c21995b910c6074c0bb817900190c4e4a4801907160e441398d710f66049c0e9892f02f62532164c8a11202072c2718941123201840098557046200642ae829b002e156c12d892b05fa235404788ed048e020469982c51a590a8e123946c83970a8c16e89190396018433582c905460d6c1c8838f21260b6c1c68e77051a4ecc09481dd03ca3ebc111840708a6571c20284250626141a202c0611cee077414680170ab61012283c95f12c24e8c46b445380c20b6c1468faf0446141c030828d1f5e087473b81e50cd64ecc1c6838f115e226c45187251cf6107c456842708a5141e03082db0cd61cf41468faf0446087473b81d727660ae44b289030a8e1c9415c84270886258c229c5c30c01101e14682db00c219ac9d98e7705460b247d78223071a0e44908840703ba0c4c46a440787220e3c84986d5080e256428781f906b604a40ba878d104a21f2203c30b2b1d0c4e00b855b0d41072e03082db0626101c1c8838f21260e3490886d500c219ac16482a303f20c2c16d8e77276604a422981cb12f214f446d834b0a65114e030828d1f5e087433593b308a6571c2838c4910663e1c815890f10de239a283c0610cd64eccae3828d1f5e08742ae855b0aae242c4c3902b1f0e1f84a5388f688a72404030866b099e0a347d7821d1cee077409493b307220e3c84980170ab640ac3d78f87103e1f8422987ab0656141a229c6f50e4a12c44c0845312e1101e16482a305b6101c0308017071a0e3c73b828d03ba07947d786a30c4a1092351c061051a39dc0ee81290cd64ecc1c8838f21260e3490886d503f2005c2ad895f12ca14f446b86a18696141a29ec35b02ea46d2299c061051a39dc0ee80170ab6141e12b832085930b2415184e385ba2462164c14505460b740fc82c905b6101e0308313851a088c7d742c985b60184271866b06264ecc16443138132018400b855b071a0e3c04f80a1120639dc146850685930184271866b071a0e44908809905b614f4164873b1cf60c4c20385370b3a496c34e440780c2156c203890b08861754a834407813239ec05389468627226c05388a28593138c04c82db00c2005c2ad838d071e14cc189889b115a0b2473b828d080e141e0ee8425080b1c3c83a431389c60c4c2028901080f1c9403081cd07220e3c84980a712c2257c2038e77051a133c0ee8faf12b608742838453204a209c41587b10fd609bc1b9824506560c82189c0610cd60e441c79093071a4f8c1898427087e1764387897b130621749d8453d80c2005c48788af014e39dc146896503ba1a847d7453389c60b6c03080170a7a14cc4868e77051a029c0ee8faf12c61a8618986258e1e09dc194453d80c219ac04c838d071e226cac38fe1014e0cac45187c3276114ce0e68391071e424c29989090a023fc4419882320ca14047f8883910be0ef421a85c312064ba42ec83128a671774279c5172afd138e1c6838f11fa027c053889d12364f8ca9a8313084e10fc49285d9221e571c491903b0b8624a2225c66b05ad1036391901487ff524403042a385b625041a295a300c1072e1c783912b5d064e35186a1108505261a29190810f252c229958e80c3052420680610aba021c0c9865903960ffc213801707160e3c7d882a3232e442c1eb80911ac1064e0c98061084e103400b838b071e3ec41ff8297232e02446b383d71ac10ffe030840d084e56549f941938292144428284e3245625ea030c149010e0184225819285470e2c1c783911d8e3b742438ee08327064c1c78e5080c3064c1c784e305463b6c271838b071e13cc763806107fe0d3449544f3871e0e4476e43ff881a564c0a489470886228405080612b1e14a43688957010e0e341c884530912252c90884cb123222f40fb812b05c23cfc0ba89668547138c0c9814912ae021c2ae8659054618fc4ac42a3871e3b820c9c06107fe064c271840d2b2605244ab80870aba0e2c151865909ce18fc8f88eeb07c23b4a273c981077a2592151c061081a064cac982a312660ef449642a3869a138c00b840d232e021c0a484e701221acc3a095930dd6259c15183bd128d0a8e00b855b115223d4151808304ae356c19c918c89cf0d3c4a144e3881a052403080870a0a147c0e58967245624cc1a788dc8327052404381930897139c91581ca832701840c983ff89c6563a0c9c94f081a064c1c68f9b07fe005c2ad838b071e17540498d5c87ff103473d81df20f2005c2ad83ff04ae27521ffc40d071a3e6c83c806112ae227c47f837d11d5064e1ff853d0326112c4af445f8cbe0b7c343444b92ae1ca40a480870aba0e2c225865912ca) (ReplayFast.packedGroup 6 0x7840f1455783ea155a355c1f51f051a8e19e95188d431ac437346938bd654aa100c201132518962979502827304e4a7f4621869a4b0a1e5c5ed0795180e5ba8c688ba32dd465145a996ea33122c8cb751869163e0068ff48abb0d7c976455b866e221a2abc723220d14fe27f92628a7b50bca67453386d6271a283c51f287913f616e91a289cf1cac99444e5824a06e2271ce2d09023892229c0af0f3d10be21e8296880f10e404285c71f391016107854687ff1cdc7b843bf886e44f429f43bd842254421d1c1d706f50e4610390ea871f381c1868de4871b146c824438b8a3241221c0c2d305a21c14a754313801a02bc1b381410cea4fac93e93e900d6038a187c20903710bde36d86f30db10bd612385dd207217fa143c70d0e0a0d14ac5832482ef00348774151801a016c690414b8c4615d42b58021070600b410b82c500621e743cd8f250ffe1d7c3de8843249e479c0279261050e177c1df842d014205440a58177101d0b2625a906885730c9419085b924a90a2605791c283971a34349871a82bb47d406b815d006a00cc7a441c58c0e183c3144157979a148c5444153aada41da043c48f09123a82030c061289639441eb8e3e80c3393c72d83df1c75005e1448fec8027350c71c83fb1ca9003647680170ab6054c8c682571282055c0e58013001a01841c888a112020bf443b808f11aa253c04084c9099e355469a8949048e021a0a9c1cb002600340a981c503f2504c3f287e30ef62164009872f001a01841c58391129e1324267894b129204b493d8ce5021a18ec32988d512b224bc2e294a9129907160ab81c51179054e00981530571055e009806122be250439780bd001a19e41c5838d0396384c70a82f5008e016c1208e1f235e22f442882c902ae1fd495042f5801a0e3470a838b1c260e4470d80610cf233d4010802f009e1d843fb8853235e387c34a8e23090e0b9e2b5839483970c040304153885e22aa009c15300261b040e580610602156c4aa873b05461c4c814415380c219544a4806106020b22009c0610026194c4ac401380c225544ac90330026109ca3040139126018418081cb05ce003475580170ab60bd412b81530026155c118867907020e341c7839105ee37cc74e8e9b1d223a7c7448dd90b5246bc310911485ef018417a81530026155c11882e703960c040068017071e090c95a8e1707c634ea17ac1cb00c20c0417a82f7001a387a17bc2f720f20b9c0e580610602003433c838f072215948d7884f129a251c4ac88570096194c334894b077a3a4c74c84570c810bde17381cb00c20c040068679071a0e447468e8b0aca0bdc3298e8f0c42121c320886d10d21fd43a6888b1a1216441c6800d0ae608d46e842f7871a00340308301071e3a1c83c84e685eb005c2ad838f0722424c12c895929a6077c817895485cf0184180800d0716384a164c00d07160e447098e1b0912121c6bf82bf1c450ae6006825a84db1f1c8c4415380c20bbc0a9425b8e6241620a9c15300c219ac1c6839124222554151825b232e496a12dc01701261fb20e5c0610b3a25520a9c95500c20bdc7f9866b055a0a8a00cc663061d00360a9800d05b600640098017117a51b4030915f128213544a7820109a625241c583911fde23540e58955085e417419d89590242194c50a41cb80b6082c03080130ab60e2c2ab83910e76167412181211e6228541188653206d054e00688bd02a6071603084d5129e134c4a4881b114207fc455905d0656005c7f7832d11aa24ac09082030302024c0db4153ab520182006c061001a071416d915f12820b740a9891900c219ac4aa80610ab6110c2ce8617009617520a9c00d00c2457c4a082dd038a0ae439e852f03960b6c00c8013002e17e4495891902a64e1c480926b0d3e070ca3641c5801a072c030825b038a09b40fd842f22be250416e8911059223a20e2c25b05b6003403081c50cd6072c4a7842f05ce012c17a947885cf003412d82db03960ffc4a081f9129e162c21793191072217c39780170ab60964888881b20ba180c19685dd11fd096e12d82db00c205141c683912422136432a866b12aa0a8e39d859d0d39096e00681cb028a0b6c030855b05ce250416e892504b6167439d869d0e26487431a82a30ba90b9e00682db07fd09b6006806112460b748af894084b70514030838d072218eca1b865509b212ac90884fd124624a448e8331270107160a2800d05b60184a48894105ba072c00b855b04b2096c0e2826d0476206c4aa92bf12020184a488941071e0e4417389351246070c225869f0d560774adb42e783f224ac21782c9865a4172136c0170026006413682a328da0b244aa42a380c2131400b855b04b252444a082a32ac61c4c82a42c9802e156c12c80612922250448c91110b1e24d44859467130d09b61c6839109b2484448c41c584b6072c00b855b04b2051400682db00c252444a082dd209616740e2826d05470184262922b2ac619ac48888e911fa248c828892084db018490e804a838b00342ad838b071e09b406b81c484db01842ce855b2721096e0069197002e156c12d945109c9096e2ad85d104b6035c8c0425b842601840bdc73d0a8d05e6a5684d880971ccca04400d83960b6c0308017001a463416e804b1231054e03080170097088c22581e5214d0036009814500ba))) (q (q (ReplayFast.packedGroup 6 0x183c10e824b0462154c8f588fd18e6343e7fb82c0859b08741258631059a24bc2af4d0980de0f4404a85531f16338a672c80b0abe1c3438985bc99c7087412581eb0eae243a662c6530e661ba2661c25111d921be008886e997b077c0ec81ba99631c34381869c986b32c461a8a7499630cec19c8a8e952f32c419d8339152d328606c8ca0845f02b41b4818126ce240c117894d0dea1d444bb4cb1972e0cfc53b4ca58b72072a651ca8b06722e2a650c93111462532639c1c50ba926161018f26838b1cd40e286dd130931a6370862898cb0b0c255867698b718a42af4c4991fe017261ac33f171d12f625e83b2984712f491b4c15a3d64aba607d1eb04612fa6016857323b12ce695d8ac182c205a40f54a79961227c41718b188ff716b43fd49ffa3ee167a4e3c8e11141268e47e8230932752f4049498b82c2262648d8092930f1acc47e878c930b23f42af498386ce081404680d701a21d5c022898182ee07aa07cc0f9003525fe36486cf1c6925f61b282931236006a4bdc9a313760b7c4d44979a21e1de24bbc0fd0285229616d85331149033659c89ff0199112e22582d70af2167a4bac4c509821c1438687130e2a186448e497397120b7c5a044e589ca0d62278c4f103c525c69ff89a892db1ad427c496b831225a60c2801a92cf3e7c4ea942692cb242c8ae43dd9a7e38ec1ee8e3892c73de49dd8e5507ae390a4b0c1d92135257e1b3813503d525762ee940e92b74bac7b3948a92b30da410181771e4d255e10580ad03d5255617693f6850f0a341a28286929f093c0c490c104f9253601f803b03d5252e2b5900a9293124c41e8fad05cd251e17387f10e9a3ee42a78f84928706ac0f549418e524c4479e917092771b7c2ea493980ea07aa49bc6a7066e53ca49ac93325c62b82499c5c725e9202e175880a879f0f441e785b709ed24c606c879c918b51cc32c416582ca23122bfc1650afd05760b2815c838b05940e241cb82ca072a497c1652ab524b60b2957892570594abb492982ca55f244ec1651139249e0b293128d33059434c416b82ca05aa492c165277d248e0b2952692430594560491f82ca52ca48ec16528fd246e0b293c492330594a5a462982ca18a2488c16527b1243e0b28ef2921b0594935490b82ca4a02484c165252d241e0b28f50920b059490f463182ca18c2481c16522a91e760b2879c81ff059407f478f82ca1e3a480c16521ad23fe0b28fc29113059444448fd82ca3f5a3bcc1650ef11a2e0b2868a91f705947a148f982ca3d823fdc1650ff503d60b280f48e37059438d41eb82ca07aa47bc71f26a523d60b294b5259123ce39a859d0ca6012c386866710d21ba2478c165118a0ed2330c8bb20c1115e22b8661096123be31182c5254a3cd490048eda6de157a474c56b23d11d563aa803082cb059463948e780da16f2204c40907a914d601390068a63239c547452f90721da446543d98ab2174a0b2c1650a6214bc29a88e907b20f7c78d8ca482cb48ec0b248e98a6214bc29a8f1b19420fac65e453191da14d429888e9079a3192476c3df1e36316a475c357037523a647485530ab21e3447585310a2e13fc5e348eb91d2154c2ac878d0a5e14c45e0850b179923a60b28f1b11d2330c1ef8cb091d30fdc1f28ca082cb14c429a8f8d079e05944748cb107fa303a474c3f707f2305223dc47b0c5a1ab437548e7a7ce29d2331c223258e04e43cd88988747198c99a42e986624b3a143c2e9050e4ec416a870307452396215948291c70af4a7348e18c92157a46fd46111bb1674807878891b707e43958d5291b3188c2b386cb0b4e191443387a10f6e002210fc21f0749235e0a791b28def091c04f87b30fd209c437b94a091ab09c437e90aa91a7020489f48d187fa390a467c4370a2e412236ac12b0da923362278422919707fc06448c98f0252aa463c247283a42fa462c0412509230e0418f729183063435e918f08f20c9245fc081211122f60bb81b8917701e42dd8256917306041a7951e916f0cb4a0548b5a3ae0f4c2db86ec9167080c7ee81b6915f176c2e3903c915b02dc00d48ab86ae060c75b48a9a21e114a453c1ff28011ae610181dd036e02343a8449d8e4a172419d90ae87373dec1cd8f8d0d7201bc82080931f16547c24e9292914b297c4e58a79122629f2451c06b276920ce3528501108a20cc20648a18e261c1c34e457f8afe5202006c00d2a8d227e0069558913b0034aab489b801a55422cbc00d0b2d22660069128912f003482d4895801a508a449c00d297d223e00694e28d6b003435a488d801a5322443c00d29f1061e006818690fb0034a7d4877801a53a2437c00d28f521ae006946290d30034a4c485d801a526a429c00d2945213e0069094908f00346904843801a356241fc00d286120ae0069246904f00349224825801a4bfa40dc00d21e5203e00693d6901700349ed4809801a4e5a402c00d27311ffe00692728fdb003493347cb801a4a423e3c00d25111f0e006911c8f8300347b1479d801a2fa23cdc00d1ad908be006822e8f1f0034884478d801a3fe23c4c00d1a1d1df60068eee8ef300347c9476d801a3e223afc00d1f011d5e0068f148ea30034788474b801a3c4a37ac00d1e2d1b6e0068f0a8037003400d455f801a157a36cc0ef0c461f0236ac1f90ef91b46387861a83c7) (ReplayFast.packedGroup 6 0x43325a6cb4d046a3faa5a6c057063242e41a68f4888db4f4c50c431986323fac11983191fd611b47b1806d044a02b47a983691fee185c4988847169a02527fcc3e11c2d3fde18c8f97846e3faa7b1c23b289911b618c8feb0466545418c80ad211e3fac7b18237137e11b27b1c319015a423c7f58f530476185c06d8f6304a2093c12c4f638c2e036c06284e11e2a04947b1431986323e5c17f806d057605427cbc3191e7f0bfc7cb431985620c6269ccd392a5a383218ccf3f0c2e3fdc03692552362513406c80d10aa60c6467182429fef22ec78d90cc9e7f0aec79f4fb181aa3ec279fc2bd04820c6c7a880e103d2511422186111e363cfa7fac66f21193fce9dc83589fe3079c0ed82b1048205ba7f6c07525b53fa63a192d29fcf113c8a74ecd8c523b327ebc5bd0abd3f362cc870d10d623e41ac4fc383b6079c0b74f5d9eba0d627d8c0cf01ea1b6a7d6c8f509513a9e19486b71d4d3e9e37286df1e7d3e9603784249f3b4e3479c4f9982be3ce27cbc05b0416423c7c9c0a9015620227c4c20b00b64e34728891b200632ec4b0453f971229d429f8b8695fb0b7c57e4f85925e174a7a8c06d25fa46c276dc675101523ee35b86bb112923e61b2871b11f23b6a446cedd11f6223433a823104a2412a40bc81708b93d3e1208e51220a4e344b29435040a3f14a5e809492eb0b4c482c70d1ea1239e7cd859d09c2137c11b82410b324b847a78e51271a1eb44ba8a1322d624147c18f8d11ce157a7a7d2e11e360aec11b8241057a16747c28f0514260d943888f83011a3d3c78a4f8589c245a426f493b84821834728938d220a465c305859d09be3e1425d88fb125e24ea7c2c59d09be08dca9b914b0c160a9412085991426247c7c1878d011a3c5a6decdbd07613e0e15282bb1d62006a7c0c7350cda1c6a7aec29d06513d268f592291dba3cf2232c4e10dca08d415d84a91b2e12d423285890f1912fe1b2805b0c36036c06984410886137c7a4882500f607ac91c84bf1eb93de610287410c1e038c270820522621f0a7b9cf3d1e29308e15d805718461b4479e8f15040a3d8a611c2a5057608d406d80d30882308c7b18f149bfb1cec32486531bfa221a7b3cf3d06b13a264508e890d3a52b4254870d0e2a217447a85af1d813d8e40d81b88b0b161434e866b04613d86046876c87030a941c0431b8b720c6a7a8c5bd0cdd36560468d949e9747242544f49904a1bd40f54c2386ca20940f583290e1a1aec35b855f184616227a2c6bd25ed3d0e38d86bf925e1afa79fcd970e353cf6152896b06513ce648d80949e6b17946b84143801e050a336c57f076e19b43c6431b86360952796c9191f95031639a80c49e4b3b1cab483b483d3076c0f480dc9e2f3c548f58edd06513c561ac929d2a291b4638186d09e2705941db46e3843a092c36f86e325c23c4647e890e9e170f3c6ae4f098cbe5382775cc8503b23baa782c0d901a207aa779d31f08e93bbe64292b9254e0814775d34f0aa6243a773c66f0e353b9617788e10d3921be007886e9dc719ac177804a9dc3087427e4edf8cea137a76ec5ad1db71adc2af4e99a1ba19c42af4e8982f213826cbd21d095212dc26f49bf8e6a40142d885eb06d21b7c38d885d0cde54fc158834d04863c241138225113e437474c854509bd26ae0ff88a70df648ca4d2c9ab137e0b7c4d24b4d86d208146ca446d8562090c13a8225057a0aec80287410e061c142f5846d06b22d34270446d8562090c1128227057a0a942364905a75624125cdd5330696365a59bcb371d122e6a236c251049e157c00d846d0c713b4e5998b8d22ea283a5a6c369254e081494a8b4d00353b4617f9220931f07ec4c74e958a8a130c74a4ecd923212a2753c6bb0abd3a162a98eaa9b3b24646ccc0ff1f952e4e00f91bc969b03fc9d44a2f972628bc16e8b4c87330e646cc848f09223a126ccce8109263a9a1ccc3991b3212346ce4ec78afe0ed2337c6730cde157a762c6b51d83061c27c4eb98ab20a6a75bc5b70e35096612c84de9d63119c0834eab8ab219da750c49309223b4274fc8e10b5a072a13dd53904f53a762d8855e9d37437426f4e9986d209d4749925103d6050e00a81429d2b07ac26e8927028603fc25444bf897e137a748c4bf0e3509661b482590dea3a42749c31900ea4942748c31903d53a3e36f86e30e353a36aaa85d49d170e5c26f495786d21d444ab4e8985c22842743c61101a2036438d80950cee1bd44814e7b8bde1e6c67082589cef443c9c14e5183b607a40724e2da616137a70dc1dd104a24926fec92f0ba937ee02585d695ff29ec1998b6093ef2bfc16e89f69ab34a9c6ac92b2931723fc4c5805c9beb1c2c38c86149be7103c7c54dd9841237426e9d56f09bd374626f8dbdaade13826dbc5af2a6936d67fd81149b6320941934827830234d22f6c23323b641a483f8043072e19d441385ed297a0a3c00d4da7804215947e34da58baa1ab42af4da3979e288c1708b429b43119c9b24d958eda137a6b8c73b11c235b642e869c9ad7022c04289949acf020453a4d5982361f0a110c67f0ac608826abc6eb0e1a16243af4d55a5724aca6a9c3270d7623b2662ccc50e1a012a69ac06d0572094a699cddb01ee1752696c677125d2e8e450863496772cec1708a1696c72d8c19a8ba29a431cd441f86149a3b)) (q (ReplayFast.packedGroup 6 0x1bc4308559012a1c6c4c18f8b153619da2f6c1a30026052c0448599047e08dc2c9861f088617b4509813f09bd187e61e825f18f117b60a58599047e08dc2c986110c1203640688443034643d42e08d95186917062cc886b0dd216f462d45939fd618248df806d24aa46c42ac85b92a363a1a044c44103463c6c0448ef10c3a164c6a583e11a85164e13183e31ca9004e78d84410346015c11a80d70b26512495785830026183c8f589072a7217b412e85c11bc117b66048ccd1d8d170612e83f91bd1164e11a8feb01a6036c06b8241047a3c6c22184410346052c2fc80130c0e17b42c98d3f18ae09746f085b121721754483951b11cd164e02b8235111a035c02d85650b26212c3a4861f1a5e17046a0461f8aca164c42887f5004a55cc1ca45ed9a9209746f588bb28b1004e11a8feb01ae090402b805b1e36110c22081a30bf23bc445d8575111a004c044cd3f04c6390a009c9570b2621443fa84e108fe0e5400980892b2115d66a482631cdd068e0d188df0296068c2ce8e3118a602f42fc844108863c6c71285650aea389c83f8dc50bda33dc0108be88bdb167411e95611bfa0a8a2bace310aca19e405e91af1b4e212c4288cf70e921fd402d823501ae371469e8f55004a12ac92683948347052c30f81a30f2e4414070814b19ee15d405e85f90042301c718856517d237142f6907f0b0e412c6619120980f052c3cb81a31c5603842ba859907da38cc3028f4e8f2f15d40a581a321ea016c11e82350482512430d87051e3638ac7128c0707de4c2c4278d3d297a48da2bac14b03463e6c713857501c2052c715879723da3c6c71483d71c491e5e7158e3307da187e78d8e248aeb052c87a85f900b608f411a82411b8a3c6c7188e25180e15941618f8f0f2e00c20d1c14b017a17e422084431e3638940d18e310aca15d4719860f18ca389c83f8dc50ae6187c78d8c5300ae035c9578ec723d633363589239219931962b280bd1b4e3e3c67b884b00b608d43a48dc50b834c0c7aa45759e3638942b280bd0b82389c83f8dc50ae615d430fccf7004200b48ec45759e3615d471245c19e36389405e8da719ee15d606b85748347052c78d8e250882314c05e8599046e090430686090c2238cc0d183b5076204fc2ba915d1e0a37cc756457587f634f20d1ce251c6615a467b80211b8a00b410b838318a6389c0d1857510c2013c38d875b0b821d2478e88411eaa00c430f8c64996f30d414982050f86240a4c3d427186a4dbc4c34c079c222d5e4df8a2513f60b7c507496581b6035c40d916491cf173402b805b1c3642e40f5936f260e25dc338878c8a7f17343af8ee68297052c29f805b06121b8c7c480e08a7f052c46f853f02960c04371c73b0b3a090c10e824b0dc6181c49d871b121a2174aaa88e692771b7c478c5ad0ba9239e2ce8243043a092c39d89a3001e00fc116914910d232dc97092b88dc71cec2ce85ab8c6a165c79a453f82961cec2ce805705620af44508ba328c20aec22180db1e36034c744446585ba2d0212cd2a91ddd052e12c904b0296119402d820b0a7e4b842d582bb1e620bfca0d82a50fda1b8c78b45aba5c2185c6fa914d1e0a04cc3a8808d018a3dca29fc14b057a119402d820b233e0964195858b05620aeca3b89610fda0394213860d088618243088ccd0d4214fca058bcb16822d5c544446582960964825846511ce4b842d58e51271a185c4b282b1054a2d342ea91eb0ab23ecc38288768b57052c12c904b08ca239c970844301a20364478860f0c0e506c15285ab23d63c5c0468ce291e30ac4473914d11e237d412c814b08ca036422192e1048625347b98c0709bd23c606288e78296119412c82a511ce44144788cd70c0a24ea66bc7ad06ba0ca478a48f1a71a3944882808d2216242c7c148e782961664306844101b23c6c97088e711e231e462b83f718dd239e0a586090c1a110c4734ccd856254548ae8f151f9a3cf22d5c21d049616aa603c21d049602340d78a9b8dea3c120abca9b02ad119e8b9926c88cb052c12c805701ae0af412086d11e360aec79e8b4d1e2a0234885801b08ce4fba1aec73506b9052e79f814b04b2119407092d12572510c0f4860d0886183c15d8f1b180e175449784df0cea0ac465bd1eb2096090c11882a512163c5a603c1e91f4d16ae36f88fd1d3511968cb8241029611945a682590baa16ac6114b4d8e6a443c30d44658296090412c860718463c6c303846509bd2d1639a8876937f333465b49a3843a092c11895691345190e1ee83ef07ae350a0a5c643114a052a000d1bb0001255e2b285611c852296105908f015602a418cc2ff1011052e158814b232a096432192d12a2a0c647ac82a5057a0b543c9867f171a2d14512414b8c860384221844104b2166415882372a2a0aec84e83191e36038421392b925a20a9415e82d10f2634e475887c3254e22946de808b180e34bc69f8d410296335a321c2590bf2016c02b82b1048208d415e86172ae23d6422183190f26223433f8563054a34e431195730c8522362b685730ae20ed46e443199bba38841308d3a84b30c645a6914b00da3a4c4ab8b4d0632452c7a982590b6222344df85d4911b2d3418c914b1fd63d4c11282272a6646e444684de84b3452c056806d0b62016c06a82589d373a6c3c64b4d969a03842208f1b0c3a) (q (ReplayFast.packedGroup 6 0x235c0fc8159040a3de40678f609483276c3a089c7802617546db934891af004c4ef426d8b3a02242d58013138e29048f5873b0886109c10e824b0112545446b85d5125e19a457289df158e2b7c5578adb26a20b741364a418c2e495c00649c78b3a022400982430f2e110c0238a410e7654542d589c70baa16b44868a42825304a48064a4393be2b1c5728aaf15be1c9416e92e49483109ca8384270e7616744edc61b0bca17523cbc73b138e186a020c735043a092c02044299d321c6a205c40b157107b655d92d503da0cc498e8ab685d308741258037220a2532044c2330111014ea9a956500a64102044c2ff047e02220f6caf906622b0a062c9db13b9022611e81ed1fd602245a68443084e0b6c009941b018a3e7c14f85cd260e34ba044c23d232e506c15a83012a3e07740bb8089142507b617c81ed0026110c17484288d7f07540ee8f39257110a616d8a7e85d307b4221801315be0be47f5823d03da110c00982db0602081478d941b053e0adc15a8d5501a202343cb8429229a4adc1748a692b063ff42548d3109be12d450944299e36110c307860724ae547c6cb86be85d32b9455d82e9158d07b611e8feb05b6038488286170da201f48a5842903da084410982051eba0c9c18090412a6a185c2df801324ae03b443b871d14822bd45259183157d29062398ad514862ae451fc3370aad11ce5278a3f14a22b9c562832f08e528fe9958a4714820cc42394429847a0384728938d1236506c15a80e1220a547c04a43718852096a076c9dd13ca276c076415982b204ac5598aad147e2ada0acc1590ef61f941b88d39955a2b4c8b08ace86e3330c780837119ae2b3a54dca9b15bd29fe5728adf14fe146c5224d31811a006a697d42716bd1afe0c186be9a4347ac30a4d1d827e3d82687c36b196e2d7a4f0d3491c3103b656689e101d91ae618181210d724fda094c1290256240c9c78ab699c71c3c37649e188522782566c51713d1102e2058acc93b727a419889da99af4d2c57a4ccd8236006a661c72b0e4a2be235fc1e103c6060435f4cb795ca0cf45224c65a2a62afa62dc49309163aba1b7c72b06dd301e08c801a97d31b742ea480982ee20225b2cac728162b7a434c8690cce012a4e3c5e50bce271a47ec24b11f92d7e56392d515bd2a6e12d8ac694ff2b1c80c8ade94d3144488c46138e061c3c30949878ac62fa24c1cb5f066629da4bbc1770379061e0c384f480f7077403d8756924f05dc493495782ee06ea47cc28d057123ceaae91d685b30d9c3ab801b03d6040416c48e7830e532a46fc0a72389235e335892f1dc9049e391902281bf037c02a40f581ea049a446c28d26b12186395941e90a30b8c8c248278c521962338c6710b1120264b583588feb19fc0a78a248f5b155432c45c1803e235a0c4c5b904a900fe0c4803f14d20cd453f45ab8e7616aa25ec165097a07aa2c9d3f71e710c766ee8e2104be3842117c2a505620b520d1cef127a234c20a5c5790ced01161058808807f0cb419d8a728027004c01f938d220a08bc0a590f503460c742ea85ad00890c76117801302961cd45a6859910d61e3432686ea845f052c0d190f5002600fc9c691050f5a0d74022c5ed196e0c9201fc03f0482004c02b805b28ba052c87a81a3169a1b4411a8feb229601120c4c339067e0ccc5b2403f802603841208617169a4a6c0a590f5034617548f585ed0b62354a009c14b21ea068c009803f01b20624303822f060223cc2ea85ad256e17b20c4c59d0e76453430a900526fa4adc69085ec807f052c0d18013007e181c2ce873b21ea062495c8593060223cc8f58d530bd906260a581a3002600fc87a823d11e617542d885ad008b36c42f6403f8b3a1cec77886150b2e40142da93c1273e062447640139e36110c220814b21ea068c01f80130c1a183c02294b920fe090c2e080d923da452c17f829f056e0ad469994270bda515c27095830dd612a435684b508f9022678d8088808b00fc303860d0026052c87a81a30b820364068822f2096011410e823304961fd469992b705260a34155831d129a34723fac14b034643d401f80130c1a1704068860701b208bc022821d049608cc30794270bda17340e287f502fa05dc0d582291a1e1baa3fac08d043a092c06880d9129a3c143b688090eae25dc49382c0808b090c14f82b51a66509ca8f8ffd008a05da117d5330b62452c03685d52a7a08bc7f545c1802600fc30686070c1e164c95c81e9029643d40d185c1048635644c345c1853e0ad469992b3284d164e2d885d52572052c2c982432a720a7c7e7459383d24ae40d1814b21ea261c12c8041845614fa01fc013007e0104220907f04863c6c221808985fe0ad415b8dd08083004c01f8089088241fc78d81a30296166411f8fc50b2601048ae861f1e0a37cc2e08e551cd60f7c72145c184be3ca46f14089888241fca5c81a302964ae47788089229a090c955825504a6154c9d240898882068c778907f0b3218243088fc527860ec40079299097623e201fc0130346052c87a808901a203642e09195229a348461a808d0bda202c0c08903064a1d4437a829f12ee00fc12145ed8bda2e3c19a8b5c8f2f209c94c45ed86760cb45b645c18296182430880890b3208fc11b85930346187c22087970b8243d42f68c350fdb04843f647979ef6) (ReplayFast.packedGroup 6 0x352a567ce6b07f6351a523c7330d3929066d78acf148116ce2d98eb6804b291c01380251a512b9e91b8afb0be2114a4a0c941155d2b6e28c8a8e959f36bc6dc848f1dd12b2637e90b4958b1ccc6b64abf996e2b1a55dc7330dd52ae61b38ee6952b537c9114a7794c629dc4e78a951282295a55bd02d1f7a1bc2559c66b0f812ab66c484911cc12a8e389870f0c721ffa53fce351b02124c7124a698a36273a528ce231afe124c7094a4f867a2d72043ce13010e35fa521ca431c55292e3cd827e948f34fc0118d82948735146c4819713c1290676b84911d9d28ae3708f8493fb23f42af49e19c76381c73089491b11277670c8e1307ae385a4edce171a760f8c709493181a224c245fc339117d170624585c0915f10ac457466385d6198a24ec50b093925060fc89408fdb0bfc3f6427584ea3baa4e3c0131ced2526013894888bf1cac22f46b78926521a1aec6b706b9253e0fa8f68816302c44a74955826a25524b2c737282923f610e88fc9283177473f492b80264bc20d4c0130351244e19c8fd291b712648e64643861a1b621eec64307ba393c1f18d4491af1d0c7db488987ee396a371cb9d0a3a2e4235cc7ef07290fd61fa8d4b207e35121fac3f51c760fec72f43f587ea0fbc72145978b2e3862327cbd3144e0b8c5c745979c420fb4709458b93fa2cda2abc2dd169513f65cb8a3305ba2d4225fc10103d511ce63c83fb1811119e09f84d888871cec34e44419c32102e70983c187de34ea1b8c29306410d7614a832285d3193c3c4428997c22dc41988b9083db15642dc814b0e3504a61978b6c81131e247eb40538db61bd407f84c0808b03fc49540378a2e14445cb4013802600dc04482e88027011404495150026014c094815880a7022402295150026014c0accae3158e0b7c55740538512022401b805b0e76167412186e302b218d45d1900527c20afc1e04045806e02240098053008a0a2422186090c1a18440f6886b06e20d7456f437180b6082c1b394770e3619d426b84a50dcd0d7600980450112014c14484270b1654545638ae314562aba174c20b00b651dc09a83670fda046479c87c3211d07b6009803701120a24221842703d90a26044803700b6082c12ccf9320050116009803700b6082c0448243008a110c1449515158e2b7c1b88ad683db545456387ed1a1d011601b820b0112400c17480a90089014e2ce873b006e082c044805b0486014c8d4822928ee0afc2c24053806e022402d824302521cec10580530dc616ac0acc05b04860874125820b23d63a34118890f0d725092029d0130c360ba49de403781125454009815925be09640ac80370e6a07b41b380530886182476f886b0e3507b60ac8089002607b4029c03706ba465c01b82590c0a05642cc80890026014c9a48c890815014e12c860502b2166401b805309be076c136425982b200dc39a808904b211cc2208443097e465430a922f28aa137c23384e0897f0d9c39a85cd0c0e14fc337804104864c2c91b858888e72d3401b440b89be09b639a878d0ebe437212cc159006e02240098b4d03db109c22186be82b3022401b81298b3a21a439a8df5232a165c5d18889113500de01b8feb01125454009826d0252088c4ec4129806e3e5c01b8feb044609b401b8feb043a02b47a9904b0112545400981ed084e110430e84df09c208940ac8047097e04a446b41599fd608942f5904b01123c6c0ac8e8d2a7a35420acc0ad06d2081412c92950ed904a60fc8cc3084e011c06d80d702b204a40bb8af31566459419584fc83db00dc746861681db3f149629086806f465c076826d006e022426f8237261503b613680890026277c076842703d904a609492d481db004c13680892a2a27644f080130112545413680370b16277c4ec840b008e2b8c0768aae881700dc7cd857b0bd23d3c07040ed91b62504567403784da0224a8a801301da155c220844320fe244c4ef803713b62b3c5518ac909be4d1c99c840a806f155c04489c7002654541368443006e244c4ef8adf158e109c220914d232a4b54195808900264ec4405847301520234953491384da155c22184270112004c35fc9df03db2b7c5718913155d00de136855701da110c044860f0c0e47ac01b82cd1d1500de00980892a2a09b407685570882110c3078607006e47ac213821d13b208c400785d5229216b44ef81ed159e2ab44898ad283db004c0f68af315ea2acc27e832b19ae0cc463241ed8026092c96a81ed0656521435f8d52806f47ac83f821d049600dc118925709be4d1c33a93391e85155e0768965045208ac30b85bf2a76087412580892a2a004c92b89c7271a03847d9828f051a1e246988abb284e524c5728adf0aae29124edc2e315c5271e11a80ec92cb1b4430b80ed043a09b404495150026259407091052296277c5638ae515c62abc27e832b06620c9c55d496581da185c02b8c0e81db09b404480ed0c2e110c71680ed0c2e02242138243008e110ca8a8013148512fe69c89dc81db09b404489c70886090c71685d50b62110406b80470c0e183c22184270112545400989d909c212fc61180ed12ca34e40fc8158938f09b4044953b0486271c98582d305221e24a4984de938f011c044826d2a2a004c4ed8741148227744e38d38948309b404489db0e821c2c009951513b2015c0238a4109be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf63198a14882712a48668b3d08250fce1f990431cb50fce1f98d3f07d6351266fccdf19f233cc4a48d02949f4b545c145318b1e09f2094c5310252293c18583370a61354e5c58bd1067a2a2a456c0b31159345601d8422986b108c059950897bf03f449144e98e0a13a2338c3a90ce12ec62ee908097371d7c37548219042464a094c129171d141e5488506972314045d84b4b8e0a2d2a319d0df27f60c8c190863326192a66282851f15312d7e0c184f496971c343898428967b040c7af49a58106031a4b9cf2f0061247e38687130e2a10a246bc5af299516de2db8f7a8b3b06c44c4414b848616740a544fb8d6a13ea469c973179522ce56c8b8313622ee46cb8ba4907f1cd4009883e91634edc7ee483f9162111a3c6cbaf05be2cf20a5c14b048518be53082df151918a60ff88d28c332e445a582df17bd166609b891e85d3472435e93fa8297186417488d712aa16640ac85990c320ba40a586110c1204849fb81370c520d5c19581e70262235c213862f09a22d7a317cf2d104e345456c459985d218649fb81e70296184430489550262004c09086290696248c0f28f3711ae0514317883f0b321e3241fd3f703ce2554098862906ae04dc090842709a23cb44138a15134a2ee45898b83013e43823c6c12127ee04dc0f3820303ba352c4aa81e52716111c2128ecd1aa918be6ff8d7f1c260af44748e228c534fdc0908ffc8c33052c3068d2f11a1182e107947688831d7c374414b82960ba431482ab02320aec6738db70242235c220801302b225ec3059427186a18642e693068c53052c174862911660d5c6f183f48c530ba431482a5057a052c4b08fc31fba235c2cc883f06b21cd41fa86051d1e1e34136862f080a4bba41fcf370b323a9c45d83dc8c531664174814b08823f7431446198e6a20fc30c462991ae004c3148ce7051a261629f94271a7918a6009815912f6182ca138c351aa61acc47188ed0e6a16c4374460b9a7a38ac0608cf68297166417488d7002639dc302860b25f6052c15d82bd054a4b9c5cd925d12c23f0c4c2414b802639dc174862902953a0e20f8e819386278273bc2e91a5e4fdc3a8806f12c52616753840512da0d6410189851f5a4e2a314c121012d052e30586050b32004c7ee89611f8618a42af8097125e25544c2814a9cab19bc83b493980e224e26fecf451176424a6b5c67f0ac617024e4c4bb13912e561d883b30aa6483a5b9cb21048e2dca174c2e904852afe7098d3b07f238724bacc35157d14fe6b5933c85d30ba44ba859d0b322e546fe837f0c0a18343a08b5706ce14fc6f14dfd92ea18341748441172b183473b49758b3a37f44ba8e5509ba4c2c5ab4b4f969e0b745ca4e7f85c20b8c59a492d896e24b24bac97511a139f604f88be92eb39f41748e550c12004c04b887104120494049806b00de06ec152897516ae285a73ec3f505d239de8858d2e9cab0dfc174c2e9048534e63338d388827104c0f54d679ace26a2716c79f083a02dc1db4c5d93d24da456a4993971e289c16e8b468ee70cec5584743865a2dea35fcc5d13bd16ce513833b141d0ba62ce82e8898b38d471986c91c5d0eae2d98f6c827f04fc1d54381898a3b34895431b80d23e92174c24313260ba47168b5685d30ba418d83630b32181430684df04da378a18dc2a91a5d0ba64c985990e860ba421386110c120c6c96f86bf0702545a18dc9930026138426f930b16ae0d8ca8b945f25060aa419582bb03ae076418d8f5b1caa247c2af8447084a0f1c3b9814f1aa335446c84773932228945108a1f0ee6273272ac2bb096a0af42544d519aee0984694431b86c622ec18d871b09763542174c2e913251d0e4c9801309be4c2c7f48b5685d3138426f930b16ae545c3a182a505d218624c9c2431bfa18342208dfd0c0a18340098e191326270a70dcd3b1bba097470843ab816e0eaa6fed44f0026024c0378a169beb4f545c44a7d93760b8c4c845338a66297c4e582e114f937ce5db8a1b05c62e0a6f1c5d50b5e0f7203dc2d305a219bc0f285af00f536f603981ea8c5318c431482c0942f285c7fc8dbc9ba304740d581650035285e7418ea507be3a5a506c46b2525280e5068a17066a280a6e4c64b0abd36f674083e51cf936e648c84749b6f17ac44c49019fbe24047de4997811602144cb4daf87be39526cfc5c51771350e83f8d429b2f02848704d958672260a6acc013088d35562af814b0b65354621284469a9715ec7894d49813e4072278c4f103d5351e484855e9a874c2c1d8928d0b060b5a140c5f5050135061db800f1a5534e633483b69a5f004c04b428181720a02695c0130125283619d832d1419272638d857f0ced27164e48d5f1389343e33782d299af15942b48ea8998703f414d49698bae388220ec7ff0839093e1918325049e25a265bd41306ea49245f34c8999120eda549c4350a2e2f42283c5071525292654b8aed15960cf4524419d833a35840cd8d2a833b06740cb8dac99133eac2bf4c79a4461082132c08b04c9319660d8c7d12923132611c1b3035e07aa607d48505352e8e1b380fd226924163898904897f009c80440fd81fa12fa57fc0130bad29365268aff1b3d2e76497955e969b16cc1e64b379b0612046c544f189e2011257ac33d28152b3e2d983d291a32b3c69f88d11c7d2b3e56783f707f2) (ReplayFast.packedGroup 6 0x2342374c01f1f9115fe1c2802f264515862b385611ce10c1e0098301056215fc2eb80e10026164c2a183070ba515fe78f92b901c2016c2c98213087e037426e80a90afd164e02d84e08aff150c6ae8f0b2a5e4f2c238892c8a0f2b645c18b67065a096202dc7ed00b50e66383870f0dd10c66a1389750d661cdc374430789d224ba181c57f076d09665da8b8315d22392105cdeb1ce2382c7208e6f1b1e124c46c415f949e2eca0a8c0af02bd016e02d815082bf004c2224151841622940a88e511f3905461818319114a3c7c068825909aa133410580130b260e642cd8237292e05440af915d088a02548d6806f278e10920a8c0d1084e0c1c18c820b1f863ad47ee8151026601b40378d4b1d8a1c3c75c87170a0e4adc54b459386060c644528f1f04b20c1c26a84cd04160e6434a868f0b3608dca4b884702be0aec1558593114624a46294847860e0c641058fc31fba05444bc806d00de352ca238eb915050e6618188a504b21354266820b048608741258f991e620874125820b00263ad47ee815100da01bc2228d4b205a4f82181c30304b3082c17f825905fe0c64105839906fe0c1415d938a87330e64009859f0af6541445280d1046e51cc52592550ba60bfc72a83191e3e082c565884702be0afc08c8a130036246c38587110dce2aba423c8a506320e6478f82ff002651cc11b95051caa174c0688a4b24aa167c2bd8acb108e01bc0ac8a169597082c565815f02320aec509801b1236187c6294acb81a20c641058fc31d6a211c09b806f1b3250fc5f28b8f142d2a5e9348aca95072a5c33e439985fe090c77b90a906323c7c10e824b114a01f41058f39012a077409a815f00da01bc1cc82bd055a24a433ece2f1c4a0f7c71443999e3e004c33e8159155e2b644b383988cfb511c5c78bb715062e0c5748e1f1c4619f40f9833920a53bde10588a505fe090c10e824b0632135c09b8f38802f005c5414b8f97062cfc16f8bb6968f2f4c5c782df168d2abe56c8aaf158e2b8c5228f0915c923964728ba49de3010c00d4eef8a36298a775d00f0ffd3ba65c5940b17913b9e5e6940b171d0f4603b83d09dcb087412594771fba243a2edc5db21052b2e6cd8aca95d32b642e38bb495771d7c55d4acb95d2502c5654ed79dae2a2276cc15915353b5ea058a749da720ac2604db7816a36da632cc6518ad0c663f6805b02460c62767ca8b086a2a2218cd43900b60c626d9cdb31a012fae5f58ecf1dae159c76a4ecf8ac2158c76c435d99ee37140168e2519ee543471840f781ee0d72494d4271f9e25d218cc12305fe3ad49c6892902460bfc8ae84d309a2131c00984451fba3f0c75a820b063201b4037902d1a964f849c44e77926a38ca573c0d711262b9a6a5c0131a9639da75cc70f221e3fca6a5cd4b0efa090a5cece8f21b126b67a582c09253016c49442ed80260bb2257c56b095d0bb62138f911531040e08182ec925313441058409802626b407043178e1a1c0c5ce42ed80ee13bc204429d862e3ae49a0429b92520a740dd817d05da0a6a5cdc5d723ee2e6a4d6d3c901b90d761ae855e931f1774a1442018402263c0fb89ac9d6f390c7398e0d12923642742c17f1e063a145674eaf9c8a378470188d91c85370e0f28107115936fe6e18dcd1b9e23646df4de99c5e39b47358e0911b237a2508c8f5017611f24c7c201131e28421f5c3eb1c853ab615881a29b6733ac67b8d0311b233ca692cd2707ee3492566c3f707c236ca371c5af219900de01b86e293cb2b344f2498f83fe263a2cec59d012d3aa624684811ccd3a4e74984a8939316b44e4892e96ab2d542124bd98a4e14ac2968bd89cf33aa472a455b8a46156a73ac8fd0461353e73a8e7907de353a731c21d0496183c3038e6312453aa61668ff49cc708ac1664be19cc6121c7364bdd97222f742858be0838b17340e24e958026174a559c2ef156539ee39b86ea91b3097c46c4671868e3efa2f8c5f10ce1376639294a484eb077c13a4ca1899e3a52336c7050cd932161018dd8961f2d5c769489d990a3282419c529106516d61b3889c83db16d40f64af38cd63b9254ece7b278122d603788b48dab0b7436a429580264972127c295049d27de4fb8b0e94df3aa47154a59953a29646af8a6e95872bcc51f8ac29d53351412e8de494db0cb45364ea5a8324e0a74dc27f04f6077c7e74e99802e14ca74bd1ff23f2227a08ec11d00353a4e0dd817d030611f24cdc08313353a3e2d89307217131e6905809721ca0a6a140cc79050136f646b81432a112bc639b8d72933f553445d48d791ae36f4a84499d933a10d421b899e933b267421c8af09d1b088c9854a358b1e1e6c13e438f871e38aa48fc4ff146920ae382891e864f3b74193466f8cde20aa20fc79f083e17c41db4e8b899e3c7a556caad1cb53a2645687ff0f3d3a1e39b8b9a9b1b398c6c6848b1cd9365e91e81831b2d13c625c84b709e104fe09f84de8efb35548ed40b5a8fa02d405c83b285331df414c8dfe9ba306c46e84e7781a2459a48ec6dd0dc224726ffc58f1e4514e677b8439086a26da297c52f0a71378e71e8e45090638fa6dbd02d24461bc25f2d269090a51a25c8cb9117712d5605b823095332d5421a942c952347e48ff8be527061092283ca911532141a6cbcfd1247a15544b64d55a05a41fc3be946b1e45)) (q (ReplayFast.packedGroup 6 0x11602282970a8a057400983a9037a0d5c7fe8988875305741d4404582ba01141d4c357037d06f60de847b18d5011614b804502ba0d5ca778737037a1bb454788b50a8a06ec0ef8425159a1d7c1d48805075d2b360de94b6845b49bc1164a2b959a36b41f28daa808b0a5c0228448875f195c68e404582ba0a5c2a28357037605f439b81bd0dda1bbc7fe81bf01ae34c41d7907f052e057402d85450376077c0de8a8f18d61bbca7787370cae32340228c68875f016c50986530cae13741d7875e9317151406b898a8a0f1b9c696849f8d5e1ab444a447b837a1cdc38882bd0dcd06f61ab81bc845b3fb40dc41bd82ba0a5c2a281bf1ffa06ec0f081bd002626220dec7371736057414b849f1e364cc42a281bb030208b40be81e1085e06f4a2b87370dba28ac0e5865700b611ec26e8675056e2b3c5ab8506959f2d5c043449f852e1124217c15d052e15141ab81bb03c206fc7fe843f131106f60ae82970a8a16bc78188ea82bb057414b849f0b5e3c0c2a2842f23da06f2217c15d085e3dac24f41bd86ae06f224fc737296e2b3c24f83571ee12b3e0ae87371e1e2b3c0da88b4959f3c3c0ae82970a8a1cdc1ab81bd18d6438c0bf8ace97c3378c7548be09a5b32c43734d1d8ca61372646c3570e6e004c26e8653173652da634c2970a8a438c63584c115873474783422d8e261c64a0c8a2b151d06966a1921082bb0d5c0d282bf052e3c842a28737037a1bbca0c86eb09d20ad438886af100a174c7f2815d191a110c0a5804116ae06b67098e1d07be385a0d2c2bf052e3c8439b81e1035a05dc37794190dd613a449782b50ebe32342e9822d1aae10bc0a583af246d02fe0e680bf034921ae4358a44831f0d140c7486b95862be2302c7350dba17343028c691a8d1de638d886b104d0c1e0ba903485330874125877884f70a649cd827a85330a642d89417053216c444c8185060e48c42ea4d2b9a5634b4a9985b100da1acc1a6824f01d6024a127c225044e093c2af4d2b9a664a5469585d69a6717ac9c14d2dab4e482c9cd8530888b3564222458f85e6088c34981390b1d2bce2e6866e920f0da439a871b120e1d7c1138dba91f723ec5794d158c4603bc6da4ce9887a3dda671c1f90cba0b8c6254ae9979240645c5424d8b4e09323fdd3830ff6173a232c05b00263a8c9e682dd22fa016c00984651d452b561718ad4955f195c3504a8f8e0e338a537cf19018d290e11f82370482052a4ffc0b50de127269138233047e16c40098f371b76077c00b86d126c5189617c830105d6005c31289c90a72175c6a28ed90a7e0d5c9138a6e9393189418082ff002e0ad415b82b1053e290c4e185e90c361cd48f592570baa16bc1e58e2d29a23a2437a81df1d6126168ed8d150461189617c80170c4a175c14b853f05620a7c1198d3d26e63a6c557462585f2005c368953b0e82189449782b1053e175498382971309005e4e480970322005c78d807d04920ad415b8c649393005c1b281db03c20d8c15a82b1036e509c629495798a6065c6324017802e183418089fe802f0adc00b426d8a162a3a00bc2eb056a005c227829f05fe0c04119826c802f0ad400b82b1012e15142f8d20912ad005e11982b515d20bfc175830105620a7c00b826d89be181c30784470be209b42ea92570b5e24bc4e48425096e28460ef8dc2802f3c6c303860f0a8a10f450881bf288e005a508c4c31d9a12a46748e9b15e22842674c5d523d634b25d0c5f104d92ba6227854305622e6a565c35f06b62cca557c975284e3a3c69945938b92164a06ed2d101ba02b44924a9d99d2390a285c5230a162a1a54bc205037904fe15a813e95071cdc220413f847e04fa53bc213015e10fc0724a4f80b6004c5118435144127860369100938f2e2419c8a8892ff2b8421a8ade864f47fc86c83268cc30c046e98ed08b27171c5d0435d8852137a183c01505264942144c6611e89082e2a18e90827f08cc183820b05d60c0417c82b1053e271c09f91050512547c78d9537220a0ae423f80bd284e0d72144c30704160ac414f823305d60c0417c813f220a547c9c68f390426164a09fc9c72a6e452c00985d71a6647dc1448e871e36036402d897f2a3e04fc0bb497fa40a25fc25442898026174c2d685d7138e54dc2df8f1f0512547c0bb86eb0e6e04fa144c42700b6004c527944714ee36546cd420b860e08cc158829f0512441454b89e11e3611fc8828d35017a082c54149e19e3e278254bc233015a54dc999870f26c52786144938d220a0a7c1588307152e0644102927d13c20c64a778f8d12c50c660098a9885130a7c158830704660a2478d80d1063211fc05e820b155d0a2618380d1053e0ac41198289063301b494c809503022a74a9b82b8851308cc15882f9053e3c7c52782db00260a2421f83192b56511c283428985620be414f8f1f0466293c3778acb2b56547ca23818305122e446f44acb85f2516c8b194471bd1293e53f8a4e84173abc1058dbf2a1e36ca557cf1b06b92a5e8208962950738ac6e28cf71c6a38c46c08efb130d04fe02d8013027e11124c3c01f130d293e05e835c92ff45749c98f3891cb12e46cc43079e361fb400985d70fda0c1c15884a900263a94070805b23ee174c7438abb0b5e102422284df03b212d421248a58d9a25fc73948479cd61b2c73647ed9e36) (ReplayFast.packedGroup 6 0x189636881e8895f12bc17341e99e36011c1eb82b1053e0adc15a823f03d218944ab8c088ddb394423d46d180ea0ac415b8097012a004c23d806b0bae259c62941e983d211ea03ac23f05620a7c47e86ed1392005c03a8b9d21721b4419248919ce2188c70545058ac622421ebc2b50a0a0f5c6c840f79bb647fc07b48918d9a12344fe43d79e3608fc15a8891002e306c31292fb1b0636241eb8d8691230adc15a8c1b08f5141644883fb056a141469448919e360ad46c147a1856e2242004c7a10f6e188c00445058a0a0ad478d8a2a912321c48df847a8a0b0adc15a8a95053e0ac451e889114323c7c6c986cb0b7e1bbc54b8a150c662a8c6d68d79061a144428f850516f629cca778b76954712346bd830d16d92a5e46c8d7b07ee35e254ac2b5053e35f2448c29f056228f423f8a19056e0ad46c988911af928f62dd8a9524dd286615882b51b0127f63228fff111527c600f8fc6935b0eeca3248c793be27c450c8a27139a231c502498596860a1c5b446f7810a568437b497389c213741bf839716ad224646c8d768a9f0e9c2a78890851703bc311828a9287053c08749318e223ec2284c5651f1d0c1e28483068b3b1c442ce492d8a222e42350c7111261103639b86a086e3144c2064185830a0dc2493c87111fb004c91341b183621c444a147159eca32da336c7150cd923ce4968f2c91d708147b0489d81a22272419c723106523764b9924e914b10e42168bac913319ac4054897916a186a31ac8dd0c6910360fd840c90ef24e412b487581b625da435c0131385214e16d8d0f16ad03ae11a80ea9057449422244139056104a0c3d18f23c2061a423c8b52165063e1a8818e8efb28844c8843b14451c2e38587290e562e22385cbcb0e622e320dec1ff214606f236fc05d048510be2eb8449089e10bc04b45f1802626622c4c5890a46145c544458995b62f322c0d1eb24ae175474e85af0efa40b45aa4447802622d400b86250e16111a280c013116a005c92b85d5056e0ad414f88770b5e1c2c3a086252416025c74481911d010e060ef8f03083d0d7678d835d07021cd445a80130c4a005c223c7190c35104e42e84de86bb104c35686b30dba1b7c009875f0e1a160430385cd116a0d7411a85890072017451e812313590d761c084130dbe17342c086070d661b741ae85f1029601044d6812316ae2afa209c6570702104c62b8c6f07f23022209c0130e6a17342c086070dd60aec28088b5048617c41c084290826137c95d843d244a4332209c0130b9a1cd437582bb0b02181c28088b504860d341ab838109a205840b48413088d0d762c086070b9a17c439a83632122545c43a889706b918e647e89848be3217432882a28b030e041f94501843a092c36f8ecd13f90e061c08a970026025c0f081db11d50e0600980970b9a1cd41c085e70c710e06009809706ae0e04009809724a617c21c0cf1b0026494c04b920b0e6a06cc28086511ae60e02280c013012e080c0ec85cd0e6a160478d9253008a22d426f84290dba23cc6428425088e2d12093c6a50a02049a3e5c1df0f3b07640dc463986ae372443545819e36494c76644f9a67241a416944c595461092105c097024a04840d582ab056a0aec15f8711041608dc7908a4309f213143fd804509c2166c55d44c5a96e131227cc11b036206ac388885311321e746ff44c59f7634d415c84f9098a229442344f98b02389471a8e2f09f2123457645818bda2b9227ccddf1c4a38d4717848d16e5082e1058092827b04f4168420b856a18e412184f90e220afc15d82b5055606ac0d88121024a18e43e58f1f123601bc034800f057234d45ba8555045616048fb88e5124e52dc5af8fab1662082c0304b7589f2003c38882bf05760ad415581ab0362048409286390f963c7c0378d351d8a08c41cb8d9709ba2aec2c285d70e7a2cc25a5c3f71b5d1f2e0078f1f0296253448d806909c201143a0949d09ba12f425c92110f963484118494d8e76161231cc1ab024206c43888c488a632d4416e8b96818b280c06244f983621c440d5885303d6046c09282ab05760afc44c879d003614c403787130e1e17cc2f784f90c7212e491e46398c72157a44cc94d273a53f444c491f8a2e247a598cbe117ba37a2567c6cf0d9a39ca566cf1f02951c46637807d1e42092415f87110e160ad415d86eb189e46fc125836506ce31f46268c3d18a60b1418686cd16612a5e00987190e1622d430a861b002e092c10e8243241247d2547cf2b242d28f62af891d84563952302c60512391fee8ff87fa93ff4dd431687889327016c00989930d7e171498a487f80b6004c42dca3d13bd1ce695c8a968da71ce41bd467b8ad619121bdc21106f517fe4b58fc085eb357c5ba85c50e4e177419a86a70bfe19ec17a45ff8d4e1c9c8d2885b10fe17fc33f86d2920f050c49c490186d217343038907169602d4307902d224a36dc4ff8ab7044e06341a68900916726c45d2842d1165252e4d884371765232e61a9238916b3c6c521486b8fb61bac2ea47db8b5a36923d2d15f29ca0dfc6ba9545068a21aa0b3c493129503ee0b380fa8ddb27248a4447b847a04fa1d7c07716710ea6353833720410b3676e8e9d059a0ca21a1cd69061a1e943ed8342852f011427042018e66166c22041bd8192232c10040c383fa030a0aec3571009))) (q (q (ReplayFast.packedGroup 6 0x1a3c4bc8359032224cc75b4107815a077c15c8f511d4d03b678d8553019e04542cd857901da00240a387c3015e034405481e503be016c0838f7b12e62772083c05b023e041c23583d513ba214c1bf8da081db033c05780d103b203b408a41479e3602b405481e503b202ac156897d054a1f0c08280f901d228542548b1304a62d9c1238ddf1bc237b46bb83330ad212fa08ac00b08f6090a07bd10324f5002e78d824b06ca076c0f0836706c6315c0a3800b189e04541248c09189a1c448df82c5183630f407b8c7d057a314c1868b2b15560ce40dd8a5c8017002c62b4147828e314c125821d06ca1c640ca953918ea065c124824b03ce0d940ed8367187a30246268711061a306c0048241189e05bc5f982c5029e27e20cbcc5707c60fbc6308c9718cd06561b28369032e01f48d882490c3e092c1b28367001230f40ca8c4c832f11cc62b4195861a313c1628aaa829b016400d4147857631d462b8c1b004e04546048249237e313415e8009187a31f41208ff1189e15ac24991b7239e2fca08acc5707f231ba07bc49311dd03060a782c5061a27e2051c0ef021d01d625a8c3080cb004408d88bc80c719fc90a405f829e12b2005c14700ca0f5c135801f0146124c2b5920c801308fc051814700ca0f5c02f807500c61b2c2b3862304be0c342d392ad00121eec42a88670f46172c320824d0b1a002c36c406380c63c6c1eb81470146188c032805f0d960c546f040638f42018a03ac07500ca051c02f86cb0146188c18a83d680eb3c6c720405f9e36018c0a380a307ae030403a805f01ee4ab43df8775188220f207bc0a3028e188c03283d7062a0cdc4a44075828e0f5c032826b003e028c03a80f7005a04543db92ad061a1e841198dc0822b1fbc0b340f7870603bc10d87470e9e1dbc43387bd01ed030603a814707ae3a841eb81470146018c08a92ad0f6e01d415b8beb00ca0304135411580ca028c03a830d0f4237e2060c623003e03bc3b78867022a19140c8833f22f637e482081e880c7028c0a3862300ca0f5c135801f01de086c03a82b71e362fac0a68195032e067476a81d3088e04546fc876f0e92018c7618385005e15c490c8c17108210041e1861d1d91018e1eb8065032e09ac00f80a301de04543b8875d00ea018c1198ecb1baa0304016804e83a701d40a683d7028e3c6c750406387ae01940cb814704d6007c05180ef043601d422381151bf21a448e982331d9237541c38063005a1d3a0cec195032e03bc24984be832b188c00f80ef1ade35942498505097e0e5418a81950fde1b1c83e8956829b01940a386cb00ea0adc78d8beb01460f5c15a814d033a29040e9419d8d96188c18a8d62829b01940a386cb00ea0adc78d8beb0146188c1eb814d033a0c5469b88d9092235820cec6cb032e098c0e983430d6e12446fb414d80ca051c36580a307ae05340cb82630fb20c2c7de8f1b00ea35720a6c065028e01d415b8f1b17d6028c1eb826b056a05342498d3e829b1b2c311801f1a2a27f40ce414780ea0adc7398f1b056e39141fb8e6c80cb0ac415b8e351e360ac403a80651932326c051862307ae09ac00f80ef1d66190c1c18493047e3afc4fe888b129223a4a15871f0fde05340a387b7255a148c3ac402b89260e0c311801f01de086c4a488e902ce50ac257814d0fde1c7c3db802b254a4ab40b9866080cb3c6c1eb806509260a2a032c0a307ae09ac158828b07ee32542b38623003e12bc0b3942b0d8a1b0c3f780650fe10a2e1588e2484d70a2c158826b047a3c6c68582b707ae0a7c1fd83e119b2343482081910c4909ae1458f1b07ae028c11e8075056e09ac1af8f1b0ace1b2c2ae84930d6e23640e9819119aa0f848208cee8abb33b446c84911a2d09ae1458f1b07ae028c11e807505620adc15a835f0d96157435b826a8abb06448bd8cd286bf349468d428b9e36028c11e807507ae0ac415b8d271a2234641458cf106be1adc3668d2285170adc03a823d1a4e0f5c78d8d190926028c31182b11a220c3422392ad19ba1efc3db877510ce20f433d8191067e0a2c8208d1e86bf06440cb917b19b90c560138493095d09ae3658567014608f41eb8d17092221e20e9c023032e3452051c29f00ea383478d8e0907ee380a032c94911d207bc3db92ad02e64a9431180ef0436124c013838301460c542d38841005619842b7855c805700ac03287468147197c1af812b01de086c01383830fa21f543e787c510e6074c4248dd72622028c2b785fb0b4609ac2f1475982e6466c83e8759110a53dc01581d28fb31f6495649578f6e4ab207bc49301ed21e635b8d15003e33e2376c62320211b4662d8da88cc3547443c93108c87159c2b58eb28a0307cc6234447832e008c0778623061a3e5408a41e991b20a2c76440f78ad603bc31191ca80eb08f478d850103d20f5c158829f056e0ad417c80750dda03dc223819119bd111e04b844681ef03dc67c8d0319ee33cc4a48191284d18966898d0b12923412280c2b7002e3c6c47e801303d20f5c158829f047e08f423d85d30496301462b8bff17f22fc45fb85a10ae60e0c2b5864283d307a43688f1b0c4a0ac414f82b7056a4bec049830105fe01a433082970a02175a330c0170322255c17f86611d05255e88584c3041201148fc8e928da318940c88f1b053e0adc15a8c6508f5) (ReplayFast.packedGroup 6 0x502c2ab46cb8162081405686cb044a1b62365c205015a4ccc9ce92a710ea3e8a058c0ad0d9608941a580b10d991b2e1a595370bde17cc388439986d60cac3659537073217cc2f78a490dd21c460c088ec8dd30dac5248205015a0cac999939d12ed1b2e19580ad044a1b2c10286d98d9a02344bb46cd840a333408f80fd00351b2e195836b1492569c47e86ee8d8f0dac6cd833914d90e6605695371e4623f41cc42d980ae0b62298c36b0d8e0b7477785308d8f29a451945578aae28b2282c29f0d621412362c5c5067640f2361c37f09c114ee2e2853a8d1f2e0c00981c1163e084417c8aa72b0a0dfc6ba837714ae2c7459083450b8a28fc58144839b1a1a3c6c584831b251ade2f9827c8d330c04025469190de0172347cd8d090a1244733468b9b2619fc6c7400b8016330a33dc00b265903d600580f48ce7002c483466180162ce2322c00b0ff5181600586048c87002c5d043af80160eba320c00b127111ee005847a8c63002c74f462580161de230fc00b131517ee0058ac28607002c18140dd8016037209fc00b027d17de00588e48bc7002c74245cb8016235a2e0c00b1b7913c600584f08b4f002c6e845a380162f7a2d0c00b11e5166600585988b1b002c6dc43ab80160eaa2b7c00b191115a60058f2c81fb002c07e4567801623aa18bc00b062d15760058d988a9b002c611450580162d320f6c00b03d9014e00580528853002c21444bf8016209a25ec00b097912be0058ca0895b002c79c447380163c92235c00b1e09112e0058ac0888f002c7c0444380163b1a201c00b1e21071600581c48803002c63943db801623d20b2c00b02c9072e00581ca87af002c497416b801605aa1eac00b12490f0e00589228773002c490439b8016246a1c1c00b12210da6005890e86cf002c93e43658016447a1b1c00b1e4d0d7e005890a8687002c4844321801618c207fc00b01fd0c7e005878e863b002c47f431580161db2158c00b0d150a7e005871a83d7002c0f5428b8016367213bc43b281509d690989b1176a10e472f424f80161cd4358890880db002c13a806d049e090c13b8ca504af095c11388e0849f09d403687ad188a49bc12b82bd11da0c7c127824284eb1a546228659118a004c9378ce1012d09ae16f8a6084bf2b8c5468b6b179e26ec8508b1884a7002c2fb89188497092c570424d83ca4fe2125c0811515092604289a0840307e487641e98f3641520f3cd01029e36420f1c00b0d3107864358a9883b7002c74f844283a719342af41a98016080c4c0419d841e3cc208ac2430d2e04520cbc00b2562103c0c284450b6e12f425d854303c506162078b94828f002c4c4411f80120b0208dd2590895041e12080e081f316bc53b954323da06a2060c00b10ed02a602c816e80c7265c4cd8a44807f15cc54740058f86046c9d04001815e00fc83f80c1015232ec0f280bd01a202b405780cf0f8600fc06080f9001208dc147950105860af40008063000a33fc2b88cfa80c739742b88e46800b02f40028e711b1e3924705801f254a00bc9c2400580b6004c2b88e4b1c2a39346c285fd029e19fc51d4001846e002403185a10002086c2a68e051c16381c0028cf28003047c0008d0119fa33ec6818cf30ac2478c1c28caa8003000472f8e471c3239846c48561020d047e7378e711122363c7248e0b0ac24a941c28794800300042b085631ce500060028e4b1c2a36142fe814f000100160028e211ce63644083c14f0cfe1ba2002c5fd23ba3f1c425801f0f6e364c0028d7c80c74954074806281f3002c15e8237001203a40ec81df04ea243c8ed85530ada0aec152806380c6340467f8cfd19f6340c6798ceb0ac2169c1c291e3043632aa031c0f91cba397c7238e191c0e39846f88de50ac2169c1c28cab00c500ae7388d8f1bd6382c0158e4081f33dec07c8e531b1e39246f58067003e08642bf40f981f217f47108e731b222e4c72540f9820e03e41ed8e16820f39cc6c88e4b0ac627c207cc56123ba0004425814f0e92361c2018d84818300fc11b80090f8602ac06780af015a034405481d900b6004c05e80c106ee03e47158cf71c223bec9808e311df6002414787c1072e241433983b90736389c6d38e2481f3076401f800906ee02b43e180c1015e02a40f2818501f208ac9ad880b19ca1c142f68f711f1903e601f80ad03b200241bb87c3018208dc0c280f9198a17b207cc11f057e03e405687c3007e03040ec800906ee051c0c280cf00b6041c6808ded1b2238340a7830d27e2282a08fc0f900121f0c02d82c10236047c9d640f9807e02b405581d900120ddc3e180c1028e08dc06780a9055a03e4082828f032a041c12f85610cf233ac6f78de70b8235da0cacd011cde39cc7328d6b1b21051e0ca8e208183077c69a828f04e900fe05680a903be051c01f82bd2a920024060831c832b097c6ee40c1807e033c0048243057a1f0c09c8147057e016c0ca8695018106566e28cf71b0238040a782c513f503060ec803f057a00241bb87c3027202b40ef81470152552419082bf019e016c0838d011c1a37346c880c11bd9041e02d80130b8e0332076c0ed1cfe286a076cb4f146100fe00487c30272051c06780af015a016c009811501da167c8af8107032a0b04100811b007e231c71989931c21065600580130b3e041c78d915f0576)) (q (ReplayFast.packedGroup 6 0x181c30785a0830b12d40c2423385ce08b67a6839e802f08b400b8f6a845b3c6c62c8c6307be31c20f6c48d18e1067624684931851005e49380130c0630fc04b9209002e00f4022843d00ba47ac8f68bf5076a318c62f83c51006062200bc5290a4e2f043018927002631fc0ce8c550c1a31dc30785271ae6437c577801718a252b433f8bca833b004c04b852d0a52149c0da8c71183a12440ce91ed17b22f6c5ea846316bd067600980970366482c904860f0c0e24ec00d8147053e43fc18d41898a5a14ac1d0407380e60eba0b1c60d0bd2067438686dd0d6624040c48163054608cc184864309b106762e685e9053e10a442e84d682c7439430680130dba058c904920b0416005c08f880502d7398c36f4163a3aa06fa0afd28b045e06fa05dc0e72816164a02ac05501c100f62688f1f007902e60b0839b256900f612b80bb087a01142eb82030996150c12c812109aa00f40dc80b90bc6357205cc121007a080c0dc81df251603ac0ce403d84ae080c01e813507364ad44aa403d8176095c0af8419007a0584075403d84ae02ec21e805b09aa132c01e854304b202e4101815f24124ef40a381632711057e05d805b007a0c6c04940b981721bc49118f6d07561adc75540bb80b6095c22480bb04ea080c265854302421354349902f02be2014384822c82bf15642d881ed110d02ee14c812104ae080c0b581bf04b2016c26884cb0a8602ec022815f0566120c4594299824205ac9458203037209d410ac0eb1fb905ae2688f1f02d606bc0bf825702424ad417f8fda82d709d412b82590242080c02d84490a860114225816b12be07ac0a581330e12085213ac12104ae080c0ef81b903ca187c17f8fd481770ee42c68419089217ac05d425984ae04849aa825909a2060c2a184cb00b6482c2b492fb09e9096638792b120d5095e885812109961344022819100b6095c0c1906d26aa3c7c38184f708f2175c49a920b18623ada12bd10b09aa13440228257235647ec62289631eda0fd212bd10b09961344022825708ee11d400a855923f23c7c1e9896284af442c09084d1008a016c12b8259126a3644732848b04e909667398f1f142a484a12bd10b008a175a05dc717017611da0b7ca15116502c6772814a807b132c101803d02de077c20b80b082df132c01e81850a8604842688045040605bc0f584bd02ca04c420a856909ea1c242b7416f807a150c26580450302060c0b783b11f560e0a0b7c12103ba080c01e8543099601140c081830ade00e40b784d1030a135421e82590ab2311402284d11e3e175c10181211aba0a6c12b4259807a150c26580450302060c2b783ad082a10f40ee84d11e3e061426a855f0b9e12fc1908d5d04af04842a6811e807b095c78d803c84af0484265820300b609640b0803915f648dc2a98381028e06e201ec1210406058c01e935504ad00f60b182030a8e1c1c09084d509a2011414c8165007a06bc16c879f1e06156462282ca85b3134414c803d0996080c0b281af02c6048426a8045076215543d682cb8536047a14cc4cb07660edc2a9838109960ecc0b1820303d6106c03042598406151c3818121099613440b789611fba04cc92c928b251a154c2aa841f0bee13dc7b6425787ea172c1ee421586d23eac73a419583fa415a0afc74505f5041e3a0861481d701640d440d5882e00e40d440b182ca0eca036c5e9112d01562eb800180020392029c68f1626014c004805500da198c59f8013176a016c50d82150fca21cc3e2872f0c7602c45db9177221a1a12058c055015a004c5da805b143608543f287c50cc62cfc09582cb15b202c42f985ef11c102c60098bb520aa54dc47e82271c420a646cf406d8cc6011c02a805b002602c40368b3f0daa286a058caeb13c62ac40fc9097042901b619d80eb177101561b5805b00aa198c05880ed0676194c27e405580aa01b4a20821301a901b633182db06d6016c07686490ca601b40f44055815a0dac02d866301da015432484c9042607a43398a4b0f36095c2dc81ca80ab0154213805b0db1015606a8f1f015a0dac02d80131f46096407680550c92194c04681e914963a5c12b85bb12c5035616d805b040a21ec02ac36b0aae03b48a286530841014e589868f06d6016c1cc805502be014c06a810705b20b6c0ca855701da48747f0804b0a610b6616c9125063211ec70c42d9846a038206ac68f162603541cc805502be014c16c8223027e0c2c009846528763862232c36b00b6119436c44218fd214c480b430ba082108216cc0ad22f63c8a06ac68f1626014c0af80ad00ae035411a91252a6e55ec99992d90632210c18586db1b9639847038e4701d255043cc922c80a7057c7be82351efa015c12080ad2a9e084c02d95372af64b64389805323fa137212cc0ad044654dc96c871305b1057e02a839906d6016c009842702be10fc12c86cb145e02c42e385db03f20b744578b488bb7273c2ed8a288d970b6c88888fd0c3a3c7c8bd8d5c84b3057c1cc843f06d6004c12c415f8732057c09f82391055057e1b5842702be109c02d86d9032b016c74684d881632ac416e89e280ab02c405686cb032a4ccc96e82bb00a91ba602284d8832b089436580b1040a02b40098235254e04fc04681b50ace34c478f81af016a03fc55b83cf125601142eb8237142e175c49a81948db3) (q (ReplayFast.packedGroup 6 0x59e2d788970bd21e241e683d11ef611a478f83f282073c6c0a540fb979a26dc5448b8915be1c9406ac8bf039a244a048d163179a2a242908bb2811f0f5c2ea40158122023c00a86950f2d024634b8014811f181c00a81cb0b5a2fa203ac31b0889005678d8014802f1a74658866b181d005639d80131a560024521869d012e32c43359209012639d40bb80690486112c36f40038c06023c00180170af61a542cf80130206005403a86b52526025a03ac08f0006005c2bd86950b3e182430885290a4e05b425d94c70c49005608180170a5a14ac24c84b500ea2e9c26b84dd002a10fc01e80908007000c62f408f84ae31c40478c770aca035400b82bd0006059c07d8c271926321c0a7848f033614d207dc08f008e035408180fb1aaa02d4438917b048602b4112856681f7023c02380d5002e090c2c3906900860e2411840d98b5e3a5497d408f8006040c3018c5f17ea035c035808e81ab0adc00b408f81ae03643a8808f007a035422240d98072017200ec01d0f8e036200ed1ff0039036630286dd056100763e3859f003a157a01ac06b0125000e0018c6d01b231643018103006a03ce06b92b500d701a40358660806b00d400b818501f63004400876101e60adc6474185802e126401a8197239a180c2948527030a1384a668bc113fe016c25b86b1089e184414f4185802e126401a8197239a180c0c28103008a0a6c0108189005e20043b0915b009d065e00b869518ed03ce01780210206013c8f280bd032d00d61cf874910961fbc40087dd0ec2159400b849902061bfc0e481d10df214ac15e82b7057e0ab40798299006a0e5401781b11842360460f821f0cf2013c8f38509239a02f420382e30d8221c41a0830d183106c61cf88010ec247942478c8a806b2fb401a848f17f903ce081839f0e92212c2b88017093218b4301839d01ae14247dc85f90cf2113c22491cd008a1ffc18d809080073c6c00181b101e630920d8c1b1000652ec40984a304b230cc11b8259186614b46569219046a2fea0d8c00308fe03cc0d88485195103ce00185d1020607b40798813094609646198275045a2fea13ac0170a5a14ac01783a5074e32b42b6823b8d2a08ce45a859e83db005c1578c8083633c7c61240038006120424481b101e6204c25181ec8363307400b82af1905000e00187ef0e922044a5d81ec800714a429581b108b61164001854b072906c640984a3036207b61cf825903da09040818c2d0b5230e4116c0d719a107b60c4816717d906c640984a304b206241c98017006a06c46008bef0d2a15f4521859e836300d440984a304b206c42c8823b0b5106c601a8813094609640d88235187106c612c823b030a30ec1fb81b0830b061400b41039816040c1fc8c708363062412c8bfd047630da0c2c6950c1a1814322416d8a5a14a4295852717c610f45eb4103830a040c605852d0a5214ac293816d17762ef45d3843f1366020c542819d83060c3a0b6c10301b230940c28c0b002e14b4294852b0a4e0674654819915022a24543843f087a0f9c1fe8c9f195e0f1c8e386e10d6205b20cec0d9030a302c2968527195206740f681b1175507b606c8ca9030a040c605852d0a5208240dc8183175206c620783e7193d067606c8ca9030a040c605852d0a52067402282090372077c0c18ba9087a2a441fe8cae833b040c94580170a5a14a42938bc1175618ac0c193550372076444787ff0aa61094769849909c213b40e54185802e46ac2e84103820631620b6c44f0892011420884291509059e15f80168207129c00b40fb873e062460040f38c4e03cc23040d9a356005a01ac22d254100762d682b0802f3c6c00e8c7f01b2005c01a8c0d195212441058c24806b005c06c801d18fe12340ce820b1821005e06c80fb0566082c07d803518fe040c0d88167102205b4a608017030a0fdc63d41858c06005c6658cc707c2061465f41b181f600d40108c7f0ad61ae20b6c017196a0fdc65c4103802e30a41fb8c2e81f7036400e801718fe14a42938c0d195e32a436480fb105a040a07dc01d181a31fc00b8caf19521b2406c85290a4e03ec081d2070a4903ee00e8c0d01b220bc436820b18fe2044a608ca70e92180c00b8caf19520f9464f8035184a03ec0c28c9c81f714b4295802f0a9d00d606c801d002e00d46068caf19520f9497d8c9e806b036463f82b302061234243819d17fa331c8f980fb006a00cc0d841038566040c00b8ccb01b20f8497d8cbe8207005c13a83f71806005c1fb80d902060904667410398fe009c1fb8603002e08cc65c803900ba05b464894c51992040c0f6427581b20acc1058c1c83db0f7c6604197841630b206cc0d904ea0b2c30140d998b231fc16c81ed0042180c63f82b307c2036406883f7197e065c65a81891e9a0b9a16cc01718f5059e0c48f4d02cd0b2e06b8bf48567007400b8c1307ee304214dcbfd07ee300a14cc021004e2fb213acc0b003b00741fd825684b314b4295930e803b005c00e8f1b195d040e25a840f07662f64081854502c9007600b83f91995005e00e8c631e36005c60583e318b10076301801718fe16bc2e985d5181609645fa801d04af3c6c62c401d803a004c294852b0a4e14fc813804518da2f045de846308e2095a12cc0130c1e181c2d7852b0a4e01cca8492250d6210f42148bbc84af) (ReplayFast.packedGroup 6 0xb96178837906ee1c140eb93ea82ff016c009817e812b02540a184ac81fb1b6c06780fc858312cc1ce8fe6803b0074a39864723f10abe2a9823285533eac1a1429188f24c2c8e44285970210b44d4426d8e06151a133cd891c32397467e8e611ad63962131c08d0eae153212ec25d0a1a09b212ec50b178d076e3a08ce883531b1c4c1417f8636276429980cd131e162a0b7c00b0bad05ae753835882bf3c743db8c432275031640b9046811315ec11d403b8aa62472011d1b101b9005e2eb8e76801b1a6cad1400385b60aa400692df116a05bc0118003232a0abc0af4003807622d400b802302da158416d816f232a48bc8a681db0cc6004c0c891b100ba090c11582af25f63c6c34580890522511c66f814f000614d433f8e448047031401d88b5002e05bc0ed86630586004c0c885bf217206a40bf8e711c6a1a04011807d036a1a2c0b58e351a060a940a7801f04ce383c3d480ef0fce043c3b787710f6e1f2414282e5048e52844c64023818a00ec0bf8e35116a005c0b782db03b6198c85c82c30322251415782a50d1601ec7078023046a03bc681814f021e1dbc3b887b70eba411c8f38e67059239320bfc8b502de0b6c01d81db0cc642e406280170586064433f8e3102fe251415782a50d16382c03d802301de4a9411a87bf19fe1dd44a1417f916a031400b867f1c6200ec0b782c3032206d43458e69092205ac67f82a5003e1bb4705416b80260a6a062c03b116a005c0b7800b05b60aa40ed8663002603140b581a904ba2514105868b029e05fc33f803519fd05fe00980351a0505b6739867f1cdd05ae85c91b1128a15d4131867f1ce5005e0ed800d05b60aa4005816b018a005c5b1416b82de0b6c00682af02d60a941cb84df002622d416d82a9001a076c0b78663292a29e45d78b6b171a26ec21686f682d722d416d800d0076076c0b780130582360414782910f1206fc0b68741020e186c904816a82db137c00582db0cea4c2c0a08edb27da08ac0bf806f19ee053c4b6816d1c5d0abe16d800d02de0494155950a83b705bc45a81db229a4dfa0edc18102de0b6c1a5937f2a3616b411588ec835337ac33f8dee82df003416d82a916ad00ee16d82a9001a2d5c01d812505b60abc006950a8077567400680130712024c01d839b0412137a01dc2bd1ff9005e19d832d05c62dfa006c00d05b622d42ac85551ae100360068341001647aa006c8b50682004c16d800d0c0e076c335800b0baa16bc00b84cf088a1604121805d035200ca00bc8b506820b6c006860703b60d3c335868d1d3a002c2ea85af1e3619a400a82a902de090c00b801102fa08c43ce889e802f004c39d82a91f96005c51a894d23b6285401d84c5116505be00993091f964874a4a816e869f0b6c45a8341002a1cec15f8f210dc635b21a0c8b505b616aa190c12d265d04f6114813c863727dc90189ee862b05cc12388d4861b45641a588f8861722d430b419581060652184ce431e5238e217dc01326e610fc659926d05f624d44688e6b1c864ebc5a542fb9d164dd216cca6f09b50b2e00a8634806700cc21241a9916a004c0d486de856f567415e8e988567137420284d685374aec02e92e71e8e0c72126c4c1082e093214cce1d1c260fdc710427b9c0638f46e387b91c6d09d607593f6837b027c0de4259a5f616f2015cfdb1ffa32f40754003800600aa12bc0031f6908b600190e6843f000c9bc4219800643a210ac0030f21074600187528393000c38041b9800621220b1c0031089002e005865702c506c66c8848f1cd506bea918d7f1c2638742478abc82c7002c329815d052d03b615e8804815702ac72f83eb1cd502ae0558e3b07e238fa055c3ed1111002ea5b835702c606bc07681b1001650640df811f01561cd490583c2835f3c6c0d741b1a1ca0d3c8a581be835f52dc0b1800b008a0d5c0df8ffd25f62bcc227806082c7058ca5b41a98072090a0b1c12502c601141ab880524362e6a0b1c0450e6a22d40d488970c2a0d7415d8163088906a615d9418832f080c0dc928b03be08520a8c7330a0d03b61ab94b7283234ac13d8eff044e09f43af86eb0e6a489a071c7350bd6225a055c92707b231e2033c1350351002e7d080450026081403380ab01ae023406883572b0634c407188b92a3e3ff40c1800901da1bbc08f84e907b2202c00540ed80b6004c32686530cae554c78f815100a609a41ea8197001603b4a918e1d16de13fc5b841978452203ca38824282a32f9459b926881c702ac1ab8067035611ac10280d10bf6049402d86e8815702ac9538067008a0542055c20500ae0d5c4bb4067840a019c07183571dfd019e0d880ad0f86019c8d8829326cd019e0d88197035e1f0c07480cf0156072478d8fc503a2019a0f6d1f70b3e1f6c0f14067817a37947238e3b19fa08640108e4f00ce15fa0e8c08d0026550c2db8f6b27965414158948e839306c405581af03920ed42c380cf0012090a0e4c1b1019e065c0228f1b1cba391c71d8cfd00421594017805b017a30ac91f847f095613620d8c20501ca023440d893106ae547a0d7c205035d065e10280450312065c0d7c0af01ca07240d78057015e023410286db062a03fc20f8f330361072604689311036547a0d8cf6d0a7a154c57d4197808a0c620c4c0e3015e0c620c2c6070e0e059a0b6c91f1471))))) (q (q (q (ReplayFast.packedGroup 6 0x17f40029545072a035c5228d4d033239b20c7c0091eea1c1c382837f00ba4aec9848221063a00b497c84ef031d0c5e004837f046a011c02d816102d208848928307006a1e4c570899d13322a9456f948d03fe3522183c34507a90bc6a9b869085df2f3c1718b8a8597177481e429580b6004c4fa8b0d05c62c9a100c34b2a360a349bf822b1dfa1aec47d41b381ca096a0d6c523118506ae171812b09ce117c1009177130e49ea0d3c3511f52081c0c1839100ea06ea0bbc109065653ba09fc3531f5103b60d3906681630c1c37d8320812700f45c44075824a01d409084dd01261a5c0468931027d024e090807501261674177814280eb06d40d5820b062e02341af8ccc80d322b422240678a720012001c013012e06b4004801325f63c6c0338003142d019e009809300d248240bb80b1116a06b408381b304060d8c03385551a8201d2033c0132412024c0348067040605dc1b188b5035a453490580b1020e4cdc00492fb05963c6c1058a1701da002c83582f108fa12a430c892d0b2906b600581b30596004c30791eb24ae1754904809307ae05dc03481ad04060d8c0338676835b004c00492fb1e3606b20d9c8b5016206ca133ce411b0639146e388ef1c0506ce30d87350e82004c30b92fb2416495c744826681633c6c69780b10bca004c1058009036600ac00182988367002c2ea40b18162179414a85d48163004c45a861725f634bc0d980f3041600242f585e7016206b600181ac85ff00f404b41a9884e06a213ac0d700b9062617f82748267109c0c440a9826602a218bc1d706810bce0f2831680770bcc01d439585760af46c9438f89a212ba1c1c32b12510e061b5871486d31c34336434f851a13e205fc1f1017d0d0e3998d2c868307942fd432d80722b9a18fc4f105150c5e0eb85f6862b0a34168424fa3d617543188c4482cf251469d416590d2059491285e90c860d7456684d702d210f485d4165802601cc08140e58a6e059c009824f02ce0c5c29b81e1015e0c542138183040a0cb41e48165299e1c3c506831f00ae03920b2c3150a6e07842138167015e0cb41e48183040a0c5c0b283410d62283418f434182ce004c549432d8f3e1c3c835431782ce0c5429b81e1084e0c5c0c1832d299e114c1e4820502ca016c1a084d8863f34c418f43418cf602bc09d8567063d0cb629b831502ce0c5c0c1805b0e1e4a4c196846f09b10c7e102831f29b10cb610281e1015e17dc33d431782ce004c29b824f8a323b3a0b3c3150a6e07842138539062e059c288894a82cf1ac42f4911b02ce0f1c3258dc9049e2d120b3c73502ce1b9a18bc4370a2e26f218ac437086a13fc4da801317850b9e564903c85cb18a486181cd119220d2164c51727c90ae619f81f50a36171429d86fd2041000600080e084ef0ce413b42b58b624a8c12a416f802605ba110c44d0441099e0f0800484433be400241eb889e001203bc8ad003601dc3cf41a9a99e0c620cdcf870f9a0c5203bc07703d5057e335884e8237109c29c896f1385044e78d8abe80c3487434c405f811a1b32019c72b0e4e2b42018c7210b86156a016c03900650016002849701560fcc06c8060800b00b400280311cc212946c480091c320ab40af40318c76001423f802d1e360c5c72e805f1b1201841f9806f21f900160898e611cb200b408d8d89033638ec2438031000a0fec6a24005856a0aec10580051c5644149c6805329ca07ac134820505560ae40d48d9a8063046c6c4802d033639640898e611c76121c18b8e5d056a386472f82bb0442082c6958013220a23f41558237057200c4703838f1b960b14597422187e6066e08d8f211b11046e089811b1e3e017a08dc1131cc23964245802d1cba3c7c18b41139cb2044c15f82e51b11044e08982bf1b11044e72c80f1005a33f400f80091c32053c08987710eba046c72e89eb0591046e016808904ce33f2016cf1b023636240cd802d055a3982016ce3b023636241208e5d004e124c016411b84820afc7308e5d046a08f46e58e1904420cb2018cdcb1c7633f401082c305ce1fbc78e80312276391c2b6811a865b0aac70343179c7633f4010802d9c760c5c6c480091c320c8c73082ad1c0e03bc4f58cfd046a00b46e543238cfe251a18bce3b0aca0e543f9885705560afc7038e610c4600249008e1885cb1224164cf1f1c75017e7308241001238ec72c848901e233f402f8e1884cf479c723415f805a372c11b815f19fa053c00f8e0705b603bc0848f1f08fe044c3b8875d23ca391c25082c904cd057e72e8cfd1c0e03bc0848e3b28ea27aa016ce0701de0b141728cfd003e053c016815f0eb60142172c24105b608740cd824283ab08543d882708337381c11a8dcb0482397411e8e1902120cb40cd91ab28e9066e11e8e190482397411a8dcb1c0e0cb472d82c502120af4715819b03aa002c32b9589148a298ca8d81a883ab0af471582351b9608f470c8e07058a0d040ea951b05a20b947fe812883ab0af470c81d516b6299c402958514020b8c59d41d5857a38ac72d8e190d9e397c1a18317148a0cec19a8a5f14ba0ddca8b81d5064d0c5e72d82bd1c561b3c72f880526ee000cac28d2b22960c5c4ec8323071e0cec595434394c647ec402800286833ebc32a95a3166a1dcc5a8432d8212398455688ee85e311fca238fd917c1) (ReplayFast.packedGroup 6 0x5c0298009295a111483480af084a16bc56240538ca600241a1403390c6219441d87eb2632417c5c4401d8e5e00cc5694017803a3c6c00b802501f2433200ecf1b11a2005e00e8017002607b200ec017003a0abc21f8f7b1e360a6a00ec00900a6005c17d8f1b01a2084c21f805b0e7a132400e92e1054a11ac7d78143099e0a2c037401d802e10fc068802500a613240c5859b0e7a0bec78d821300b601ec02f8095011a133c145801d0d9a284c0ee806f879e0a6a02fc0091e3652c40af951b011a01bc094867c80a708dc00bc0250012034421f8243002e014c1218f1b0426342414d40538426004c2eb816f23ee174c39b915d095a0f5c1678230802f009421f8009048641fc78d8d2b044e0894111826901a252c403c801725c20aeca23838f00a5005e0098a83002e017c4ba40799a56016c15f82bd01122d5c4708cc50caa19242f7807903d1022602d8013017a33d47098e1f1c4238546bf801f19ae24d47e3800b2b2e171c151407b84661cf4220823f113501e62dc81cb1889018621690f6804b034c03d8241030e0c0445080d701b6016c106804b1dc61ccc33286670cd23c6c2af8025099e0c7c0a894c30b824332012c18706020904106804b0cce1994771807b01a601e4450827d0e66157c06b84e905763c6c012808901b6168c02b85850cd234e402d8013088a0184ae183c708fe17041ed823902263d643c9832304f508e603d8241030e0c04450820d01b6012c334801300ae34e4ae186670cca3b8c2af8445078e016c2e08f1b22be035c35f944e841b01ec0c38241060232c48af807900ae08347b3818722be015c106880901ae036c1a584e501ae3c7c00985d711a1083602b80d701b625dc1208187060201ec06b80790026175c6588db122be04a47198d3d1e360fec71241a380b6004c5e78b8b12b6288a0c3c20d00f2035c069842700b6004c0c385d703460be411c82eb1d5a3c8c57089df158e250455241a38026061c2eb820d00f201ec06b84270482016c71081a302da2b8457c89e70f4a2ad4569911103f22aa41658acf1cd5061e106807900f6035c12081870012044c0d18f1b01ae004c37185d2834739cc73781a3046a3c6c15d82a51b9a364454e88ef1c19061e03c95a71f3e002c106842700b6004c570818701122a9496f94271761083606b85bf0fd9061e7cf8ac6811301e441289d480f301e40c380891e4223f421f861d01ae35720c3c0db01a601e421f861d0a86015c02d801301fe1b6c32084b926ae061c23e92c704a5061e8308ec10e1e16e41068254811301e406b88fd087e1874044813b9e3e3572044c07b275101e602b829700f2488c2dd88e701a6015c00d80db06ca04ec07f818709ee1c0c044429791fa035c07acf1b1ab9022603d80d30482016c386870f04fe08e4925407b80120a5c15680db15fe002c069805b0cae03d437288fd00ae17fc9b08f1b0532035c11a807b056e386c0444299852e194c57f4297a356035c46841978242065a039c073244909de02d8bcb151a26ec5c68bcf04ee2b8a136c97b010618bc53a423f855e1abc158423b83be076413684f6837f2e2c21989a8835f38bc70884e3171d022602d89d9035d007611f86950112004c15e94e5003a08ec02d857d0af246ac15682d316ae0a62044c2bd011246ac45a801d012e2342044c23b0d2a0abc044829700163ff446d8ed3037e201426f41bf8d2a08ec0058577055e0a5c0df8309011246aca7782091eda1c2421282a90e82007414e4297894a048414b87ac8613079477f859d19790c1e023860a86071dec40f887303270664837802f03250bfe3918517077d0bce123904d264a05cc19986f32285064e392835b0d12464c671865d0ac63e3c2b8863d10961d343a48841032621342ef81c8852311fc1488a1485e304a459e8a4885475014522411d816e1f2c059811c847b2c2412d8b14818316c4060410f80720c0a074c5c503cd028e35786ad112a32c2038c121040602a443e405180e201e4212402780b60bfa003c0270eee043c074811109260b5c05181090726014400382f11c1e2854249810908fe11e425b863705e64fec11e823527da0a44152930d0c660b94183830905460c9c42d8e72861311fc1c986c314a229fc2d989d8860f2bc4005880d148e27444e5853320310bc6013877705ae028c1568e0885cb05a4320814c80a30904003c0270ec21ddc05182d70222124c087800700a2340c1568d0685af123c088429b8536165214ec4491ef6258a0f6d37303d90a6e5a5830883af4c2c14d907705ae136426e81d702f50a6e382866b056509d629080812689085e28d82e4833307e44108c4681db03b4863418f971a0cf454640cfa96207045728bcd03f6004c5e890c9163503162ac85af083900b6004837f005a46441de95a306f220347dd805d09be1c1497c916b02ae39b2016c31700120dfc11a80c50422017495d829b044244940168793133a07aa016c8bb278200b2062c2351b9e085c1208e710ae639cc2b0831700120dfc8bf8f7509c2137c383847f09564c2c17880c511760c1c72b813b09720e1c2d2829d1cce383c313855108b90316004823506fe0c5c8bf84df0956138423f8f750e0e373c7118e73031e015c0cc879304ea001454c94bd019e1b6c07e80ff1c1e399c16280c4833300241208e7115c2)) (q (ReplayFast.packedGroup 6 0x183492b824f196200547798a10802b0014012803b1e821bc400485e9084a02cc05b8c0712c200e455991eb09a6093c1188015029a3c6c0ef843d020a0a4c15284fb00e2055c1488036807300ec2f480251e8210940598009016e301c4b0814d000a3c6c30781d91eea0794378925723d6030405c8235008604e433b84c7096e19645088065054a00e2020c025229e03142f486b1157218e201dc03b000a03cc78d801300e6433201dcf1b000a0024001814b0c1e181c22290cd0b5e52bc91c922508021754578800f0082268a01ac009007639e2012c009004a41fc0818025006a305201cc2f1035d00960268235009a17a401a80250c1e23c414f84bb021d0096026802523a200d48f54025804a0134009803923e600d45088f4129a1009602688b50012004c01c86df02c217a40b4807702a63c6c8f98035020204142f488b5022e0ab442382a50526000c0db81291a9e00942548b8e809b002445a824320d212ec2f48035008617542c083cb1015010e307808e806b002478d80350bd201340a5804324f2111a026c0350bd21cd40048039116a0d74223886924f2190c26b843d056500d678d87350026002483f814b258a00e401a886923e611cc1ae836908864a1c6a192372a2e1b7428284b513b628545c74037802600240318d5b2a2e2922019c07112ea17fca134031898e2e12014cb5d16d60b7c59640258da23602011c007000900860728fe0802f01d41bb40078046001c00b8427002600a40108ca31dd100860128029006e001c02d801700462994010910f084e00c45e589c717122a24019804f009a08f2027c05b144202b4331827f1dc22d02018c025005200dc003805b002e008c5328021221e109c98c825b106e1f14864823d015a198c13f821d161d009601480370046001c00b84270026013c0128031149a502c5cf8b6114f64924826404f805200dc003805b002e008c5328b571bea198c8648a788063008401888fd221e013c056827f044e09440e9834d0ddd013e01b8023000e005c02d84df268605fa014c029006f014c01040318042014c010910f20aa001c02d8017004629942138029006200dc02790c90479013e010910f20aa008c00b8b89002e008c213823d0026005c003805b004629941c087e710be109c026c5dd2a4100de00b80131792008c21381a2806300a4010910f20aa008c0038017084e016c0098031052a03343108a4d004a502c53d82f316c100960098025173100c60148021221e41540118007002e016c018831b0c42013401b8b0b13e60b8c592404d93da2c041718b04806f109c39688b7209a294a018c029000e016c00b802314ca43246fa40298046005c213805b25be2a6a012c05b00262f9c1718a3680474d84010c007002600a417c94e5065600840118ae1148a3d5c02d80cf13d1008e010802905f2539419580250422544c0e0802322fe001c02d8031006e275c52d804d14e500de00382110382544c01b82f925961c74826898f160d0136123802519d637740a782bb1aed00de0098aa116520bcc5be4031884e016c0098031009a274c01b8a08809b109c00981fb009a29c43539072809b00942138013011617242eb930512d204240f340378752430c41a87810a364c8413087d68063109c02d82b9138a07ec01886fd059100c6213927110c620ec00b81fb25d62a7c29d4021802600a417c80250422544c0e08023006e5394026801700422de42e289690bae00c2010c02904220be48bf81c12a26009401194e5006e013400b8013009e37742eb824700423882027c017162a005c012842700b6004c6af8247146e2f9c67582e1029e137c5a982a71aed013600b8bcc8063001c00b8427002629640128d011bda005c02d8031140e0aec0f3403180b6004c1238b2313e607bc0184037802e2b7a018c14f006100a602f80078012001a010c5c51645001e02d80790016005caa28aff000e01bc046802100522794735402980f2551402d800b15fe001c037808d00421afc046800b15fe00943ab846b1146079a010c01315c2016c005887f004222648b685c315a900862e18c5c800f01e4005820503223c6c01280210e720d2c06e8f5b05760af46a8814f10fe390c54e80068043551403c800b002e109c009808d004200dc01480212a8a016c03c8017004a01340f3812511461a84233846a809b3c6c72180251a0200dc04680d100b6002c10281911406338448186f5009a364444e899f05350136003847f091215747324007800e1fdc05e804d022100de78d80371c660d2c7de829a8043551403c81911e36009405e8021006e34047218e33036a36440f381b11cd6001c16b87f7009b1dc4445875d1cde013411b8dcc806f002c00b8427002602ea010c08d0016005c2138013004200a6073887f0b26256c16e833b15ee22642e38b5880430cac02d800b040a3c6c00b8025017a560c7358d3100520084027812505560afc01b95ab159e1d0a027c70903ce280a010ce6b1c863404288950d1cde08dc6e680211856013c2a4856b0eb639cc78e82ad22760b147064079802e109c009816f0016551471080e704b6164c960406f840a005c012840880bf016c00b8a65084e004c4ba89351dae3b9c77485891eae0b9c5c44053804a014c08a910f093e078a029d10f0ca6014c34d80a303c5014e399910f0ca6) (ReplayFast.packedGroup 6 0x14e2013c02b1bea109c01a82e3006e009c4e040378026451a01ac02b149e00ac21380270ef900ae01a803705c6109c0158027144500ae01a802b006e00ec1718439132100ee1718a2700320b6c00982130cc6288c53c85dd0076281499c828d143a4b7c32e833b008242f40c08eed0619010639582e306b60dcc3f081630d4a0a2450f403b85c6004c51180190cc629e4a3392de806f00d4015842700322f4c01b89bb0026198c5e78a7908562ebc01d8b6b28ce2b8a01dc0af00262f3c2e180190cc628940fc82db26720a3409e92df083e0cec45d91571e8a2f1201cd46716d500de01a8a25084e10e4216803705dd00d602d802b006a00e44dd4035803200ac395803d00b6109c01d89bd132a0cf486381f30a461f8c42c8041006a26e42e186d705ee1bf433f94068083016c21389af0856009c4dc403b807a0b6c020803b007a083c09a842704ba101485d84d103ae1c1438388a5099641a416a842308f208ea020c427087210b45458035150100ee01e897503fa1cac01e805b05b60dcc3f487870ed602fc29f815b01860424183403997a600f45468427214a10b45e78037975e00d600a87411e7500ae213802b006a259453e40358e6e1012015c737084e00a4202802a80632f0c1508ae0805710e49ef4029884e009e00a830a80332d5c02d897b0032009c01484270056234c39b8439085a5084036878c8057109c21d843128421e3400a88b50e6a3dda014c02b004e00645ab805b12f60574317803106560d3482481590052234c06a87850e6e4f3c3c6843d080900c60158b57004e057402d826d003218bc0ac80970672356a015c02700322d5c015815d0c5d00ae5ab85190a3e234c2688b8e804f00645a3802b0c5e148c5ab805b12f600645a38027006a027c01888d3041e00ac31790c70fd21dac3c3833d05b600dc213826d214a4664061942102e2011c00a88b50c261d042688403159900de5ab805b12f60064015862f0e4a03540ac403595fa2c62018c019005618bc19e8b5700b6233c4bd402b80562d5a013cb57004e00ae00c805b12f600f446981590676233a013c019004e50845ab805b12f610e400c802728422d5c02d897b00564294546402b80322d5c02d826d0071009e00c8015116a17ac30b8107084e234c013802b05be2bd4530402b831e0e345464027916a17ac00a81070c2e2d5c01b844500b621c4816401996ae016c4bd82db00762c2400c8b47004e2e2c00a88b50bd6041c469802b14ea0484101804101520264050818912b240bc5c08131016a014400d402b9716005445a8617084e085c563402796ae016c4bd8019168e00ac53a8031171217e45c68159006a17140139136806310ec15c8ac6805717e400c803b16122e34599865f16ae016c4bd82db012600f40908203008207fc21d80a90132073c050895917020b045c2401996ae0b6c00c812106ae00aa00cc03b16122d5c02d897b0032109c21c80e3171500665ab805b04da29d44bd802500762c24599893d127e26fc56580311712083c39b84d109962e3c5c2851f025e013410c80990142010c5c089a50bea1d9c3b2828b02b2207c3c0904500322d745c386b3031a13da026c17502e62e1c5ae834d1181010e0e6809b013a09e4052810b08aa0684a0683a280632ccc5c6893d127e2d5c02d897b137e1ca428c84db05b214bc41b81cd0136027413c881f1d76029408580f1171e0e8c018404196ae016c020897a80772d5c02d897b013e00ec049800b008307fc5a382ff010a2b1a01dc041171622d400a8b5700b625ec04f8b8d14ea00ec39a8159006a010c38588d3009a14bc2818515170e2abc5c7404d802a109c7bb897080872d5c02d8b8d12f601045c58159006a009445a801503b6010c5c38b81050a436c8188060808701045c58015116a076c5c0803b16ae134402d815907fe3c7c04b834d050a35744d68028807729d45ab805b12f600940208b8b116a005404f8b8d1666197c5658b470e3e010c5c481db1702178401d8b8709a22e3c31f8521050a09b410f80c916ba1d8c35e818d1f0e201c1388815048a0eec1949093099611e2021ca75168e2d5c02d897b013e4502020cb570bba0104049804300162e1c5ab805b12f607fc5c68b330cbe2b2c4198b4680872d5c02d897b03fe177445584f3168d00ee3528175007501065ab805b12f600942ee8b8d0e4e027c20381588077027c0e482570f6a0b1c441403985be00e40ac8339067629840058b4680730b7c48a89170e56016c4bd81fd028a0dcc84487e9039a026c04e883b0f0e1dac0638279014a00e485b88d2807300f42688a61171e042c0cf403785b6065a01acd67010209aa012c1f103fa29d200ac8b51e36005421380250e8200d430d8013012e00540c2842707b900d60128015084e442a012c015084e00940f080c50baa0054213802503c217a4009811b1196031400487350d62010445a829f02ca104a00ac025001200ec2f480050c1a183c21e80150b9a21a401b835d006a135c2cc8643026e10a40e28ed30d6224ec7ec82e9023d00de01d8005002a18340048869087a0d7427040158076001421e860f0bd200940048f410de2109405b8f1b002a47ac01b870d007208c44868ede8073004c02e814a806f010c0024015807617a40128f41084a02cc05b8009180e00e426684d3000a))) (q (q (ReplayFast.packedGroup 6 0xd40fc801b0d8a193a00dcb8d006a007c53c800b151a0ce42e39084802300a400c82db0e1a1a7c387801d14f24b7c0089339051a1acc1a782d505a6193c0f2821d003e171400d8b8d144a00d40fc833b0595007e01293de80371c7c2e2801b006a0cec30081c70595006e2ee8361170a197446f822d1702109c211401194f20d8496f869f004a006416d8011006e006c17782e30bba1c9c5ae824705ea193c3588b8720f61f4c3e787b10372257432e821d26162e1200ec019001f04d402d800e80372e345e78b1903862daa008ca0f1446070c502400f805200940138019003a29e496f866f055e00fc01d8011001e1c34357822f0c9e38c471a867f0071004600c8027003a4b7c337803f005229e401282db07120af41568d8105a2380411a9069043603bc67b8e27029e007c1c2802f141e264451180a5006a027c03f91a0801f0064013801d25be19bc01f82af05860b6c020800f002208a400d82432aea00ca020c019004e007496f866f007e0abc02e80411b0238c467b87f51c69010601d801d003219bc1578029004a009c16d82a5045e0e5c38287130082002c0218b8d006a097a021c0970a7e059a020c02510120d6426f8209061e151c1ea842f04b100e65c68039179d00ee00e80190cde0abc2a992df004a009c16d935b051a0c5435d82d5027a08d401d87050e2625ac99382cd0c9e010451280e9179d010649a816c807f0b6c1958037051a1aec08f813d007725ac471401d804e006416d801d007e00ec01b888d051a0c5438682351fba0c9201fc2db0032009401382a5045e0e5c168871320d208d44b0860b119a088201dc2db003200940208145004e3604718803b046a182c9fb82770cfe38d41c482ad1e36135c7008e2508fe126a01dc2c305b6339c6e282ad1c6a00ec2b1867f007e33da020c2af046e395201dc2c3048208d40a98032806f509c00585ec80673c6c7188e271b8a38946c08a7f0ea900760148025004e006416d8aa515c22664563801d013e07f401a8037051a0a3c152803b008e053402c82e5019601ac019907080772b1c30593f714d62d9201bc2d1046a3f7430593f707062d92013c2db00324d6c01482ab057e0aec1cb82d105aa41a410e82370e2600dc10580270232048c0908fcb1e3e00ec5f08ad880770b6c01d8b8d1ace059a01dc02505b600d49e7803b02ce2f84031403b93762c6473e8a8c804f00a401282db14f24b7c0138427007629f49e7809f117e01045e78a8d234e002c2e2864e80830b8c26e8125139900ee5c6816709ba04946b34027804a0b6c0028027171a06fc0b38b8109ba359c08e8422806f1c3411a802500b6001c2748a7925be193c0029105004e0c945c68b8b05ea2d7200dc01b054a04f2014c6630031009600c82db002a00dc01d8025008200a4021804f161200d400a804f1612004c85b940b107201343b48047018e0924552404f916a444c80240438052009401d80190b1e2c52014c041004a1c2c00c803b026a004c16d809f008600a402781fd117e01440238f0d0ed220e43f383730656014c101814700e1014e85b8a8880a30104012870b008600a404f82db002600dc01d8019026a013c45f93f715120134a05404f8e162e240ff854110721da406580c9008e4fdc6b34043802a010c213830a8087010404f80250e16006401d813505b6013c5c481ff0a8220e43b480cb0192011c9fb8042809f01040128019007600dc16d8b65009a011c4148769107242dc56f404d826a4fdc4588975264e509a020c025002600644d489b7006a2664a0588b706760ce44d389bd0d522652012c019007604d445a801500260b6c01e874103b60104027804d004a26a44dd8995135e1cac0f98339014e17841b987e11f0e066c13989a7043a0c52012c03d116a009404f803d002a004c30b9195020e109c83b85d90a7e0874064909f04e5013602689a0809f22d4802404d96122c6452a8b11049200d4395833901424222020c03b003217c4020858f1549010600a88b503b600ec0098ac715ae2b8c01a872b158e00f4012853f00c2422c3b1832b12ea201c1ff8adc807722d400a80130032198c53c804d1352283c0fb803b03b62e041428041158d00ee0268b8d002626a400c8663007629e2026c0190cc629e4009803514fa01343858df5009e06f2026c01314fa07f401a80190cc629e445a801503b611b496f8041802a02148628763100e20541dd800301e900de01b8015116a01340ed8df50e16006416d8e8d14f2004c0208a7d006a06f401b8013008229f4027c08525bd013601b8013008229f401a801905b63a3453c930b043a0054236902b0f161ecc1dd883b0ed642dc94f8df500fa130c09d4041803200dc16d8e8d14f24c2c10e8013171a283c02681a5008211446fa84c31be62e0481587b30ed61ebc40c89a903ee0a14030878b1ede0f9c1f1814f0929013600989a9171a006416d8e8d006e29e445a801503b600ee6fa837d158d00de00c82db116a0054265870b0076500c00989a91d1a2c2404f84cb171200dc53a80430a3214ba021ca750026020c4d4404193524c2c10e8971170240ac3d9883b09b500ee45a80150c2e00d416d8019006e22d400a84c7107e00d400989750122502c07d4037a61608ac0a08675072e00f49fb80eb000a09340828068806b00ac013805b0052) (ReplayFast.packedGroup 6 0x2f44019c009027d00ae004837f179e005c5da863f001e2a2c5e481f5246624dc979865b09c22da44468b42801f2f3c015803d001e00cc182802180422f22019c017176a00f45e4805b13720cac4d5803a801f00ac01e800900662f44a788b8b006a3ba4195800e8067005c5da8bcf005600f45e4805b1372144c007832b114e3f843538b8b068e2da2007c02b060a003a015cbcf0012005c5da8a2300162f4431f802b003e0b845a18351050e3ea45708b69225e2f22015cbcf002e2ed40048a2300162f4431f84dd09c200cc7d48b8b03f2312c015865f06622d0c99c8b688067005c00484e100162f445e7832b005600be1bf8b8a8057005c5da863f14460dbc0fc8c4b0fc61bec42c851d11ed00865c581b315d1005e004802b00422034570801715162f4419f803317921c8c015802f00422f0c8bc824b29ca26e2015c32b005e2f0c00b8a8b02ea00cca298021179200e4003800500460844176807d24be00ac5e78651006d005e01980170063016c01840178042081c01f804116d219c400b84ea8083002c01f802f178600cc5e484ff17a22b8449983350bae3af201fc0331792288c0fd8021005e2f0c195835517a224d4093403b80162f42010c033004200c629c81ea804300bc0198b8b00422a2c5e48731006100860118005000e00cc5e4802f178608140f082ed0a7a0234570802102fa06047788b690502414458b40218066008c0028205000e0bb4046802f03c214f42d3951f0656008201cc03300ce00cc2274037800a00dc5c58f7f05f22c5c3698ae106920bcc5b4403780b60dac7f0901906560cbc16d930116d213a49d9403380662f4439b8039282a00da01cc007006f26e42678bcf006e2a2ca588b8b0066134400f85010fca21cc40f877b0fc2288c0f9802f178605d49e7835b08fe130c5df812d19c6066483784570d12074402480a10ff900cea588b8b006e2a2c0178bc30a1e00ca01bd4b1171600f451181f9005e2f0c0228bd1099e007c24e8ae0806707cc35180ed067a0fa4858402f806e133c01d8033006e00bc5e88045007e02f400f8009012e044a017c03f006e130c5df8033005e133c01c81a7171500e65118bcf0e3e04b41b582e3007205dc07b402f807e288c01d802f171500fe2688036807752c401b4039979e1c7c51181f712a2254c5c5801f0f561f943f58302806f00cc5e48437017a07aa019c9b9000e00e45c5803717a2259401940399f3e0844002800700aa2b8201bc9b900b6288c0118005000e07e401482050306049406f81bb15c20cac3a58dd90042098c3f284cf16861dec3e2887303562f3a019c02317921ac47cf8b8b00660cac418803501ca2ba2019cf9f171600860118021179100be545802903f21c94360836b1aa60dcc3f48023035a26e2014c1f90e4a1b041b58d5306e61fa43c3883b151600a40198bb5005e253c5e440338a424d12017c36b0d8207e43928d5306e61f94439881f0ef61fac4a8895309862efc2678bcf05de064a014c07d084e2a2c0418029137100b697d829a80572f2454586ab17a100a600280e0804b0ce40459052803b0dfc0038025001e165a002c009000e0014015801d0052090418c8eeb035100ae0098241003a55846fd8f1b000e02aa014c007003a009e109817a804b001c0098026803b00740038013004a009e4b285d6804b009400e837f001e004c49a8e20804b009c00ec01d000e001418c80250016001c82088a8804b001c00280251e36102a012c01d1aea003a00ec023004a06a4383800706324f8c78d8057015e016c98b800f1c26137c1f7801d1a75009602b8023063202bc003805b005216d40158211004a0c4c8348ba3065900ae007897509be384499c83588053008c0148319015e0844120802500ae001c965870708a6224c07f94bd126203f4a728f1b00b6004c11a82bd01b200b450a859704ce368c01583ed1cdd00ae33f8435179500a602b8023063202bc78d805b001e384c26f82352af60f04057800729b627842b389751c220a94404816a804b08441bf8132803b159c8204003800600543f6401b94a230c40434019802a175a008c05b00222f2429c801907150046008801986722b82008c019279e016c4dc80832116422458b80a100222eb200cd3cf179e0dac01581f3188e1f94439805b1372020c26884cb176a2efc28f865d10c222043438b6917a218ec359834d1cf500461b5802900b626e49e78011039a0062008c05b13720044a989124803313445da851f12262b82008d14f084e0652007c019001e00a400c82db14f24b7c00f85dd00360074327800b002200dc012803505c628144e690a1281629f46fa8027800e2592012c2c3141e29d40f78b5d048e05cc012828306221f443e9881f0f6209bc868821d11ba4c2c8c98b84804b091c1cb813d170a04b40128b81004e027c4d48007221e533c83483b70b060b4a013c36103a900961b080a71dea1ec410a4011803a193c008802900320b6c1468621069a4ecc15a90e2803b007c01492df00361c9c53c85dd06c2004400c82db0d820bd42e2801d141e2d7499c828d26fe2e1453a89750cba04b40128b870d4a143c80d81b8804b4b7c00d865d1bfa3d142288245096220743d38264803b007c2e28029003629e417a8019006a0b8c19d9085140a4dfc4e6401b94f2007c2ee8b8d144a)) (q (ReplayFast.packedGroup 4 0x44511800f05fa2e2c0fc801f17a21c941ba87e90fbe00341048009002e2ed4384817b09922da40038bbf29da2f0c0ce8f1f2416006a015c0111446003c17e8b8b03f2007c5e8872506ea1f943bd800d004313240aa812d177d007e570801f001a01146518b8b0022288c54581ef001e002400b8bb50a3e022c9a287830efe1e0440f88230fc60db4980866b0ca6012c26481ed177e10340588bc2803f00cc0064011801a1354007400d8062003c0048017243a007c0088bd106a6003402540118022005c5e48a23003e00845458bb50e464dec66d833702562612010c2fd001d007e01080119792005c5da803100222a2c00f8b8b1fde2b8200fcbc90062003c00480170e7e007c5e883530ca600340bc401f801e1cfc5118017176a0044545810d0a2a07ec0048371106a1e043418b69068a0dec4dc8ae1067e09d2008c00f05fa005c5da800b17a2144c007800917164c047f0833104022da2007c011179e00ac5c5872b001e2a2c0048017176a288c00f810d10a203dc6bf8bbf02562d0ca0883968023003c545802b00222e2a015d4b10056003c5458bcf002e2ed45e48035144604341708b43050e2da40b98fe306662b8201ac017176a2f3c0078a8b179200243fc8bd10c7e24dc0a48b688057005c0158bd1006a1fe427040358056) (q (ReplayFast.packedGroup 3 0xc86685af0019000678d88d1000200b2001c097000300240078023000e00140f080af257a000c02d8001001e29940098023279a25fc21a85c70e5e00945444001801e008c0028007042235d400c938d220a00041b39348801f3c6c00e8007004d003600a85d28007000c00b8bb50012003c0088a23003e2f44570801b001a2a2c17e8b8b260207e419d820116d21a9c49a851d216900360068009032200a4017401b803e2f440088a23001a003c0048017176a006c545810d03de14840148b8b1f520d145b486830f061dec0104029803e2f4400b8bb515161484570801114461c94014802301aa26e200dc02b0212) (ReplayFast.packedGroup 0 0x20064002800b00061fb2002cf1b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30549 : (runProg 6 (evenMask 217) (s30549,get4 s30549 0) p30549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h82 h84 h86 h88 h90 h100 h102 h108 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z4990,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,Z6019,Z1977,Z1977⟩,⟨(R Z2883 u24 24),(R (R Z7490 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨Z1181,(R (R Z5149 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2141,Z6411,Z2141,Z2141⟩,⟨Z3089,(R Z7648 u110 110),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4332 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5443,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2351,(R (R Z6804 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z647 79),Z4708,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,(R (R Z5709 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z5017 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2027,Z6123,Z2027,Z2027⟩,⟨(R u49 Z2920 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4012 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1317 90),Z5191,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2176 108),Z6540,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3125 63),(R Z7674 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4452,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1494,Z5493,Z1494,Z1494⟩,⟨Z2367,Z6873,Z2367,Z2367⟩,(R u63 Z3266 63)⟩,⟨⟨Z693,(R (R Z4803 u36 36) u100 100),Z693,Z693⟩,⟨(R Z1787 u36 36),Z5751,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7119,Z2700,Z2700⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5076 u86 86),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2066,Z6302,Z2066,Z2066⟩,⟨(R Z2987 u26 26),(R (R Z7528 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z366,Z4096,Z366,Z366⟩,⟨(R u90 Z1337 90),(R Z5360 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2241,Z6623,Z2241,Z2241⟩,⟨Z3177,Z7733,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4516 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1522 u26 26),(R (R Z5613 u36 36) u100 100),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2479 u44 44),(R (R Z6950 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z723 u110 110),Z4899,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u38 Z1879 38),(R (R Z5779 u36 36) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2763 38),Z7305,(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,(R (R Z5117 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2109,(R (R Z6370 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u63 Z3030 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4180,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1404,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1404,Z1404⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6737,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3214,(R Z7814 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z600 108),Z4636,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5660,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6997 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3359⟩,⟨⟨(R u79 Z749 79),(R Z4944 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),Z5849,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2826 63),(R (R Z7401 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4999,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1990,(R (R Z6046 u24 24) u88 88),Z1990,Z1990⟩,⟨Z2891,(R (R (R Z7497 u24 24) u88 88) u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u38 Z266 38),Z3880,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1259 u26 26),(R (R Z5153 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2145,Z6466,Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z7653,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨(R u84 Z1440 84),(R (R Z5454 u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2355,Z6820,Z2355,Z2355⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5713 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R (R Z7088 u24 24) u88 88),Z2645,Z2645⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨(R u84 Z951 84),Z5029,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z2032 38),(R Z6155 u110 110),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2940 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4032,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1321 90),(R Z5325 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2187 u110 110),(R Z6555 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3137 63),Z7685,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨Z1499,Z5507,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6887 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨Z697,(R (R Z4849 u36 36) u100 100),Z697,Z697⟩,⟨Z1808,(R (R Z5763 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z7127,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3531⟩⟩,⟨⟨⟨Z146,Z3774,Z146,Z146⟩,⟨Z1026,(R Z5081 u86 86),Z1026,Z1026⟩,⟨(R (R Z2079 u100 100) u102 102),Z6326,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),(R (R Z7536 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z377 u24 24),Z4116,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1364,(R Z5365 u86 86),Z1364,Z1364⟩,⟨(R u108 Z2274 108),Z6667,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3194,Z7746,Z3194,Z3194⟩⟩,⟨⟨Z568,(R (R Z4564 u36 36) u100 100),Z568,Z568⟩,⟨Z1530,Z5625,Z1530,Z1530⟩,⟨(R u49 Z2509 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u15 Z730 15),Z4909,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R (R Z5783 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u38 Z2773 38),(R (R Z7311 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨Z2115,(R (R Z6375 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u127 Z3050 127),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4264 u86 86),Z406,Z406⟩,⟨(R u90 Z1421 90),(R Z5399 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,Z6747,Z2318,Z2318⟩,⟨Z3225,(R Z7850 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u108 Z609 108),Z4656,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z7014,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩,⟨⟨(R u79 Z754 79),(R Z4951 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1934 38),Z5870,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z5008,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2006,(R Z6087 u110 110),Z2006,Z2006⟩,⟨Z2902,(R (R Z7501 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3886,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1265 90),Z5173,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2155,Z6487,Z2155,Z2155⟩,⟨Z3108,Z7660,Z3108,Z3108⟩⟩,⟨⟨(R Z482 u26 26),Z4424,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1468,(R (R Z5465 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u38 Z2359 38),Z6837,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3256 127)⟩,⟨⟨Z671,(R (R Z4741 u36 36) u100 100),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),(R (R Z7093 u24 24) u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),Z5040,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2039,(R (R Z6238 u24 24) u88 88),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4052,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5345 u86 86),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R Z2212 u44 44),Z6564,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7693 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4492,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,Z5597,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨Z708,(R (R Z4861 u36 36) u100 100),Z708,Z708⟩,⟨(R Z1812 u100 100),(R (R Z5769 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),Z7135,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3799,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R Z5087 u86 86),Z1064,Z1064⟩,⟨Z2083,(R (R Z6355 u24 24) u88 88),Z2083,Z2083⟩,⟨Z3003,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3003,Z3003⟩⟩,⟨⟨Z383,Z4140,Z383,Z383⟩,⟨Z1388,(R Z5370 u86 86),Z1388,Z1388⟩,⟨(R u108 Z2281 108),Z6706,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3198,(R Z7764 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z582,(R (R Z4577 u36 36) u100 100),Z582,Z582⟩,⟨(R u90 Z1538 90),Z5637,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),Z6972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩,⟨⟨(R u15 Z739 15),Z4917,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1920 u102 102),(R (R Z5787 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2801 u86 86) u114 114),Z7334,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z5135,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4288 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1425 84),(R Z5412 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2340,Z6791,Z2340,Z2340⟩,(R Z3229 u110 110)⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1629,Z5689,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z7058,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3413⟩,⟨⟨(R u15 Z760 15),(R (R Z4956 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1938 38),Z5970,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2849 127),Z7416,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5013 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2013,Z6111,Z2013,Z2013⟩,⟨(R Z2909 u88 88),(R (R Z7505 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z300,(R Z3988 u86 86),Z300,Z300⟩,⟨Z1280,Z5183,Z1280,Z1280⟩,⟨(R u108 Z2165 108),Z6525,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3114 108),Z7666,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4432 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1481,(R (R Z5471 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u38 Z2363 38),Z6846,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z689,(R (R (R Z4789 u36 36) u86 86) u100 100),Z689,Z689⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5747,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u84 Z2680 84),Z7108,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),Z5052,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u38 Z2046 38),Z6283,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2961,(R (R Z7523 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),Z4076,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1330 90),(R Z5352 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2219 108),Z6595,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),Z7710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4508,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,Z5605,Z1514,Z1514⟩,⟨(R Z2475 u44 44),(R (R Z6946 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z719 u110 110),(R (R Z4865 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1817,(R (R Z5773 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z7167 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3823,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5098,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2104,(R (R Z6363 u24 24) u88 88),Z2104,Z2104⟩,⟨(R Z3012 u114 114),(R (R Z7546 u24 24) u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z394,Z4164,Z394,Z394⟩,⟨Z1393,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6720,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3202,Z7768,Z3202,Z3202⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4588 u36 36) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1550 u86 86),Z5651,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),Z6980,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3341⟩,⟨⟨(R u79 Z744 79),(R Z4939 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1926 38),Z5824,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2806,Z7363,Z2806,Z2806⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5144,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,(R (R Z6394 u24 24) u88 88),Z2133,Z2133⟩,⟨Z3071,Z7636,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5417 u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R Z2345 u110 110),(R (R Z6796 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z632 15),Z4692,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1654 u88 88),Z5702,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),Z7072,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3432⟩,⟨⟨(R u15 Z764 15),Z4979,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1942 38),Z5986,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2859,Z7451,Z2859,Z2859⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z4991,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1978,Z6023,Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R (R Z7491 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),Z3875,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,(R (R Z5150 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2142,(R Z6435 u110 110),Z2142,Z2142⟩,⟨(R Z3092 u44 44),Z7650,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4340,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1436 90),Z5447,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2352,(R (R Z6805 u24 24) u88 88),Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z648 79),Z4712,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5710 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R (R Z5018 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2028,Z6125,Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4020,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1318 90),(R Z5316 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2177 108),Z6543,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3126 63),Z7677,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4456,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1495,Z5503,Z1495,Z1495⟩,⟨(R u38 Z2368 38),(R Z6879 u110 110),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3267 63)⟩,⟨⟨Z694,(R (R Z4828 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1788 u36 36),Z5752,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),Z7120,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5077 u86 86),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2076,Z6306,Z2076,Z2076⟩,⟨(R Z2989 u26 26),(R (R Z7529 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),Z4100,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5361 u86 86),Z1341,Z1341⟩,⟨(R u108 Z2269 108),Z6624,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3182,Z7739,Z3182,Z3182⟩⟩,⟨⟨Z562,Z4528,Z562,Z562⟩,⟨(R Z1525 u26 26),(R (R Z5614 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u108 Z2497 108),(R (R Z6951 u24 24) u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z726 15),Z4901,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1887,(R (R Z5780 u36 36) u100 100),Z1887,Z1887⟩,⟨(R u38 Z2767 38),(R (R Z7307 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,Z5120,Z1096,Z1096⟩,⟨Z2110,(R (R Z6371 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4184,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1413,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1413,Z1413⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,⟨Z3218,(R Z7828 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u108 Z601 108),Z4640,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5661,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z6998,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3392⟩,⟨⟨(R u79 Z750 79),(R Z4945 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),Z5853,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2829,(R (R Z7403 u24 24) u88 88),Z2829,Z2829⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z789 79),Z5000,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2001,(R (R Z6047 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2896,(R (R Z7498 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u38 Z267 38),Z3881,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1260 u26 26),(R (R Z5154 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2146,(R Z6479 u110 110),Z2146,Z2146⟩,⟨Z3099,Z7654,Z3099,Z3099⟩⟩,⟨⟨Z466,Z4356,Z466,Z466⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨(R u38 Z2356 38),Z6829,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5714 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R (R Z7089 u24 24) u88 88),Z2647,Z2647⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z952 84),Z5033,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z2033 38),Z6158,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5340 u86 86),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7686,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4476 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6891,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨Z702,Z4852,Z702,Z702⟩,⟨Z1809,(R (R Z5764 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z7129,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨Z152,Z3793,Z152,Z152⟩,⟨Z1027,(R Z5084 u86 86),Z1027,Z1027⟩,⟨(R Z2080 u102 102),Z6338,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2997,(R (R Z7537 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z378 u24 24),Z4120,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R Z5366 u86 86),Z1366,Z1366⟩,⟨(R u108 Z2275 108),(R Z6695 u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3195,Z7752,Z3195,Z3195⟩⟩,⟨⟨Z573,(R (R Z4568 u36 36) u100 100),Z573,Z573⟩,⟨(R u90 Z1532 90),Z5634,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2511 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3319⟩,⟨⟨(R u15 Z731 15),Z4910,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,(R (R Z5784 u36 36) u100 100),Z1913,Z1913⟩,⟨Z2775,(R (R Z7313 u24 24) u88 88),Z2775,Z2775⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1148,(R (R Z5128 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2116,(R (R Z6378 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3051 127),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4268 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5400 u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2319,(R (R Z6779 u24 24) u88 88),Z2319,Z2319⟩,⟨(R Z3226 u110 110),(R Z7851 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z610 108),Z4660,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1606,(R (R Z5670 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z7018 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3397⟩,⟨⟨(R u79 Z757 79),Z4953,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1935 38),Z5872,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2841 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3699,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z5009,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2007,Z6095,Z2007,Z2007⟩,⟨Z2906,(R (R Z7502 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R (R Z3934 u36 36) u100 100),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u90 Z1267 90),Z5174,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2156,Z6499,Z2156,Z2156⟩,⟨(R u108 Z3109 108),Z7661,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z483 u26 26),Z4428,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,(R (R Z5466 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2360,Z6838,Z2360,Z2360⟩,(R u127 Z3257 127)⟩,⟨⟨Z677,Z4747,Z677,Z677⟩,⟨Z1712,Z5735,Z1712,Z1712⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7094 u24 24) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5041,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2040,Z6255,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1327 90),(R Z5348 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2214 u44 44),(R Z6586 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z7695,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4496,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1508,(R (R Z5598 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6933,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z711,(R (R Z4862 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1813 u100 100),(R (R Z5770 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7148 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3800,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5091,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2084,(R (R Z6358 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u90 Z3004 90),(R (R Z7543 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z386,Z4144,Z386,Z386⟩,⟨Z1389,(R Z5371 u86 86),Z1389,Z1389⟩,⟨(R u108 Z2284 108),Z6713,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3199,(R Z7765 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4579 u36 36) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1539 90),Z5647,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2530 113),Z6974,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3325⟩,⟨⟨(R u15 Z741 15),Z4918,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1922 u102 102),(R (R Z5788 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),Z7356,(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z5137,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1428 84),(R Z5413 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2342 u110 110),(R (R Z6793 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z621 15),Z4676,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),Z5692,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z7062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3417⟩,⟨⟨(R u15 Z761 15),Z4962,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1939 38),(R (R Z5974 u24 24) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2850 127),Z7427,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3716,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5014 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,(R (R Z6114 u24 24) u88 88),Z2016,Z2016⟩,⟨(R Z2910 u88 88),(R (R Z7506 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1287 u81 81),Z5186,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2166 108),Z6527,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3117 108),Z7667,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4440,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1482,(R (R Z5472 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2364,Z6847,Z2364,Z2364⟩,(R u127 Z3263 127)⟩,⟨⟨Z690,(R Z4792 u86 86),Z690,Z690⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5748,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u84 Z2682 84),Z7112,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1006 84),Z5054,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2050,Z6287,Z2050,Z2050⟩,⟨Z2965,(R (R Z7524 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z349,Z4080,Z349,Z349⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u108 Z2223 108),Z6598,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),Z7722,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4512,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,Z5607,Z1515,Z1515⟩,⟨(R Z2476 u44 44),(R (R Z6947 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z720 u110 110),(R (R Z4866 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1871,(R (R Z5774 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z7168 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3826,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1075 u81 81),Z5101,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2105,(R (R Z6364 u24 24) u88 88),Z2105,Z2105⟩,⟨Z3018,(R (R (R Z7548 u24 24) u88 88) u110 110),Z3018,Z3018⟩⟩,⟨⟨Z397,Z4168,Z397,Z397⟩,⟨Z1394,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1394,Z1394⟩,⟨(R u108 Z2291 108),(R Z6727 u110 110),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3203,(R Z7799 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R Z591 u44 44),Z4624,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5652,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6988 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3351⟩,⟨⟨(R u79 Z745 79),(R Z4940 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1927 38),Z5828,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2814 63),Z7387,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3602⟩⟩,⟨⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R Z1177 u88 88),Z5145,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,(R (R Z6395 u24 24) u88 88),Z2134,Z2134⟩,⟨Z3080,Z7637,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1432 90),Z5432,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2347,(R (R Z6797 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z634 15),Z4696,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z5704,Z1655,Z1655⟩,⟨(R u113 Z2623 113),(R Z7078 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3434⟩,⟨⟨(R u15 Z765 15),(R (R Z4981 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1943 38),Z5991,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2860,Z7455,Z2860,Z2860⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R (R Z4992 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1983,Z6026,Z1983,Z1983⟩,⟨Z2886,(R (R Z7492 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u38 Z263 38),Z3878,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1256 u26 26),(R (R Z5151 u36 36) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2143,Z6438,Z2143,Z2143⟩,⟨Z3093,Z7651,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),Z4344,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1437 84),Z5452,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u38 Z2353 38),Z6807,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z949 84),(R (R Z5019 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,Z6131,Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4024,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u108 Z2178 108),Z6544,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3127 63),(R Z7683 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4460,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1496,Z5504,Z1496,Z1496⟩,⟨Z2371,(R Z6880 u110 110),Z2371,Z2371⟩,(R u63 Z3268 63)⟩,⟨⟨Z695,Z4831,Z695,Z695⟩,⟨(R Z1789 u36 36),(R (R Z5761 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),Z7122,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3522⟩⟩,⟨⟨⟨Z139,Z3771,Z139,Z139⟩,⟨Z1023,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1023,Z1023⟩,⟨(R (R Z2077 u100 100) u102 102),Z6318,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),(R (R Z7530 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z375,Z4104,Z375,Z375⟩,⟨Z1343,(R Z5362 u86 86),Z1343,Z1343⟩,⟨(R u108 Z2271 108),Z6643,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3188,Z7742,Z3188,Z3188⟩⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨(R u90 Z1527 90),(R (R Z5615 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u108 Z2498 108),(R (R Z6952 u24 24) u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z727 15),Z4906,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R (R Z5781 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2768,(R (R Z7309 u24 24) u88 88),Z2768,Z2768⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3832,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1100 u24 24),Z5125,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2112,(R (R Z6372 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u127 Z3045 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4188,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2300,Z6742,Z2300,Z2300⟩,⟨Z3221,(R Z7838 u110 110),Z3221,Z3221⟩⟩,⟨⟨Z602,Z4648,Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5662,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3393⟩,⟨⟨(R u79 Z751 79),(R Z4948 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),Z5859,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2834 127),(R (R Z7404 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z5001,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2002,Z6063,Z2002,Z2002⟩,⟨Z2897,(R (R Z7499 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z275,Z3882,Z275,Z275⟩,⟨(R u90 Z1262 90),(R (R Z5155 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2153,Z6482,Z2153,Z2153⟩,⟨(R u108 Z3100 108),Z7657,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z472,Z4360,Z472,Z472⟩,⟨Z1452,Z5461,Z1452,Z1452⟩,⟨(R u38 Z2357 38),Z6831,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z660 79),Z4736,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2652,Z2652⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z953 84),Z5038,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u38 Z2034 38),Z6159,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2946 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4040,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5341 u86 86),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2203,Z6559,Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z7689,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4484,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R (R Z5588 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6917,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z703,Z4855,Z703,Z703⟩,⟨Z1810,(R (R Z5765 u36 36) u100 100),Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R Z7133 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3538⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3794,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1048,(R Z5085 u86 86),Z1048,Z1048⟩,⟨(R Z2081 u100 100),(R (R Z6350 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u90 Z2998 90),(R (R Z7538 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4128 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1382,(R Z5368 u86 86),Z1382,Z1382⟩,⟨(R u108 Z2278 108),Z6702,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3196,(R Z7755 u110 110),Z3196,Z3196⟩⟩,⟨⟨Z576,(R (R Z4572 u36 36) u100 100),Z576,Z576⟩,⟨(R u90 Z1533 90),Z5635,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2513 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3320⟩,⟨⟨(R u15 Z732 15),(R (R Z4911 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R (R Z5785 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,(R (R Z7318 u24 24) u88 88),Z2781,Z2781⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),Z5131,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2119,(R (R Z6379 u24 24) u88 88),Z2119,Z2119⟩,⟨(R u127 Z3056 127),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1423 90),(R Z5402 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2338,Z6783,Z2338,Z2338⟩,⟨(R Z3227 u110 110),Z7852,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u108 Z611 108),Z4664,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1627 u24 24),(R (R Z5671 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R Z7032 u110 110),Z2594,Z2594⟩,Z3399⟩,⟨⟨Z758,Z4954,Z758,Z758⟩,⟨(R u38 Z1936 38),Z5959,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2846 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z5010,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2009,Z6096,Z2009,Z2009⟩,⟨(R Z2907 u88 88),(R (R Z7503 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z3976,(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u90 Z1268 90),Z5175,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2158 u44 44),(R Z6519 u110 110),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7663 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4429 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1471,(R (R Z5469 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2361,Z6842,Z2361,Z2361⟩,(R u127 Z3259 127)⟩,⟨⟨Z683,(R (R Z4758 u36 36) u100 100),Z683,Z683⟩,⟨(R Z1736 u36 36),Z5736,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7103 u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5050,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u38 Z2044 38),Z6267,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2956 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4064,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5350 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 Z2217 108),(R Z6587 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z7696,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4500,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1509,Z5601,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6934,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z714,(R (R Z4863 u36 36) u100 100),Z714,Z714⟩,⟨(R Z1814 u100 100),(R (R Z5771 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z7150,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3810,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5092 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2087,(R (R Z6359 u24 24) u88 88),Z2087,Z2087⟩,⟨(R u90 Z3007 90),(R (R Z7544 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z390,(R (R Z4152 u36 36) u100 100),Z390,Z390⟩,⟨Z1390,(R Z5372 u86 86),Z1390,Z1390⟩,⟨(R u108 Z2287 108),Z6716,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3200,Z7766,Z3200,Z3200⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4580 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1542,Z5648,Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6976,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3328⟩,⟨⟨(R u79 Z742 79),Z4919,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z5819,Z1923,Z1923⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z7360,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R Z5138 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2130,(R (R Z6390 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u127 Z3063 127),Z7633,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1429 84),(R Z5414 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2343 u110 110),(R (R Z6794 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z622 15),Z4680,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5694,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z7067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3418⟩,⟨⟨(R u15 Z762 15),Z4963,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1940 38),(R (R Z5975 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2852 127),Z7444,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5015 u36 36) u100 100),Z917,Z917⟩,⟨Z2024,(R (R Z6115 u24 24) u88 88),Z2024,Z2024⟩,⟨(R Z2911 u88 88),(R (R (R Z7508 u24 24) u88 88) u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),Z4000,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1315 90),Z5187,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2171,Z6535,Z2171,Z2171⟩,⟨Z3119,Z7670,Z3119,Z3119⟩⟩,⟨⟨Z492,Z4444,Z492,Z492⟩,⟨Z1492,Z5490,Z1492,Z1492⟩,⟨(R u38 Z2365 38),(R Z6859 u110 110),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3264⟩,⟨⟨Z691,(R Z4795 u86 86),Z691,Z691⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨(R u84 Z2691 84),(R Z7114 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5055,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2064,(R (R Z6294 u24 24) u88 88),Z2064,Z2064⟩,⟨Z2966,(R (R Z7525 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z353,(R (R Z4084 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5356 u86 86),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u108 Z2224 108),Z6604,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),(R Z7728 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4513 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R (R Z5609 u36 36) u100 100),Z1516,Z1516⟩,⟨(R Z2477 u44 44),(R (R Z6948 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z721 u110 110),(R (R Z4867 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1873 38),(R (R Z5775 u36 36) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2750,Z7171,Z2750,Z2750⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3827,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1084,Z5115,Z1084,Z1084⟩,⟨Z2107,(R (R Z6366 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R (R Z7549 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4172,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1400,Z1400⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6729,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3208,(R Z7804 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z593,Z4628,Z593,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5653 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6993,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3352⟩,⟨⟨(R u79 Z747 79),(R Z4941 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1928 38),Z5843,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),(R (R Z7399 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3604⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R Z1179 u88 88),Z5146,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,(R (R Z6398 u24 24) u88 88),Z2135,Z2135⟩,⟨Z3082,Z7644,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),Z4320,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1433 90),(R (R Z5433 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2349,(R (R Z6799 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z645 79),Z4700,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5706,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3437⟩,⟨⟨(R u15 Z766 15),Z4987,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1944 38),(R Z6015 u110 110),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2871,Z7460,Z2871,Z2871⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4998,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1989,(R (R Z6045 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2888,(R (R Z7494 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u38 Z265 38),Z3879,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1257 u26 26),(R (R Z5152 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2144,Z6459,Z2144,Z2144⟩,⟨(R Z3094 u44 44),Z7652,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,Z4348,Z455,Z455⟩,⟨Z1439,Z5453,Z1439,Z1439⟩,⟨Z2354,(R Z6814 u110 110),Z2354,Z2354⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z657 79),Z4720,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5712 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R (R Z5020 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,Z6135,Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1320 90),(R Z5320 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2182,Z6547,Z2182,Z2182⟩,⟨(R u63 Z3128 63),(R Z7684 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u66 66),Z4464,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1497,Z5506,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6883,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z696,(R (R Z4839 u36 36) u100 100),Z696,Z696⟩,⟨Z1791,(R (R Z5762 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R Z7124 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1025,(R Z5080 u86 86),Z1025,Z1025⟩,⟨(R (R Z2078 u100 100) u102 102),Z6322,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2992,(R (R Z7532 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z376 u24 24),Z4112,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1349,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1349,Z1349⟩,⟨(R u108 Z2272 108),(R Z6659 u110 110),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3190,(R Z7744 u110 110),Z3190,Z3190⟩⟩,⟨⟨Z567,(R (R Z4560 u36 36) u100 100),Z567,Z567⟩,⟨Z1529,(R (R Z5616 u36 36) u100 100),Z1529,Z1529⟩,⟨(R Z2504 u110 110),(R (R (R Z6955 u24 24) u88 88) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3317⟩,⟨⟨(R u15 Z728 15),Z4908,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R (R Z5782 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u38 Z2769 38),(R (R Z7310 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3842,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5126,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2113,(R (R Z6374 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u127 Z3049 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4256 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5396 u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2315,(R Z6744 u110 110),Z2315,Z2315⟩,⟨(R Z3224 u110 110),(R Z7849 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u108 Z606 108),Z4652,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5665 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z7012 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3394⟩,⟨⟨(R u79 Z752 79),(R Z4950 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),Z5869,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2837 127),(R (R Z7405 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R (R Z5002 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2004,Z6064,Z2004,Z2004⟩,⟨Z2899,(R (R Z7500 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z3885,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1264 90),(R (R Z5156 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2154,Z6483,Z2154,Z2154⟩,⟨(R u108 Z3105 108),Z7659,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z480 u26 26),Z4368,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1456,Z5462,Z1456,Z1456⟩,⟨Z2358,(R Z6835 u110 110),Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨Z669,Z4740,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R (R Z7092 u24 24) u88 88),Z2658,Z2658⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,Z5039,Z960,Z960⟩,⟨Z2038,Z6163,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2204,Z6563,Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z7691,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4488,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z5591,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6918 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨Z705,(R (R Z4860 u36 36) u100 100),Z705,Z705⟩,⟨Z1811,(R (R Z5766 u36 36) u100 100),Z1811,Z1811⟩,⟨(R u113 Z2732 113),Z7134,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3797,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,(R Z5086 u86 86),Z1063,Z1063⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6354 u24 24) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u90 Z3001 90),(R (R Z7539 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z380,Z4132,Z380,Z380⟩,⟨Z1387,(R Z5369 u86 86),Z1387,Z1387⟩,⟨(R u108 Z2280 108),Z6703,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3197,(R Z7763 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z579,(R (R Z4576 u36 36) u100 100),Z579,Z579⟩,⟨Z1536,Z5636,Z1536,Z1536⟩,⟨(R u49 Z2515 49),Z6971,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨(R u15 Z735 15),Z4914,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R (R Z5786 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z7319 u24 24) u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z5134,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),(R Z5404 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,(R Z3228 u110 110)⟩,⟨⟨Z612,Z4668,Z612,Z612⟩,⟨(R Z1628 u24 24),Z5688,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),Z7034,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3412⟩,⟨⟨(R u15 Z759 15),Z4955,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1937 38),Z5967,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2847 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5011,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨(R Z2908 u88 88),(R (R Z7504 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z3980,(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨Z1273,Z5177,Z1273,Z1273⟩,⟨(R u108 Z2164 108),Z6522,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3113 108),Z7665,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4431 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1478,(R (R Z5470 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u38 Z2362 38),(R Z6844 u110 110),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3260 127)⟩,⟨⟨Z688,Z4761,Z688,Z688⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),Z5737,(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨Z2678,Z7107,Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5051,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u38 Z2045 38),(R Z6279 u110 110),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2958 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5351 u86 86),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u108 Z2218 108),Z6590,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),(R Z7708 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4504,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,Z5604,Z1510,Z1510⟩,⟨Z2454,Z6936,Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨Z718,(R (R Z4864 u36 36) u100 100),Z718,Z718⟩,⟨(R Z1815 u100 100),(R (R Z5772 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z7159 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3820,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5095,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2095,(R (R Z6362 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u90 Z3010 90),(R (R Z7545 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z392,Z4160,Z392,Z392⟩,⟨Z1392,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1392,Z1392⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6717 u24 24) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3201,Z7767,Z3201,Z3201⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4584 u36 36) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 Z1545 90),Z5650,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),(R Z6978 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3335⟩,⟨⟨(R u79 Z743 79),Z4920,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1925 38),Z5823,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),Z7361,(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z5141,Z1168,Z1168⟩,⟨Z2131,(R (R Z6391 u24 24) u88 88),Z2131,Z2131⟩,⟨Z3068,Z7635,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),(R Z4300 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R Z5415 u86 86),Z1430,Z1430⟩,⟨(R Z2344 u110 110),(R (R Z6795 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z630 15),Z4684,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1653 u88 88),Z5701,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3420⟩,⟨⟨(R u15 Z763 15),Z4964,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1941 38),Z5978,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2855,(R Z7449 u110 110),Z2855,Z2855⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5016 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2025,Z6119,Z2025,Z2025⟩,⟨Z2912,(R (R Z7509 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4004,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5188,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2172,Z6539,Z2172,Z2172⟩,⟨Z3124,Z7672,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z495 90),Z4448,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1493,Z5491,Z1493,Z1493⟩,⟨(R u38 Z2366 38),Z6861,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3265 63)⟩,⟨⟨Z692,(R Z4796 u86 86),Z692,Z692⟩,⟨(R Z1786 u36 36),Z5750,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2694 u100 100) u114 114),Z7117,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z5075 u86 86),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2065,(R (R Z6295 u24 24) u88 88),Z2065,Z2065⟩,⟨Z2977,(R (R (R Z7527 u24 24) u88 88) u110 110),Z2977,Z2977⟩⟩,⟨⟨Z357,Z4092,Z357,Z357⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5359 u86 86),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u108 Z2225 108),(R Z6615 u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3175,Z7730,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4515 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,(R (R Z5610 u36 36) u100 100),Z1520,Z1520⟩,⟨Z2478,(R (R Z6949 u24 24) u88 88),Z2478,Z2478⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z722 u110 110),Z4887,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u38 Z1874 38),(R (R Z5776 u36 36) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2753,(R (R Z7293 u24 24) u88 88),Z2753,Z2753⟩,Z3560⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1085,Z5116,Z1085,Z1085⟩,⟨Z2108,(R (R Z6367 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z401,Z4176,Z401,Z401⟩,⟨Z1401,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1401,Z1401⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z6734 u24 24) u88 88),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3212,(R Z7813 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u108 Z595 108),Z4632,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5656,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6994,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3357⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),Z5848,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2820 63),(R (R Z7400 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3613⟩⟩,⟨⟨⟨Z250,Z3873,Z250,Z250⟩,⟨(R Z1180 u88 88),Z5147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,(R (R Z6399 u24 24) u88 88),Z2136,Z2136⟩,⟨Z3086,Z7646,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4324,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5441,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u38 Z2350 38),(R (R Z6803 u24 24) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z646 79),Z4704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),Z5707,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3451⟩,⟨⟨(R u15 Z767 15),Z4988,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1948 38),Z6018,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2881 u24 24),(R (R Z7489 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30549 ok30549)
