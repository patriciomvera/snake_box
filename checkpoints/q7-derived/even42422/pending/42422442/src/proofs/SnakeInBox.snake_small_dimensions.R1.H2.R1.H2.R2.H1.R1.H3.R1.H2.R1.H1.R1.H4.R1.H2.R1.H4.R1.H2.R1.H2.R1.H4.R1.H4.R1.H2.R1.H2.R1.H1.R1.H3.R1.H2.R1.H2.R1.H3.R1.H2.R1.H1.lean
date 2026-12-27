import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s27966 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 6715398554930970476572) (lf 2617548809) (lf 2617548809)) (node (lf 17114325151) (lf 9371900858127027437632) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 8707493781512778776584) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 783713204097630238) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455614601) (lf 1130500272620437512) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856716849) (lf 6493992581253686394892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 810742498443296812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 16845537300) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675216444) (lf 127553416003606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 711652311524687896) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 1062946279485440048) (lf 8389369885) (lf 8389369885)) (node (lf 3293509) (lf 127555160834096) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 864776894858919964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 7379562406379015110684) (lf 7046832137) (lf 7046832137)) (node (lf 1728707) (lf 9371954905720602493000) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 9297978755151535980574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 698139315498287116) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 15033172035) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 747687708499165220) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2089185) (lf 101166076067876) (lf 2089185) (lf 2089185))) (node (node (lf 999903581552459918) (lf 810731503327019032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564827) (lf 12080513076) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130537659237564472) (lf 6376054815) (lf 6376054815)) (node (lf 3490139) (lf 8781587028970692018232) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 1134992876326379548) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 123159530176596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 7231916385199915925512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 401423) (lf 12080930868) (lf 401423) (lf 401423)) (node (lf 7583703085) (lf 918821192918990878) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 1130533258238197772) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975260759) (lf 7674674275065304383502) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488007) (lf 1008923970718318659) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 792724804284579878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457297) (lf 8707655927592038826022) (lf 3457297) (lf 3457297))) (node (node (lf 532505) (lf 9371864807339775852568) (lf 532505) (lf 532505)) (node (lf 4094009373) (lf 900819988549009462) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1130537660177088582) (lf 1925349) (lf 1925349)) (node (lf 3408241) (lf 127556637229126) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598025) (lf 10940039198) (lf 598025) (lf 598025)) (node (lf 130304812884133) (lf 6715389548831227346974) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 9298167936022699835476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 114358336749576) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 107214598438966) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1008893185466564638) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 10403037198) (lf 5436448841) (lf 5436448841)) (node (lf 16577798329) (lf 8781442893991406600212) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 6641530511643681980440) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 112161863598126) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1071947981182058534) (lf 2056415) (lf 2056415)) (node (lf 3391797) (lf 127554489745446) (lf 3391797) (lf 3391797))) (node (node (lf 1026919682631049378) (lf 7084261378811794538524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523358271) (lf 112163071557696) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 16846323828) (lf 7852597349) (lf 7852597349)) (node (lf 3359103) (lf 130857722298476) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 1134996726496591896) (lf 1204357) (lf 1204357)) (node (lf 7046832167) (lf 7822203199355556839452) (lf 7046832167) (lf 7046832167)) (node (lf 12953575601) (lf 9298167925027583557696) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 78074452492296) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510351) (lf 7527082316872943042590) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 1130511267736879112) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454063665) (lf 6789149493632830849036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 954875276826345539) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 7527136367765052981292) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1130494776001740822) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9335178535360133824700) (lf 7231871364596804927524) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 846763051944411276) (lf 94568200896536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 7822284277342989189172) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 1107982275759226928) (lf 15101304989) (lf 15101304989)) (node (lf 3391821) (lf 135251742343216) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 864776897878818844) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 123158993305676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 8560027915313891016712) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 105563719991326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130494775330652172) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662549) (lf 129751768203276) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 1597552) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 954857686519414828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 828752501791981604) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072769) (lf 108862657576996) (lf 2072769) (lf 2072769))) (node (node (lf 4362330141) (lf 8264961083723387158552) (lf 4362330141) (lf 4362330141)) (node (lf 2056371) (lf 1008905280094470196) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 13154607172) (lf 15101321375) (lf 15101321375)) (node (lf 3473761) (lf 134152767569976) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 90673421184014633310388236) (lf 7896161312436369653788) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639757) (lf 8707655911099364409352) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288440841) (lf 1008905283517022260) (lf 3288440841) (lf 3288440841)) (node (lf 532529) (lf 117658348077086) (lf 532529) (lf 532529)) (node (lf 121509793800333) (lf 698139315632504846) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880247) (lf 8560226076996030562318) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 123156241973344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 9297978763947629002798) (lf 135801968418967) (lf 135801968418967)) (node (lf 761883) (lf 882796796832153638) (lf 761883) (lf 761883)) (node (lf 3408159) (lf 7305739406784581795878) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 10201464856) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 123157516910646) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 16846028880) (lf 1925351) (lf 1925351)) (node (lf 3309941) (lf 135253218738246) (lf 3309941) (lf 3309941)))) (node (node (node (lf 900803497552822404) (lf 954870333990141982) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 7895981169550786134046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 1135030259722092640) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 9002947931467330224136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 918839888039215168) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 1144001175227334686) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 1062934733740933134) (lf 6510223433) (lf 6510223433)) (node (lf 1908921) (lf 8707800032884510294036) (lf 1908921) (lf 1908921))) (node (node (lf 101715094462601) (lf 8264843990133075312664) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 117659421818926) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667)) (node (lf 3359035) (lf 7231952435987167510576) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 918839884616663104) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1204359) (lf 1204359)) (node (lf 3825606693) (lf 7084360458003596869660) (lf 3825606693) (lf 3825606693)) (node (lf 869299194305118384) (lf 9372081002112122585152) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 6124985639985762959368) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 13087637548) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015240155279) (lf 810734801861902366) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044945627757707400) (lf 16845438984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577312604388730732592) (lf 7674638245168773726220) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108525670533) (lf 112163273179212) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 864785693971841068) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 882790749182656534) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093884496544902398014) (lf 8707610890496253411364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8117414155484147122316) (lf 6641611576436974796824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 112162266251316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 1130517868027969592) (lf 16980353229) (lf 16980353229)) (node (lf 3375445) (lf 8781713125362212110384) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 954870333855924252) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 8265042150715703230492) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 8265096220299510841420) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 7231871349203642138632) (lf 16040960235) (lf 16040960235))) (node (node (lf 95668115988614) (lf 107214061568046) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695688749) (lf 9298023791147809767454) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827885064449117683724) (lf 882790748511567884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980549845) (lf 90169483231246) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421443301511) (lf 17046986878) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 1008900882047959084) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 16845668388) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075))) (node (node (lf 6509813785) (lf 7822284261949826400280) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150015983770) (lf 7379562420672666271798) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1062957274601717828) (lf 1843297) (lf 1843297)) (node (lf 3195235) (lf 9003074058645175894072) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 878297595452440606) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 963856089681149980) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 15033303136) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 101164197019656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219405) (lf 1135006073083625524) (lf 5436219405) (lf 5436219405)) (node (lf 106114751783085) (lf 139648580960286) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 1130494775464869902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781943) (lf 135249460641806) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 1144037461594194016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 7896071250339426730030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 936839992360697894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3309861) (lf 8707691956389057855526) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 954846691403137048) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 8265096208204882935862) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1098992668690514000) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 134154378182736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109961364447364) (lf 89620801781790) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488437388) (lf 9371720695450234617886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 1130480481410842632) (lf 57729796874309) (lf 57729796874309)) (node (lf 139654017663150) (lf 134149546344456) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 7895990184446622285868) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027423944) (lf 698140415546802196) (lf 14027423944) (lf 14027423944)) (node (lf 2072827) (lf 6493992586751244533782) (lf 2072827) (lf 2072827))) (node (node (lf 101165338640532) (lf 6346391613663047041048) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288719541) (lf 8265096203806836424750) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 1130511270421233712) (lf 1810525) (lf 1810525)) (node (lf 3408193) (lf 8707691961886615994416) (lf 3408193) (lf 3408193))) (node (node (lf 127005875364007) (lf 6715389547731715719196) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1130537662727225452) (lf 15638241445) (lf 15638241445)) (lf 702645109250031640)))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 1335435) (lf 1335435)) (node (lf 7046897701) (lf 7084369465202851627036) (lf 7046897701) (lf 7046897701)) (node (lf 680003) (lf 139651399532616) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 107213927350316) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 7822239229252087496734) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 16577880275) (lf 8781442889593360089100) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 1144026468625399884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 7822338316140471222316) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1044920335768289302) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718399) (lf 8707655926492527198244) (lf 17114718399) (lf 17114718399))) (node (node (lf 122606218043535) (lf 7084360455804573614104) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548443) (lf 9298077846437966217268) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1130531062167699512) (lf 6510338135) (lf 6510338135)) (node (lf 3408215) (lf 108863999754296) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 89620667564060) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 918820093407363100) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 9371909871923351961676) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 878301994975412276) (lf 3288457229) (lf 3288457229)) (node (lf 62126769446959) (lf 112160789856286) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 16845471756) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 96766553096206) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879239) (lf 1008922871206674499) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 1144008871808729132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 1130533259848810532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3449251) (lf 7231916401692590342182) (lf 3449251) (lf 3449251))) (node (node (lf 237593) (lf 109961363914776) (lf 237593) (lf 237593)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 16845946950) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244397) (lf 129755526299716) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 9298167905236374257692) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 17046683760) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1067481769849749676) (lf 9076626821371245559816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 663601) (lf 12214362166) (lf 663601) (lf 663601)) (node (lf 12886352046) (lf 9298113863140357341214) (lf 12886352046) (lf 12886352046)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896681) (lf 6494001592850987663380) (lf 16577896681) (lf 16577896681))) (node (node (lf 13745439023113) (lf 1144052854756982908) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1044926383417786406) (lf 2056413) (lf 2056413)) (node (lf 3440941) (lf 114360350015526) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044026257412) (lf 9371954879332323426328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 9371954895824997842998) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990819) (lf 15838961772) (lf 1990819) (lf 1990819)) (node (lf 3441021) (lf 8781713142954398154832) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13624254603) (lf 1134993975838007326) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 1130493675550572552) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856946257) (lf 8707502790911056789516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321931657363) (lf 105564055928896) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 101165136543766) (lf 2072701) (lf 2072701))) (node (node (lf 237595) (lf 7526983234382605828120) (lf 237595) (lf 237595)) (node (lf 12953526455) (lf 1008901981559586862) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 11812429872) (lf 6510321693) (lf 6510321693)) (node (lf 3178821) (lf 114361021104176) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981061849222) (lf 8264916049926136627228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292319) (lf 139650862661696) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 6493884492663606050824) (lf 16443547845) (lf 16443547845)) (lf 864780748853870616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936929988632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 7084333436405832597532) (lf 7046750245) (lf 7046750245)) (node (lf 1581121) (lf 963875880890449984) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 8781280757807751200776) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020136461) (lf 878297596391964716) (lf 3020136461) (lf 3020136461)) (node (lf 91277957943850287122169870) (lf 9297942726354516951070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 828747552714588168) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722695761) (lf 6789140486433576091660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657349) (lf 13691543628) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 1130537656821645332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088513050138345532) (lf 130851950936086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 9297870665461944008728) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 8264961099116549947444) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 1130533260654116912) (lf 15101305045) (lf 15101305045)) (node (lf 3162439) (lf 129754184122416) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 7046897673) (lf 105563585773596) (lf 7046897673) (lf 7046897673)) (node (lf 1613893) (lf 1144024264971518024) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841))) (node (node (lf 3154370575) (lf 1144021519279570988) (lf 3154370575) (lf 3154370575)) (node (lf 8781442908838841073806) (lf 9371765731446508404766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 698140415009931276) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 114358605185036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 123156845821996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1130494776941264932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089153) (lf 8560118002699601379364) (lf 2089153) (lf 2089153))) (node (node (lf 8191210140077751713934) (lf 9297969744653746339864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056383) (lf 138550545711156) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 1130538758749208632) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 127555697705016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 1135014318951071772) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 10469900316) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 14227996756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722466349) (lf 7674638242969750470664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 663567) (lf 12080144436) (lf 663567) (lf 663567)) (node (lf 4362477613) (lf 9298077834343338311710) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 1071941932861472780) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 107761669537806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532423) (lf 117660831318102) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 7822239238048180518958) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1130500274633703462) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 8781442903887011250214) (lf 3277077) (lf 3277077))) (node (node (lf 794649) (lf 116558433779736) (lf 794649) (lf 794649)) (node (lf 8389107757) (lf 8265060179407863906358) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130538759688732742) (lf 1990885) (lf 1990885)) (node (lf 3457393) (lf 129755660517446) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110511187370119) (lf 10603749406) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 9371954912317672259668) (lf 1646665) (lf 1646665)) (node (lf 69826572574823) (lf 8560226073697495678984) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 9298167906335885885470) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 16845488142) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007273) (lf 101165002326036) (lf 2007273) (lf 2007273))) (node (node (lf 3825410057) (lf 6715317487938654404632) (lf 3825410057) (lf 3825410057)) (node (lf 4362543159) (lf 7896125293534955274286) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1130534359494672422) (lf 1826971) (lf 1826971)) (node (lf 3424565) (lf 135251071254566) (lf 3424565) (lf 3424565))) (node (node (lf 1026915284114751620) (lf 7526983236581629083676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309039) (lf 7822338327135587500096) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 135255768875116) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 734173611149213724) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 8264925057125391384604) (lf 3825524745) (lf 3825524745)) (node (lf 12953559225) (lf 9371954901322555981888) (lf 12953559225) (lf 12953559225)) (node (lf 7986798663) (lf 8559928836122088685576) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 918828892922937388) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015240155303) (lf 98966650126366) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 1130512367248523272) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577312605488510992432) (lf 8560036924712169029644) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117108257235077) (lf 963882483530252364) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 792718756635082774) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089087) (lf 7305658340891777351716) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 7822194189957278826520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 7896071253637961613364) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 1130538758212337712) (lf 14832804045) (lf 14832804045)) (node (lf 3440973) (lf 8707908134668730171440) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 9298023790048298139676) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 13691125836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 8707601867903835865096) (lf 15638241481) (lf 15638241481))) (node (node (lf 86871016292486) (lf 13087653934) (lf 86871016292486) (lf 86871016292486)) (node (lf 1450033) (lf 7822284265248361283614) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 792718755963994124) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 135249326424076) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301523) (lf 16912769148) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 8265105209906579554348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130504672546062372) (lf 1761367) (lf 1761367)) (node (lf 16980385985) (lf 114360215797796) (lf 16980385985) (lf 16980385985))) (node (node (lf 6509813789) (lf 819738702581776408) (lf 6509813789) (lf 6509813789)) (node (lf 1400987) (lf 9298167918430513791028) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 16845930564) (lf 17114587351) (lf 17114587351)) (node (lf 3490145) (lf 135252279214136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 774708756708950046) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 8265096193911231774748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47833655336967) (lf 14362214486) (lf 47833655336967) (lf 47833655336967)) (node (lf 139104127639725) (lf 8781442887394336833544) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435924489) (lf 1008905279020490804) (lf 5435924489) (lf 5435924489)) (node (lf 7583834161) (lf 123155906297886) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 698140415144149006) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783975) (lf 8707800029585975410702) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 123158389456992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 9371765740242601426990) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 1130511269750145062) (lf 778323) (lf 778323)) (node (lf 3473695) (lf 7674674288259443916838) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 12214730806) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1044949473161969744) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 127557308317776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960357789828) (lf 1008895937332641822) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 8264916051025648255006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 1144037459111051360) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017663206) (lf 127552476479496) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 918839882200670272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 9372080983420424912926) (lf 16308920467) (lf 16308920467)) (node (lf 7583965257) (lf 1130533258372415502) (lf 7583965257) (lf 7583965257)) (node (lf 135256306679992) (lf 127553281785876) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101715094446217) (lf 702645112269930520) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 123156980039726) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 828759098861748272) (lf 2056395) (lf 2056395)) (node (lf 3391803) (lf 7674674293757002055728) (lf 3391803) (lf 3391803))) (node (node (lf 3691372583) (lf 711654510547943452) (lf 3691372583) (lf 3691372583)) (node (lf 8523341871) (lf 9298077853035035983936) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1130537662458789992) (lf 15906709733) (lf 15906709733)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 878296495806578716) (lf 1335431) (lf 1335431)) (node (lf 3288637449) (lf 7527082315773431414812) (lf 3288637449) (lf 3288637449)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 963864889196724268) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458762415) (lf 9371756724247253647390) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044949476249747592) (lf 1044920334828765192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986913395) (lf 96766418878476) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 1135019264605519939) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 9298023798844391161900) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544365527102) (lf 6789194542823244169252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302559) (lf 95667712540696) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7896125296833490157620) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 12349300792) (lf 14832738461) (lf 14832738461)) (node (lf 3391829) (lf 9003074054247129382960) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 963856087936163868) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 112160655638556) (lf 15771984011) (lf 15771984011)) (node (lf 112713432342661) (lf 954875278705459276) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 7674593206973476683784) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 1135002774548742190) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477615) (lf 9371810767442782191646) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 1130512367516958732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980549813) (lf 8707601871202370748430) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985504407) (lf 17046683715) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 9298167914032467279916) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 8707908128071660404772) (lf 3195139) (lf 3195139))) (node (node (lf 532511) (lf 8265006119719660945432) (lf 532511) (lf 532511)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1130533261996294212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260771) (lf 108864805060676) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355835527) (lf 810734798842003486) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 9298122869240100470812) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307497500845) (lf 8560117987306438590472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 401417) (lf 1144013272338382900) (lf 401417) (lf 401417)) (node (lf 105564995961004) (lf 7896161313535881281566) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707800064226900869260) (lf 792718756098211854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577650871) (lf 82473304375316) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 138549404860528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1130517866820010022) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 8781478932684030279718) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 9298113859841822457880) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 1130537660848177232) (lf 1925315) (lf 1925315)) (node (lf 3375485) (lf 135253889826896) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1006739467) (lf 86868935335966) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 698136016694919176) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017630382) (lf 135249057988616) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 8264925065921484406828) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034097868) (lf 1130493676355878932) (lf 15034097868) (lf 15034097868)) (node (lf 2089211) (lf 6789140491931134230550) (lf 2089211) (lf 2089211))) (node (node (lf 828746454143238280) (lf 6420178589958019465240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 9371900848231422787630) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 891809493645049904) (lf 6510321749) (lf 6510321749)) (node (lf 3473729) (lf 8781478938181588418608) (lf 3473729) (lf 3473729))) (node (node (lf 819750800901554310) (lf 7084324429206577840156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 1108016360619688046) (lf 16443613413) (lf 16443613413)) (lf 734173610880778264)))) (node (node (node (node (lf 1597579) (lf 819740898585133084) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 100066027552796) (lf 7046733833) (lf 7046733833)) (node (lf 1614019) (lf 8265105225299742343240) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 1135001675037114412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 7896026205547059920926) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 1130534357481406472) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 7674674273965792755724) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957885309074) (lf 14227767363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 7896125292435443646508) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206549) (lf 1130531059885998102) (lf 134705007206549) (lf 134705007206549)) (node (lf 9408965512754617893054) (lf 8781442902787499622436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771350710796430) (lf 7527082313574408159256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056381) (lf 116560312827956) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1130533261190987832) (lf 8523620447) (lf 8523620447)) (node (lf 3424599) (lf 114361557975096) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 85769423708188) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 9298077833243826683932) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 1008918474234003532) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 8781397851398063046664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 122889) (lf 864790095440904244) (lf 122889) (lf 122889)) (node (lf 7583703087) (lf 7822338308443889827870) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 1044920335097200652) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664461493) (lf 8560081961807954444302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782161559) (lf 1135023662652096579) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 98967723868206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951382) (lf 1071946881670430756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))) (node (node (lf 6509797401) (lf 7822320290746845429784) (lf 6509797401) (lf 6509797401)) (node (lf 4094074925) (lf 9298023804341949300790) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183)) (node (lf 3260781) (lf 130855037943876) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 9371954881531346681884) (lf 130304007577765) (lf 130304007577765)) (node (lf 963880284776317062) (lf 139654889193596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135037413930401964) (lf 107761266884616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389090457404407816) (lf 954870335600754742) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 12886352044) (lf 9371900839435329765406) (lf 12886352044) (lf 12886352044)) (node (lf 1712209) (lf 1130512367651176462) (lf 1712209) (lf 1712209)) (node (lf 16577896633) (lf 96766955749396) (lf 16577896633) (lf 16577896633))) (node (node (lf 1677910025) (lf 1144052856904466556) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 109962840309806) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1130531060959739942) (lf 1810587) (lf 1810587)) (node (lf 3457325) (lf 8560226090190170095654) (lf 3457325) (lf 3457325))) (node (node (lf 99517413499013) (lf 1143997876692451352) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 109964048269376) (lf 4362592311) (lf 4362592311)) (node (lf 1597603) (lf 16846258284) (lf 1597603) (lf 1597603)) (node (lf 3473789) (lf 129757942218856) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11476787339) (lf 1135014319085289502) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 7822203200455068467230) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 747682759421771784) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856946225) (lf 8781289767206029213708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190675) (lf 1135012670153392192) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 1130512368053829652) (lf 14430150867) (lf 14430150867)) (node (lf 68727329366109) (lf 8781478923887937257494) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 253979) (lf 86871619387416) (lf 253979) (lf 253979)) (node (lf 12416639129) (lf 9298167915131978907694) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 16845766704) (lf 6241820749) (lf 6241820749)) (node (lf 3195205) (lf 8560226095687728234544) (lf 3195205) (lf 3195205))) (node (node (lf 8486322024707295297670) (lf 774704905331245084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 8265096213702441074752) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 6789032397843495747592) (lf 16443547813) (lf 16443547813)) (lf 864774695835664408))))) (node (node (node (node (node (lf 1106053) (lf 1008889885857701912) (lf 1106053) (lf 1106053)) (node (lf 3825606695) (lf 7527055294175667142684) (lf 3825606695) (lf 3825606695)) (node (lf 11806208975238779568176) (lf 9371909865326282195008) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 6124958618387998687240) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167620109) (lf 810742501865848876) (lf 5167620109) (lf 5167620109)) (node (lf 91277957943850287122137102) (lf 9371729702649489375262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 1130504670667014152) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722695729) (lf 8707601870102859120652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339658901) (lf 13690830915) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 8264961094718503436332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 738675561106538518) (lf 1744981) (lf 1744981)) (node (lf 114852565098911132447113276) (lf 6494001601647080685604) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946329101) (lf 9371657641756916432920) (lf 1946329101) (lf 1946329101)) (node (lf 864792845495992472) (lf 7527136372163099492404) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 1071953478740197424) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 130853695766576) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 918823944650850332) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161865) (lf 6789140484234552836104) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911371) (lf 864786796906020910) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 7379562407478526738462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 738675560435449868) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724904574675183108148) (lf 8707800028486463782924) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836387863) (lf 1335408) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 11543642156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 792723704772952100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114603713) (lf 8707691955289546227748) (lf 17114603713) (lf 17114603713))) (node (node (lf 2080612377) (lf 9371756720948718764056) (lf 2080612377) (lf 2080612377)) (node (lf 1466539) (lf 139650057355316) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (node (lf 3375457) (lf 129754720993336) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 1144003926019784732) (lf 4764917767) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 138548935098396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172895966150788) (lf 138552693194836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792233005) (lf 96766150443016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219407) (lf 13087703092) (lf 5436219407) (lf 5436219407)) (node (lf 62126769446957) (lf 9371864810638310735902) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 1098963530625744908) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783987) (lf 108861181181966) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782210711) (lf 1135024766928781398) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 828753601303609382) (lf 761939) (lf 761939)) (node (lf 3391773) (lf 9002803832771928522790) (lf 3391773) (lf 3391773))) (node (node (lf 6510092313) (lf 117657945423896) (lf 6510092313) (lf 6510092313)) (node (lf 8389107741) (lf 116560447045686) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 13959299099) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370117) (lf 13087522846) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884109) (lf 7527046288075924013086) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453701) (lf 1144030862041284692) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574767) (lf 8707800026287440527368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 9371954882630858309662) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1044920335231418382) (lf 6510223437) (lf 6510223437)) (node (lf 2007225) (lf 8707691946493453205524) (lf 2007225) (lf 2007225))) (node (node (lf 84122774184073) (lf 7084252369413516525592) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 8265060175009817395246) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1130537658029604902) (lf 1728715) (lf 1728715)) (node (lf 3359031) (lf 8707908129171172032550) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682161262724) (lf 86871887822876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309023) (lf 7896125303430559924288) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1062977065811017832) (lf 7315693637) (lf 7315693637)) (node (lf 3408255) (lf 8781713156148537688168) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 711654507528044572) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 783712104586002460) (lf 7046897703) (lf 7046897703)) (node (lf 12953559217) (lf 1135012667536048192) (lf 12953559217) (lf 12953559217)) (node (lf 16040927463) (lf 8707502788712033533960) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 7896017198347805163550) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747652) (lf 1130517864806744072) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13577312605488510795824) (lf 8707610877302113878028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 1008918473160097859) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 7822284272944942678060) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 1130500273559961622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529118) (lf 91270471270436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990895282651873428) (lf 8264916047727113371672) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516139) (lf 864790092018352180) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 1130512370469748792) (lf 16980353237) (lf 16980353237)) (node (lf 3457357) (lf 8781695110963702595632) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 9371810766343270563868) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 139651667968076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 6494001586253917896712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95667109314694) (lf 1008901984982138926) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416622125) (lf 8265006123018195828766) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1130500272888872972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664576181) (lf 82472901722126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 963864885774172204) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 1843393) (lf 127554355527716) (lf 1843393) (lf 1843393))) (node (node (lf 253977) (lf 9297978751853001097240) (lf 253977) (lf 253977)) (node (lf 2056363) (lf 9371954894725486215220) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1044942876092203076) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 8707908139066776682552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 878296495940796446) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 9298113862040845713436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736542807803314182) (lf 138552827412566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307900154029) (lf 7231952413996934955016) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 401421) (lf 98966986162228) (lf 401421) (lf 401421)) (node (lf 925745) (lf 10604118046) (lf 925745) (lf 925745)) (node (lf 130306960629901) (lf 738675560569667598) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783959) (lf 9002947934765865107470) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900690) (lf 1135030262339436640) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 105564793733166) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 891803996086911014) (lf 778315) (lf 778315)) (node (lf 3490079) (lf 101166210285606) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 138550679928886) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1130531063778312272) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 129756331606096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803497552822404) (lf 1008893184392585246) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 774706004842872862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 9372081019704308629600) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983726) (lf 129751499767816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 7084333445201925619756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096337) (lf 1071941932995690510) (lf 7584096337) (lf 7584096337)) (node (lf 1024123) (lf 9003056024455457079316) (lf 1024123) (lf 1024123))) (node (node (lf 828746454143238280) (lf 9297861658262689251352) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 11677859886) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1130504673351368752) (lf 1663131) (lf 1663131)) (node (lf 3522875) (lf 101166881374256) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 9371657643955939688476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 9371864829330008408128) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 1130538761970434152) (lf 16443580645) (lf 16443580645)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 783715955829489692) (lf 1597575) (lf 1597575)) (node (lf 7046832165) (lf 98966515908636) (lf 7046832165) (lf 7046832165)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 81372987424776) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 1008900885470511148) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 7084369466302363254814) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249731208) (lf 1130531058946473992) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443662547) (lf 8560081960708442816524) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 1135019269370642508) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 9371810775139363586092) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 10403102742) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457101795695841518534718) (lf 96768029491236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080563215) (lf 8264925054926368129048) (lf 2080563215) (lf 2080563215)) (node (lf 1548467) (lf 8265060178308352278580) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 16845832248) (lf 16980353181) (lf 16980353181)) (node (lf 3424597) (lf 9076870037741356564528) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 7896125283639350624284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 9298113888429124780108) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 1135014320159031342) (lf 1006739465) (lf 1006739465)) (node (lf 401455) (lf 109961766567966) (lf 401455) (lf 401455)) (node (lf 100344827939109294114897932) (lf 936833944040112140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547861) (lf 6494001589552452780046) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171548823) (lf 17047249022) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 9371954890327439704108) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130531060825522212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 9003074047650059616292) (lf 3219847) (lf 3219847))) (node (node (lf 794655) (lf 864774698855563288) (lf 794655) (lf 794655)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 1071964473856475204) (lf 15101321425) (lf 15101321425)) (node (lf 3178857) (lf 114362363281476) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 878300893987373086) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 9371909845535072895004) (lf 130303739125925) (lf 130303739125925)) (node (lf 127007083520135) (lf 139653010145376) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135037413930598604) (lf 8707691939896383438856) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 663561) (lf 1144021519816441908) (lf 663561) (lf 663561)) (node (lf 11879694508) (lf 8265096195010743402526) (lf 11879694508) (lf 11879694508)) (node (lf 8707854109071898132620) (lf 1130500273023090702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372058511608756486326) (lf 6493992585651732906004) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1253401) (lf 138551552344176) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 864786793483468846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643)) (node (lf 3375405) (lf 108862791794726) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 1008889886931681304) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1008906379606097974) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 15570526312) (lf 1925283) (lf 1925283)) (node (lf 3391869) (lf 8707908152260916215888) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597722763) (lf 107212987826206) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 7084333437505344225310) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983726) (lf 8707908112678497615880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 954868679756505152) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 783720900679024684) (lf 64324987412517) (lf 64324987412517)) (node (lf 15034097864) (lf 1130494775867523092) (lf 15034097864) (lf 15034097864)) (node (lf 2056435) (lf 90170020102166) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640520) (lf 6641539518842936737816) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639157) (lf 963865985285799982) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1130512369932877872) (lf 6510321741) (lf 6510321741)) (node (lf 3522881) (lf 107763951239216) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981531652258) (lf 7527046286976412385308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114341567) (lf 12885819456) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 5460866824533992112136) (lf 15906676933) (lf 15906676933)) (lf 774708756306296856)))) (node (node (node (node (lf 1335443) (lf 878301993364799516) (lf 1335443) (lf 1335443)) (node (lf 3825606665) (lf 7822239228152575868956) (lf 3825606665) (lf 3825606665)) (node (lf 1630403) (lf 963880278936961096) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 6124994647185017716744) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 1135001672419401772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131404458745999) (lf 8264961087021922041886) (lf 131404458745999) (lf 131404458745999)) (node (lf 1053954476615417994) (lf 1130537656016338952) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16309182643) (lf 8560117989505461846028) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 8265060173910305767468) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1071941933532561430) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089213) (lf 9002803831672416895012) (lf 2089213) (lf 2089213))) (node (node (lf 999886538786652302) (lf 98966247473176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564851) (lf 117659824472116) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1071957876786708536) (lf 6510338079) (lf 6510338079)) (node (lf 3391835) (lf 8560226100085774745656) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 107212853608476) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 9298167931624653324364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 9002758780282980319240) (lf 1941613) (lf 1941613))) (node (node (lf 3288457225) (lf 864790088998453300) (lf 3288457225) (lf 3288457225)) (node (lf 4362477613) (lf 7896125284738862252062) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 1130531059214909452) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298262528114529304756) (lf 8707655914397899292686) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615985488019) (lf 1135023667417153620) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 8264952088618760306734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108003719927611542) (lf 1130534359360454692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 96768163708966) (lf 3547567) (lf 3547567))) (node (node (lf 532509) (lf 112160387203096) (lf 532509) (lf 532509)) (node (lf 4094074909) (lf 9371810780636921724982) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130533262130511942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 134153572876356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204809) (lf 918821190502998046) (lf 204809) (lf 204809)) (node (lf 103915728511117) (lf 1134992876326748188) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035937878814244998) (lf 9371909876321398472788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298226494919463764140) (lf 8560172030501967134728) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 963857189192777758) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 936833944174329870) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023657) (lf 8560081965106489327636) (lf 2023657) (lf 2023657))) (node (node (lf 3825410071) (lf 5829873772398985314328) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558581) (lf 8265042160611307880494) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1062940781927301158) (lf 1827027) (lf 1827027)) (node (lf 3359023) (lf 8707800042780114944038) (lf 3359023) (lf 3359023))) (node (node (lf 125906229502117) (lf 9372080980121890029592) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 9298059838636526469184) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 15973179502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506557) (lf 130857453863016) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13624270987) (lf 1144003926154002462) (lf 13624270987) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 7895990176750040891422) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 110514274869385) (lf 1130494775062216712) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913489) (lf 6789068428839538032652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 1135012667535679552) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 7822230229749414133804) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 936833944576983060) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675347548) (lf 108861718052886) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286299) (lf 7822131139562495524888) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 9371954891426951331886) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 1044931880975925296) (lf 8389369941) (lf 8389369941)) (node (lf 3227973) (lf 8707800048277673082928) (lf 3227973) (lf 3227973))) (node (node (lf 3288653861) (lf 9297933718055750565916) (lf 3288653861) (lf 3288653861)) (node (lf 12819226783) (lf 954868681635692608) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 7674476113383164837896) (lf 15369543845) (lf 15369543845)) (lf 10939990040))))) (node (node (node (node (node (lf 1138821) (lf 89620399128600) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 95667980976156) (lf 3288653833) (lf 3288653833)) (node (lf 12953575609) (lf 1008911877164236864) (lf 12953575609) (lf 12953575609)) (node (lf 7449927751) (lf 6493893499862860808200) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167751181) (lf 819749701120606252) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510375) (lf 7084360459103108497438) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 882790748243132424) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722499121) (lf 6494001588452941152268) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525703317) (lf 13691805772) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 9297978762848117375020) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 747682760361295894) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549869) (lf 6789149506826970382372) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127663780156267462668) (lf 6715389545532692463640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516157) (lf 105565196386356) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 1130534360165761072) (lf 16980386013) (lf 16980386013)) (node (lf 3375437) (lf 134152230699056) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 918820090991370268) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 8265006121918684200988) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 117661435084876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282160193960349040712) (lf 90169080578056) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 918841538044854318) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 7527136360068471586846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 747682759690207244) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549875) (lf 127552744914956) (lf 16980549875) (lf 16980549875))) (node (node (lf 47832447000599) (lf 917571) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 8265096202707324796972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130500274499485732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072801) (lf 107763145932836) (lf 2072801) (lf 2072801))) (node (node (lf 253981) (lf 100065759117336) (lf 253981) (lf 253981)) (node (lf 1466523) (lf 8265096207105371308084) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 936856485035114564) (lf 17114603743) (lf 17114603743)) (node (lf 3408225) (lf 130854232637496) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 1144000075715338268) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 139648446742556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 8560081958509419560968) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 106505) (lf 963877534721294388) (lf 106505) (lf 106505)) (node (lf 7583703085) (lf 116558836432926) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 1130538755796418572) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880279) (lf 114358739402766) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782145159) (lf 1144031966183538774) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 8264961095818015064110) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1130504672680280102) (lf 761931) (lf 761931)) (node (lf 3359007) (lf 7231952430489609371686) (lf 3359007) (lf 3359007))) (node (node (lf 794689) (lf 123155503644696) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 117659958689846) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 13959913552) (lf 1876131) (lf 1876131)) (node (lf 3277173) (lf 134153707094086) (lf 3277173) (lf 3277173)))) (node (node (node (lf 83572078723204) (lf 954849988058832926) (lf 83572078723204) (lf 83572078723204)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 1008923971792142422) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485231) (lf 8781587002582412951560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 1144014371850010678) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1134993975838375966) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 1130531059349127182) (lf 7583965261) (lf 7583965261)) (node (lf 16443580601) (lf 114359142055956) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 116559910174766) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1107976778201088038) (lf 2056403) (lf 2056403)) (node (lf 3424567) (lf 9076870032243798425638) (lf 3424567) (lf 3424567))) (node (node (lf 8412526040113556504708) (lf 7895918118056491204636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 8265060184905422045248) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 6715425576528734748700) (lf 7046750217) (lf 7046750217)) (node (lf 12953526449) (lf 1144019866925006912) (lf 12953526449) (lf 12953526449)) (node (lf 16577798375) (lf 8781289765007005958152) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 11544059948) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 8264952079822667284510) (lf 131403519221927) (lf 131403519221927)) (node (lf 936859236700815496) (lf 10402988040) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13577312605488242360368) (lf 6789194529629104635916) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516339626117) (lf 112161125695564) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 8265006130714777223212) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 1130504671606538262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 8560036937906308562980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873420) (lf 9371720692151699734552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 9298023803242437673012) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 936849887965347896) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 9003056039848619868208) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 954848888547205148) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 109961632350236) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 7896161338824648720460) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 6789149491433807593480) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988618) (lf 95668451278894) (lf 95668115988618) (lf 95668115988618)) (node (lf 3288719405) (lf 864777997390446622) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 828747552983023628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980549861) (lf 6789140487533087719438) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 9371909854331165917228) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 11007123492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139654889996480) (lf 129753378816036) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 4362330137) (lf 105563317338136) (lf 4362330137) (lf 4362330137)) (node (lf 2056347) (lf 1135006070466281524) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 1130531062973005892) (lf 17114587295) (lf 17114587295)) (node (lf 3162467) (lf 8781695115361749106744) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134610055) (lf 783715955963707422) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 9371900838335818137628) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 139652339056726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590605) (lf 7674674271766769500168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 663565) (lf 107214464221236) (lf 663565) (lf 663565)) (node (lf 7583834161) (lf 138549069316126) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132676) (lf 747682759824424974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781975) (lf 127552879132686) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 1135030259721961539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 7822284274044454305838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130512369261789222) (lf 680011) (lf 680011)) (node (lf 3195173) (lf 8560118003799113007142) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 139650191573046) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 1062963871671484496) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109961364447366) (lf 1008913529518686238) (lf 109961364447366) (lf 109961364447366)) (node (lf 8707709974640019669132) (lf 9297933719155262193694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407344877742) (lf 130851011411976) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1130534357884059662) (lf 123709085556937) (lf 123709085556937)) (node (lf 1040507) (lf 9003074038853966594068) (lf 1040507) (lf 1040507))) (node (node (lf 84122707067016) (lf 9371648634557661675544) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362543129) (lf 138550143057966) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 882802294390292528) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375425) (lf 8560118009296671146032) (lf 3375425) (lf 3375425))) (node (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 1130534364192292972) (lf 15638241477) (lf 15638241477)) (lf 13087146019)))) (node (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 9297969746852769595420) (lf 3825508361) (lf 3825508361)) (node (lf 614467) (lf 13422690376) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 94568939651116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 100066161770526) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 16443662515) (lf 8707655913298387664908) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641530511650192507012) (lf 1144026466477916236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 16845553686) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783983) (lf 8560081973902582349860) (lf 17114783983) (lf 17114783983))) (node (node (lf 86441664369572064459407374) (lf 9371729699350954491928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 918833287546896436) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1044936279022436408) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 107764488110136) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 1008895937198424092) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 963882477960216652) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 122893) (lf 819754099167117364) (lf 122893) (lf 122893)) (node (lf 4362477615) (lf 8265042151815214858270) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 10403020812) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547829) (lf 8560036925811680657422) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 963886881576763476) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 1135001672419770412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 1062939682415673380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 6789194543922755797030) (lf 3318163) (lf 3318163))) (node (node (lf 6510092319) (lf 9371810764144247308312) (lf 6510092319) (lf 6510092319)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 13288824902) (lf 15101305041) (lf 15101305041)) (node (lf 3211625) (lf 127556503011396) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 864780749256523806) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511141) (lf 1008892085954936860) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023044231) (lf 16912449648) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413930598572) (lf 8781478916191355863048) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5436219401) (lf 864791194952532022) (lf 5436219401) (lf 5436219401)) (node (lf 105564995961004) (lf 954849989938020382) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 828747553117241358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 8707601874500905631764) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 139651063988336) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 16845684774) (lf 1810635) (lf 1810635)) (node (lf 3391789) (lf 8560181054193896308774) (lf 3391789) (lf 3391789))) (node (node (lf 3557138469) (lf 9298167903037351002136) (lf 3557138469) (lf 3557138469)) (node (lf 16980091037) (lf 9298167919530025418806) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 16846225512) (lf 1990851) (lf 1990851)) (node (lf 3416479) (lf 8781695128555888640080) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476770955) (lf 1134996726899245086) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 7527055295275178770462) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 738675560167014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946281) (lf 9003056017858387312648) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840614172431630340) (lf 1008911880586788928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 792714901499109396) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056427) (lf 96767089967126) (lf 2056427) (lf 2056427))) (node (node (lf 101165338624136) (lf 7084261376612771282968) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288719513) (lf 9371909855430677545006) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 936845489918836784) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 108863462883376) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 6124949611188743929864) (lf 15906676901) (lf 15906676901)) (lf 819744752580083736)))) (node (node (node (node (lf 1597587) (lf 864780749122306076) (lf 1597587) (lf 1597587)) (node (lf 7046897713) (lf 8264961085922410414108) (lf 7046897713) (lf 7046897713)) (node (lf 1663171) (lf 9298167929425630068808) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 82472499068936) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707908) (lf 1135014320024813612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010555477762724118670) (lf 819742001116659742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 698136016963354636) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 116559775957036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 1098963531296833558) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114833121) (lf 9076590807967389319204) (lf 17114833121) (lf 17114833121))) (node (node (lf 999903581552459926) (lf 8264952076524132401176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564843) (lf 123157382692916) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1130534360702631992) (lf 8523604055) (lf 8523604055)) (node (lf 3440987) (lf 8707800052675719594040) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 1134996726765027356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 7822338331541218279556) (lf 9371954907919625748556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930637) (lf 6789194527430081380360) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435940873) (lf 918833285130903604) (lf 5435940873) (lf 5435940873)) (node (lf 401453) (lf 8265060166213724373022) (lf 401453) (lf 401453)) (node (lf 121510062301381) (lf 1062934733606715404) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023543) (lf 8781442890692871716878) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 1144030866671910996) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 7084369475098456277038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 1130537657895387172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408145) (lf 8560081975002093977638) (lf 3408145) (lf 3408145))) (node (node (lf 794653) (lf 7822338305145354944536) (lf 794653) (lf 794653)) (node (lf 8389107765) (lf 8265042165009354391606) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581)) (node (lf 3375473) (lf 114362497499206) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899151881) (lf 918841536971112478) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 6420241643651337650206) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 1008922872280514644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413527748780) (lf 108860778528776) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 100066497790006) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 9371909846634584522782) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1130517865209397262) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023609) (lf 8707655917696434176020) (lf 2023609) (lf 2023609))) (node (node (lf 1677893641) (lf 6420169582758764707864) (lf 1677893641) (lf 1677893641)) (node (lf 3825655861) (lf 900815590502498350) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 1130533259983028262) (lf 1827019) (lf 1827019)) (node (lf 3457327) (lf 8781587019075087368230) (lf 3457327) (lf 3457327))) (node (node (lf 810742502000967812) (lf 6346391615862070296604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 16846274670) (lf 7315726437) (lf 7315726437)) (node (lf 3539325) (lf 135255500439656) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7453250302387237781643) (lf 1144021518340046878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 8264925058224903012382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 792718755695558664) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856913457) (lf 8559955859918876213260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 1144019869408149568) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 8264952087519248678956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 10403086356) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050675347516) (lf 114359276273686) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302683) (lf 8264852997332330070040) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 1135002771931398190) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 1130531061630828592) (lf 8389369933) (lf 8389369933)) (node (lf 3260741) (lf 8781587024572645507120) (lf 3260741) (lf 3260741))) (node (node (lf 3825524773) (lf 9371720694350722990108) (lf 3825524773) (lf 3825524773)) (node (lf 17114325167) (lf 9298113881832055013440) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 8559919828922833928200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p27966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44be309912d839e07e2895c4010b5e067a12ec25d04a20ec285dc55f099d14fe20e847d217514f629e855d0a7d44a602c9068889f13ec29d43578c1614b4227435586aa0e741ab5127805643b2892c009000a0522891c0050295116620e84588657014c22e432786560e5419351218b06447e2d285b8a0ab016482a511d826a16b429d511b820e163c291415189de445a0a6c1510022053288cc1cd006a077a748ce951d2219f474c51178b0616e232fc0170116403a32dc65f0b82196a88ac4ef0b0a1362889c6ed0afe021c2a38645049644463ed875b8f8a1d6a887c9c909ce26f2886c227050543960e190e4a21717f40f351098a2615ba883c075012d06861cc83930b5206820fdc3f907fa07ea882d0ff035a07045575103835a44060e08aa8a1ff26bc0d9897aa1fb0fdc1a74995932a06b40e18a7e932b265487dc1b512e543e60e181b512f543de27684e7185143d67e78fcb0cee3f32805c2830dde402a879c7290cad43c606f811ca1df01d405650ed80ea026a875d0e921ca271a874c1c721cf070c4d750e583822fca871c5610761434e7be8f7f0cee3dea811c17f204615ba4d9c17f0aa6434a080c1011365438687089d5036a2602870c1ad03862b8286fc1cf0c3a07ea25ac3f1096943760de8966a1b702b4115807504dd436620d85830b0a111286ad0a721a91dde3f6876d87221ddc3b643398672435e3f387678f9a1d9a86ad0d512d2069c4bf50d5835a06e44f449b38b1e3fa24bbd0d51366071c0da8976936743544bf81b3136543560d681c303822ab2869c0ad0341063e0be818e8e331c641f8866c82430484868c1c7038606fc4b250cf8b5216e24aed0cf038206cc0de895ca19f433c4b281a712ed433e0d681b913c1433603a8098a197060c0be8098a19301d405550c783a208ac01050c587e210423e3c0130bb9113620a844c8f7b1ef43e350c385c20ec2860c0c31c1542fe0e786190bb942f6008801701553686114829e9a07368417b8d028a1314243ec87958f9a1e527fec6ed1ff942ee0188442a173177437a86990add42de52b81a715c11d460e4875103b142d61ee84048f9f15dc37e4429882610a23c1c7cf0f051bfe37686fea167031c06a80d31d211bf637686fca1631bb41df86fea15b1bd485650af8826178c2388428a15b1a542b750ab81be046204fc19f08020ff4058409d813a001c04f467187f219c22a3c3c30c8a1c0a0cfc17f033d12d611482d1054912c62588547096942a62bf863f1ff9429e0e181bf036a2572090c12112d206f44d9412183720704513411b823600240904071839a00bc2fd831703c901be038800500dd1cd6024806e8e6700ec21f400380061cd439950a58c6e1272851c0790972026a84fc057213d42867fa87a4a0770b4481d509f883a14d430d8460a13b0ffc38d509b8bde10f284cc5f10c59425e0e781f68a2f073c28b5095839e187c0fb4517868607e2288c5110a2e15ba849c1cf0c2607da848c58b09a9423e35c86eaa11b0b841a8508b80760472844c0df029d1c6e379871a83e7073c0f950878836073401e8020a10b1304279508389f615ba840c47b20f11f262fa84c708891cde39b87c8a0ff33bc676856ea0fb17f401e84408e9f1f443a7507b88fe41e63089072a0ef03841d8407f830601fa145c28b050e0ec283ac07d0155116e20e845aa0e7107422e50718c2e187c1505069883a41a2837c30d0bf61a5c35e506d8c6219aa835c6f303f6186430e871aa0d3187c22e50678c3a07e2832c4ef0b713fae2c48feaa0c70f4c0c6506182220404010505f81fa042c010418d8b1e063282ec58b0a41416e20e8460a0b3107430f8460a0a705f482947cb839e187c0fd47a38b0a13bc268477f82fa1e8a3a1c77f0f7a1d0a3dcc7cb0f71415e2c284d08ef71f443bd50558c3e07e23cbc7e30f2d1d5e3eb87568f371f543d347398e721e6a826c17d2099414e2c987a38796063a3a8c7810f461d427f6c5931fd941362ca904ca0a31dec3e887b6a09f05fc0c180aaa09b0f5c0c7504b80ba388a824c6310cad411e3e1868ca08b1d8c3e687d8a0871854335504184520a8281fc5cb0ba219aa80cc5bf0b8219aa3f0c68f0f871f843f187be822b045421d85288e771cec3e143c18782406281ecff50fa540ee1e48410a0730df47f9503786b240d61d282a8a06702440c7503183a2074c1d8502f845209b2816c4990add1ebe37687aea057011c0358007015540a602780aaa01b0f6c80647458fae1d12813d0130809409605381a0a047039c0cf47618fae1d82810c41f084215ba80fc4f90a61407604981db04dd3fee7fd8690a037190412550198b021904381501785c2405611483cd0761404e3ea8770937307044dc5011879e04147f4500f831e062c1e7811ca01b0b7c19c47af8b021c02339c10d02ed19c60bf8133033d02c633885c90ce502be057800f01611dd63f684050e7b1cf43ba47318e621ebc2de500ba00e1c4a804c13702e9401e3f4875f8f8a1d7a802c2830f7e1d763f1875ca007037c010500182fe06827ffc4fb0a453ff634687031ff71f043eac7d70fa93fe602380aa8e8f1f8c3a34ff78fd61d363d6874c9feb1f8c3f04ff3878e10427f8c3cd04d13fbe3f087e30edd3fb60be80951fd70f4c0c7418d82fa041c0c64fe982fa06327f3c497099d) (q (ReplayFast.packedGroup 6 0x82928c665208d48be2e1922ea49f139c806524d8fba492e3cf85b2a4930c5401c81e4a08f411c38952478f1212ca922c3ef06f21042921c5a90ce1490630d845886074114181523f874a09a291ec4fb0a3d48ee0898fe894bb191452e52398d861c4291bd0190e0948d63c787dca4673b3c0ca8f00a463099c1168654a45f174432a4ff387de0dc47f9522d8072077a915c5f103c148a62c4877ea44f16240c7522580ae116a911c5f1244300bc0f1518f8906463a28ac5550a2a403a801c04f2005487e07082ec8857141c215502580a2409290ec7690eaa092a8a6c5cb2299486e01a81e2a43317ec0f047818bde1e02905c5fd2415482601c9208a42f16b480046978d2e0bb28f1c5fd007a478a18fc0390bf60c7c0f25215806e10fa909c5fd007a1112852c0792149484611a83b0a41f0a3416a520d862e0792905c03d08851ece23c80370f6548262f8831503c9481e02b9078a40318449005205892e18ea901c2e106a5480623f832aa3ff184431651e580aa47928fec24f076147ee1e781888aa31e542a851f98bf607928fbc5530a7547d62df9072a3e716fc0f151f1879a40ba8f7c12f01d547b6024816900d947ae2f881e2a3d315742dc51e7a07a1c4a8f2c6130be2478e896909703ca405c0f151e18bfa07928efc3c9082247761cf826ca3b7184c245862ca3b300c4243806aa3af17f40f151d584b2078a8e9c02f03bd452e026914aa3a300c4244806aa39f011c03351a7820a0f3c26cc5931fd1134e269855709b1409614d90249deb469c77a51cd86ee10428e5c2e10641472611885dca38f1edc31351c5832a14b4564451d8a3a11128e1c5c90ca918e631c8077046941468288626a383183489a51bf8a3e04728dec593235146ee13982d4a3730fec1d851b7881e0b6a1a0c341029d46d630b905aa367160c29051b1880216bc80051af8b0a133a8c3c025230d10ae2f3842aa35b00c48d5c5ef088146a61e58fe8a33f0fcc0cd4eb1a33e3ac28d3c52d1e6146965b481291681468e025806aa3430b9c075519f81863caa8cec02b00d541ae8358f231e0e0824789519b8b26062a8ccc58b0a42159426851978abe16e2819c04b206546562d4819ca3271ed43135191809a116a8c7c04d203546362d781a2a317126403f503787ee40da8c4c079097a42928c3c4a7215d4616306862d0e4240628bfc04900d5456e3968bdaa22716a480050a98b12062a835d06b1e2e0814787506b841a087c7825033851e409630c9096a0430834796445f8c3e117a80dc61108bd403e810915aa01b1bb485447e382fa403a3ebc3c322251f360e7906a8f8b0f0c80d47b3883645fa3d6c02b00cd1c16306862c86af10541ab45478dda151a08ac58b022907662c9903283931bb43824187839207620bcc179030d109e2098426885b104c21647ab86ba40320cbc17b032d07b60e581ec8f430ff4812470f8dde1c3a38ac6ef0e291c4637787108e1b1bbc38643c18dda0f02380c6ed0e011c0e37687028e271bbc389479d8f5a1e723cfc7ad0f551e3e3d6878e8f1b1f143c647418f8a1d023b1c7cd0ec51dae3eb876a87231f5c1c847898fae1e223b2c7e30ec916f63d985bc8aa31e7c2a8479d8f4215423b5c79d0aa10e463b58390a27f05f489f46078c2e1162021c0430c0d460e2c490ce8657107419541fb839e07ea885c1cd2215429620f90a48e67106c399503b87e240ea3e4c41b0f91426e20d909a8a2f015428b51818c2642627f5c17d1fd503ae0c080ea8d3f1bd434f423583a208d20fac1cf03e9127620f849c831305f40c4418b82fa062a0c8c17d0321079e0e681e683cb07340f241e1839a07820f1c1cd03c510fe20d843e888b106c222463b8dee18ea22fc41d08bd0bb60e982ec8a07108428141df839a077a0cec17f0339068e0bf81a2833705fc0cd47098de21c223d7c3c50f5d110620d8440887b106c21e506780aa419a8aac61b22a944c602a9130a277014489d47cb80b21f2a83ec41b20f945fe2618440a2fb0e941cf835083ef00842e681f6a2f704ac01046b18d621cba39ac1690e6945e6024802d02ca019a138c04b039e0a340fb426b84d60e5c13851778da61baa8bac04d20b545ce33b8626a2e301340354345883a0d128b7c61720e545b63188654a2d70b6480a82daa02f0fdc80b5169809607e28b3c49909a945962d5909ca2c7012c033516180ce457e00380aca0cf073c1a690668cbf164c32f41f9839e07e28aec7a70f271f5c3c9515ba15a15bc0738502a2b3097c16d505980b24162884c0e30add146628c91088857104c2155055839e0d0c82a515780a6416a0fcc61d03f118ce319856ea2ab107402b853508bd454e2c5852288bb1074026845ca2a3179c28386a48ed31f8c3b48390a29f0f3419440f785f6141c07b514d8ba219ba8a5c41d0c22120c22e5149839e41528a3c6d306a914a60b2806c8a4b14942aa8528a28b00b403351438792099a8a0c6d30a79110e20d8442a27f163c0c5513d874a0a7a189c3ef069e0e54208430986260c241d846478c5e191a89dc28d212544e62e685cf004144de1a083b08993132425e856e8c0f181c22647d1827605d23d8c6c50bb91e0623d862c8e6f1f443d885bc88c31cdc3c043458da611820fcc34503f144d6318866ea113059c844513384620ec2898c6130a2d) (ReplayFast.packedGroup 6 0x421c017920900e200846d38cfd1ba2149c2838185106137960178de4a12719ac38e86549b9f1b8429d46e78bd60e9c2b486310bba1b9c370869e9b6b084c10e8d289adf413c15290969a930dd41924d3784221ba46414cff8e3a19aa674c60d0cd533166478d79030605fc0558cc4999308146414cc5817a032464f4cc3842a31da65fc631217d32c669282031a8132860fc853b20b52bf62608440911706040c19138910717ac316481384f62d8211fcd79047e32fc05c904f19d108fe11f8399075609b42b6855b10262bf46508031005a135c6618883111632c424582151b59220e12084ab110602e48278cc89987156c018802d0ada135c57e8241198612ac4418cfe998700c42788cb181a2369a650c23f10260e641d5826d15fa413c05c8c72910705f44414afd98de00c4017802d1a6e329410a8cbb0dc632846528cb10732156c1d38569198a0ca42938afc9027032440982211976183465d8399075609b41038213043a329c6528caf225a17c41ba81e0990f084c6994813830605fc1d583a1102602ac1524afd8a0e0bf457e488b911600f40188c769117321c0178d2c91030d0c8924813902622044458c771aba088484b86131a65222e44088131aba084c10a90970c26324a440c8131102329410a81fd1976424c65348818ab615b411f803109ae0e641d5826d102634dc018888b110234b2445c031042a07f458b84ab1b5a424c6a44883830a27d2409c55b0ada060c0c0908709ae08fc0178399075609b44098c6f040e329c84b8613044232ea409c241102622062558b169027321c1038d49212e184c1108dac847f0e641d5826d1bca220c1cc83ab04da06041d081831ade08fc69b888b11020a840e78021102636d4661867b113136d62558db4902734dc0be8813010a32fa440cd371102060c0bf80b30302060c6d881cf1b9d36d620d88990cf636d269bcd3725ba32fa11fcd6f11060e641d5826d0ada06041d0855b0306135c20d8021039e0a846c08db1110234dc11f8cbe9a6f08f41208d369b6336c413c82751ac136c62b685630ab615a4667827720fd36060c1817f016535be4418399075609b42b681810742156c0c1817f1b0232ac6c28d251ade090c26b841b0042073c1508d41110209ec0598cd291070e641d5826d0ada06042ad81831106360465592db1a4a090c6b78db109ad35be69282430302060c44584a9095635dc6b7841b0042073c2e38d410882121c96fc20118fd4b6e1cc83ab04da379211fcca7193e329413a823f110137960c0818325b5220e4418399075609b40c081831bca08fc1208ca525b7078c0e685c5004137961cc83ab04da3792445c1810306222c44680209bcb06040c1888f1b9f22440104db18836223c0104d5d9aba07f41098c7a9abb34841038c76992f325c10a82091a41325e69981fd1ab1220e1cc83ab04da06040c18cbf110600840e68d37047a223a441c399075609b44418d5d25b607f469b48838ada06042ad8183039e008420d85c509ae220c65f8c9703c634da64bc41b1b62171430c823d111a129c6e782151bca084c316848b192d220e2ad856d0836135c441823f111a4b8496f92e3842a32ea96fc55b0ada106c26b823f111a0e6496f52e1847e106c1cc855b095608546d692df913218fc44f86e30e11220e2e2841b1106090444684ab03c634b2441c1e3194922060c081831106220401052dd847e329296dc5c503c5478e30f805923c527860e389e0a5b317d42f9851ea5af16b436981450a754b5637b86370add4b4e2c7807d00ea15bc1cd818ea5a3413401992a8a59f04fc0a180208d77106c20f84ce8d5b1ab435d85dca59b0fe42d68145033d4b2e24a848f0c22416a964c3f90266066a963c5ad026a0672962c5ad026a067a126c5650abe14ea124c24d071209224f0c1bf036a2782961c1bf103d4aa62ca92a8a583041419350459c563ccc1078f10860b411418252bf8ba21af2957c5fb03cd0a9e2ca92ae85470a9c1cf82a2a57b041c89f52a3879e4a8a2a3c575249a151a95dc1230142065a95cc1070a414ade39e92b586d21012959c13902e94ac62c49010a55f0414954c3d71fd12ad69548ab503662f6a0fac61d03e94ab611382af0fad4aae28080eaa5532ad439681b518294a562d183ed0d864a52944c05103e51f6694487d8a54f1994952c3ed0b461c4a951c10503114a8631f929f89c6411a94ec5f703c54a6e2bf8702a43b089c90e46998d32140a94cd1110e054a5e1589250a52b04a438a8ff7032d4a4e3b48755048d1d6602a81f285ff0eec16f835f03ae0bfc3ac824ca52317dc0f044b3896615342d9528f844e0ac412541c98c8a15fc0e4528d8afe151a3b1c3d703191d663b18758a5171b7c29e52898f2a1432943c1ef21f94a161f08710a5070da485a51cd87de4732940c3bf0d461c02923d0470d1a153492387c0a4ff0da41658404a4fb1994389527b8abe135293cc4d509a249de2fa8442a4eb409c380527385be1a8c1815235880a404c38144ada46a12b2938d0d70e2149be0868522a4db16247f58fe90066022407c802086070efc1818700a4d717e422052698b4e16e2933c4fd01d549961008f3ea4c70e0c2085261a4ba099a92fcffb0df949762fb81e4a4b70414192525989f614e219bc1eb066d495e8cb84d4a4ab0434192525380a2))) (q (q (ReplayFast.packedGroup 6 0x60c577485b992e216c649446188c2454254dcce504363332418c8311535329e653821704163482653cd45040234a264fcd97043634a20d2c2230349325e64b8d59040234ca64bc20f0436348254dcd97041e351242dcc7b040631da418c223041635620fcc219044631da0d2cc93042e34ca0a4c17f02922ad40d281a9039e012c653906910b506a63098882834b35540d28c97055607fc54d4149992e069497081490ac6156c41881a903f2122c2dc8c9f03fe3cac6d88063209e35ba64fc55b0ac616e46a88db100c6413c0618cce906320c464f4cd3830605fc14680a8906305f40bf883100ca1cb486a48318292012c418888b1b12425c81d90f2993f012c0e7818102fa060c0bf895d162e01940104c978292060c0bf8c971ff2335a64bc149034a05f40c180b7195e00ac577c25f012d06960a481a5008e2bbc6b580c119ad2bbe0d2804b008e00145778afd018603046828d7695df333c1028cd290df17dc13181e2834b08f40158831111606941d08149073210440c0818315de00840e7886f192d2bbe1d081490732104458b486f8c5a06040be85630ab6060c0bf848b0b72341c67880211a1621ba54dcd7925c234ba0fccd3303fe35620d4c1a90432083469041a99a52080c6a241498ac615a40bf814902d22a6c64f81cf03f2329c29d8cfd0352117c57741a9839e06040be818302fe01944458021225a0ddc0d44d0b834e06cc4114d0782fa05fc4f04d05898a432a67ec61319630dec8964c9f829205a42b18569193e32c46e7918e99632a6c64f841d19fa32c2678c17d02fe332e41b81a710d5327e54d904f0dd22a6c0a48c9f00ca32c494e81a5047932c66c28d2e993f2a6c0c0818302fe2ad442d823f210e35ca54dc14902fe018c55a814902d2018c023804b009a2a6c002816b0ab615a46c0885b1ae649dc03885229537158c2b4853907560e841d3817f193e1b8415483591a2a2a6c6b38ccf238a353254dcdb70ac615b42ad856902fe32c46f9907f066a14b40ca8a9a996305fc6708ca384f62d9e8d28a7882930eac1d0855b0ad232c40a48ca3000a011c0258049053e341c6858ccb041207f413a8d191a0a482403892e319e2347c2938d110a0e2d9a651c1490f5a08f20d2c2631bc905269708d2f029232c41d5817d074205fc023804b0092332c68382031a32327c68e82a904f629e44c981a5140d052665886e91946052497283431b094b962b185691a32080c6628d06829306042b1856902fe052468c82031a0e07e48a4854099471eb40c0817f0296346465182031a0e4b9c0f9828d25c94b9e973827125c94b9e0c1817f03e202a4972c0b719954b86017929ca3ff120c29b4dad8bd647fa658ccb1000a00ac6d6823c9b6305fc0be90d4996332c46d6c40f1b5920c60c08183106136260c081830ba617540104d739b1235cc0618ce50406333a6c4cd6f1e5536166ea82031aa935ce6a882031b9532c697292e100ce048c1d58563074215a4023804b009a0a7c64b8c9f0dc215047588d7303fa36c46a68cb11acd35ce2b181230ad215041d083ab053e334c6b98d411b0a362413d8cb18a5a2da264bcc97196235f2972c5f7253a078c1318afca5c7156c2b484890a4649da970c06f00ce122c0258d5525c24a746ea82091af14b8669782031ba94a7612d929ca41b17ec90647818c221e0296ec2a905a94b6e0c08183039e0164010513980560262892c295015d02ce14680b299fb06040c18cfca12b0d0c0f95093a41a07946e8c3150a4536b60be817f12b902ce0c1817f00a202ca6c7c581078a1c0a6c0c23f009a216a696c059212933763ad87729943016430f8ca0998b07e429d4cb5996a35041108d58996b081c1078d7c995708746a24c9f8026005430686e695fb08f457e8cab018e02dc63f804719a52bf606980cd018231bc0238c9e95df2ad442dcda91baa119c6db48318b8a171c010423f8bea00c42438afc847b08f46bc8831198a216c017823f1af2085465280cd1af1216e11e8cc51af206040be818302fe00842e2806705922bbc41181a710b52bbe4458399074240e48e681e5225a325a418c1cd039e325a11fc23d197635e482780b919c908f611e8cc51af208fc1d58399074217ac245862d0b921834309888b054200bc6c082671b62195c1d583a105422bbc16082bd0e522d5211eccc5047e15b42ad8831039e329c268823d19ba32d46968dca996b33144188cdd047a18646bc823f225a32d42fb802f03ca087c1ba8d8e996b337465a8d789adf030c6664cdd9af2034466e4d2d8c3218c42f5909299bb35e4418823d204a031464f4cb5842a3caa11ec23d196a35e40c1817f017202ac66e423d998a20c40e7823f0302060c11e85f7005e07944458021225a3fcc58bc17d02fe06a64168865035223ca11ecd79198a20c46b7823d039e329c1d5839904ce15b42ad84d1162e34b42538dd09a5b36b410a8d2c847b08dc6f291250479328682a8ca0a24b03446e8d2e3194908f665a823d1e5535be1d583a11062184c6b74da7805a05c2653c1810306106c01880209063369c6bc8ca7106203446bc4ca7994e07f46524da7998a35e411f83ab03020e840c181cd005e222c010904f053e22ac89a8db099fb073401780209063354465a8cc51af206040be855b0ad2060c10481fd040a372c7958d8f039a) (ReplayFast.packedGroup 6 0xd3a995c19f009e4002994c3cd021e023c0c4532780ce1eb40168188a64b1f4c991cff519854c86877819aa63f4c74642821f19294c766408d6d044635fa98dcd6d1a86082c6405319805601a2973c61d25cd4c5e02390eea62b0c2c1d8531385c60ec28b0c04722c14c460f583671c5d1f8627587e0a61f01240a7433b8ece0cea986c02b04cd49b62d7926ca617012c8964f839f0a3e0433b8f82a613003c04c515187fe4542983c59f1a3d4c161fe90148227163c08951938e62464a97fc2e125ca405c37a92fea6071afc6665301873a49da97fc2e1202e0fdc37b8d40a5fb04d40b852fb8d72043419346158c2a1b528a8c6690cce454297cc64f0e114bde1ff86690542187438d52f5873e09ba979c4010b5e49f2978c047009e05ba977c13908a614f2976c42509614bae2aa856509ad4ba60e99172a4f7154c93d52e780a2425a116c6f7045a0ec2972c3cd03ba1adc191517b826245ea971c04700d54b7e3208227048d064604a8190a5bb077435b8326a5b704ac93352d382ee45fe8bf8170a57313ec88d529b83020b8c80a52978d6e1baa8e4c0a723914a060ed8109064d49f69519277a00201d46e5526f8b5e19c2936c3b12002496e03d8dca81ff03fc0878020a4a73414292523ba25a0aa291cc3dd07be29fa907d2cf033d47f624c8dcaa3af07ac1b18f36a3ab0e941cb83ab20d147260528020a38b067c811814ea35b15f438151a585ca1a7a230c4610855252e19183250072078a4a4c949129617728c6c641163945d62bf8581146d45963669164a2e70b8c0105151879a405481882e50bb906462c98190a21704346a243578b260f3c1ab81d91fd21e8432f90cb81fe0082703c2a11c0e0a9211ac497093208d2843c22f055141fe01b84949c0b3fa4702818ea0d340c48e483b09ff70f7c1ed8a9c9ff30adc1618af29d6f00d48f54eb5806a441a6f2c3dd1bc9382e02984909c0f01448964e058066026a6f9c18f1fd200cc8764de587b62d1a6eec2e50761373e1d89031045a17723e6c0550f99372e0cf9001009e02b26dac7b50f06010a6cbc3cd060e47f26c9c0370889361600b814e9b0313142794d7d892a45d42464d79809607ca6bbc30707611c6e2d784010e35044e08981909ae719a42ee4cd38b1e334a697c6451a5d35be11692049ad719843464d6787f20ec26aec22d0c75356601a91d49aab0f3c1ab4d518c7e139c7fd8d4d8c7e4a6a6a4c10d0a4917fe21885fe9a8b10bc2924d418bba34cc0f883509a6f09ac137822905b134ce36486d10bb934be043824a9a530f3c7f44d2587d64a5a28ac5650a2934860be92d28cbf001c32f4ccf8d72333a68fc3eb24f934762cc901e990f18046434d1989f64ae268ac3cf24b50d060728340999b168c6664cc387ce330a649c04d192534462be92808857009c21541c9878607221abc58f2475011602283569a170fcc88941d982fa07623d0c17f0f41327e1e5818c861f0c3c64f451d8bf21472683c41d25b5341601e91d699fb12248d6445f80b2117a672c03d221533861f992c499af063c968809a99a73fa40c7807520c1333e17081131a9133361f687109987167c91c4cbb8d72148a65bc3d324d932d665c8cb70add32be1f086650572411a655c5530aba1ae49374ca782660fe41a74ca5a0022ad23d8c2a1054a01d492946cb8d961ec2263c40123190cf625d84c70add0cee19e838b067507ee0fd819e993f038434b4c938902467228ec03b0a39321e2ef917298ef012406f8165029d31ce6398c770442083c75a4c779d76081c75b4c739c0a381c1048e0a9683185c3354aef800a41ca440c5b10e5d21be26086548f8f09e45b646e7866a2d022b1c0150f8d07e623c84c120f902ce6ec80b303f21b9c4378345047a32d4028856290df21bc6be821b1a4921be1108c868dcf07e40a48afd18fe324c1a28cc28ac707e42b18221017a33922b1c1f91afa086c2b18d2483f307e42b1c34515f90e9e1d38cab1a810e9e103820b1ad50d1601a886e83f305240fc8c7f18ee052469b41f983f234943748db483f3085c10986e91ad506966ae8d4125be3492059cdd9034a02cc0fc814918e507e60fc86610166096c94e800507560e8482792dc83f302cc0a48ddd18e6183431885eb07320e9c0e6929d04b600e400681e10cae1b9c3568324816702cc64f8345253a00d40fc43458c2606a40598c9f0ac61b844408059068a4522440c14915de329c10b8ca51999158e69785630c26327c2b4817f042e32bc20e80592292416c96d853b027622046c94caf829206a45778c9f042e02cc3748ca695df05f412f8aef013a00dc262848e994b02d46524ca7995e335a64fc149191d320e01c929c98e71ba464b4c6f807a4a720d2cdd9029206946478dd5041e35520d2cdd9034a4a7401a81490166323c0fcc1f919c12a6e3de86a483f302d465b41a5834a052442d81f902922a6c0598c729537052454d825f236d2a6e05b8c6e83f3052442d81f9190600140288a9b016a2bbc65d4c838292216c0fc817d19a62a6c05a80bf1976372c12f84c5013907e610d8d2e834b052465381f9034a327a0fccc8303f2324a653c14910624a7412d8035241e323c6538ccf016a32ea667c223195f02d465748319062324c63d820d1905329e672822319ad325e6538c7718f607fc6414aef82fa)) (q (ReplayFast.packedGroup 6 0x47ba66bc595209a01d466b45ed8bda17c419150b3840e08847b04dfd8bde110a19fd271067d1ab61e886ad0e1137e66fe90b3019e03646fc4e53a666394c104821f1c5d394e9998e37040a394a194c6e5065150ee1e792e9064a0c8c0e680fea873164c2675437810a277aa1ac5f7244147be17191ee9443071c0df8a209b9f0f346e74a4d8aee15e42b98a4ca8673efc7e5846f1cc1364e2fa8d92a8630134a17c02f00d5278e043808313c550b601792e29aef0c446bb51b98de60b848dc542b837e286299bc165033d3c8e791942d2856080c10d9336a85b3c8c111820d266d50ae712820f1e0d3c8e791942b03fe085c99b542b9e9e08047294f239e463c3c1058e28a85350a4a158203043638d2a15ce27041e3c32a14cf2d1cd608047b04f3fa8523cdc79f82231c5950a6a148e47041a38faa14c20f04163dba996c04f00a24cb2576c2c915d945ce8189173076102f605e80c51cc12bb615a82bf15d9509e027804702e529d616482b514e906c60d887f8a84b0b0c15b8a5e87c70afc531433787c60cda61ac5770aea15cc61a54238b6225da0accef71c8a056476d4d85801e36129d3c5a10252065a354c6a9274d1a2e34587e8a843417c0bb541f86da2752a0ecd1f283740f46a65419a07a1c0a95fd2bf0ca9505e09b81ef06a9505688c922d0311504e1df924e9a33163c68c438f8b1e063a054c38f01521772a08cce503ce17dc26750d78b1e1482721c08f020606221a4c34921ad37f68598dfd019a390a74dce9b019e03546fd4e9b9d36031c7274837906e06f447b4e1b8d4603d470d5351808e4d440555353800e4d4aa07c169033d503600380050155502e9d4930ea81300bc03340a98ac6006c0545407892213d286bc0e50d371a6c176471587ce1b0c38a90d7066d4f9695480f927ca4b22a02c5f30d79500e5f9940183662b2a9f3c59302064f9a513ca27037a06cc4f44a27944e069c55647758eea330a9ffc3b906ba344480990b4a00f401c14052558d7249529fed11104914fee53f81a714154fe60948338a7ef04e49fac04702e9483e2d6920ea7e700ac0b6419187a606429f8cfed17294fbe6888c40a7db080c73153eb83ae2cc29dcd21925224464672922d271d08e61dd823905f20bc49dc53e989e63caa653cca7051a4b229f3c09103154f9696891c8a3fb097c16b50b987721c0a37fc61b21710e462af91fc85eb1f5437f875707220bd412352df8c820f0c3ea92df0a921c0a96fc22707861bb43ab839105e24b7a9bfd18d187a2ccc3218c68a31b4dfc31f918ca6ff4dfc59853dd8b16135c9ee84d4a7c717dc32a438f8032004c054434f871e0b741a7827ca7c3005c00880aca7bf1b3422753dd885e13d29edc033022d1a7634e850105d94f661ae8bc886030b7c18053d78a42148c35a8440a7ab0ff42e785d50cd64dc29e9c2eb07614f462e785d50cd54f3e00b800901310c0e351857d01e60c0a38ac59f0e294f363329294a7970efc6a6526387e6498a9e4cc5516d6199462853c78c7e491a9e2c12706714f0e1738352a783198415453bf8c2217729dec39506a54eee14a82d6862704cc189433987ce1b0c19c8cc2a7731db43ef86fea5cf4b2409992e7194d4ede13385f705094ed60f7829ea2fb17c40f24287850e45f2142c02f03c90a06142838d050134b6369813b228e34b429e53b38d6a1aa46b953b1805a045a9d7c12b05d94eb601e91e0a757011c05653a98012004403353a78d6a17729d2c26d04d24e8e01a91f8a743120429c539f9a66108420d851ea73b00d401983209ae7199c6b9539b8c3219aa9ccc3b7049504660028118a72f0c9401c8322a72b0a94150805121914e4e007800501354e4600d800d012d16362c68708a34700ac8d1538987fa4e229c7c58b09ae1594293538d89d630529c5c3cf27014e2699380a70092066a9c3c553270b40049c1d12702ed4e06082921b25454dfe3228c3aa6fb08bc045918a847708ec37f537b8be217b419353798c4a13ac348537789f64176217905ca50f050494353758be6195a9b9c05505454dc60e881cf05411a2e39d868aa6df0f0c16386410f8a4db688886fea6d7011c86453698cae135a9b3c5f70cad1c563618714a2670b8435b86ab1a8143f637b9132852f0a5c87e536589f6162c9b1c42f0a3d4d862e48656a6bf050409e8020a6bb4d6402a829e9bbb1bd46ee535b806600d41935359854a0a7c9abc6192259420e2c59082a6ab100493b5353800a02b29a8c00700cd4d3e3d6802b001e025a9a2c5010add0d3e0f4834ea19735541e7817d0b26469c0ec865f219634a290dd34524360c829a6d28d22224d229a2c3210bf60c926b3c2e11acd3fe67fc934516a54d2e19183b103aa08941235349810e19141244235846a0ec20e4c22703914d1e0168118a68b0adc1578b0e8a87150c381428387d61994141534387e640022a1c5430e2507261e181c9222234ba9a0c3e307d62f6299fc3f320714cf610c8f3ea5cf4b9c1a953379c5e388410c8e36a613159c2ac8520a48f139c15d83eb0cca491a932c7ad00564c2278bd3371e2e49947235337a66e083c10d8f04a677011c025829ea67304dc94353379c46080c71641438b5a050c0d153358abe022403f5333843a08841038f4ea663081471851a589fe1b1c35591a4a65f1b7c38d532d85c2) (ReplayFast.packedGroup 6 0x7e41d683a323020a845a28b5f059a15025a2c05b056a1506374931a8667328c27842799b0e081c6b14275992200bc245917d285a01bc03580490ac2111c2f88705075a0e8c2b386dd23020aa41c084f10a82328c13c8d7a83f30ccc0fc947d0c264eb4231920b04ea2d149048c911b2a32ee1058d5683f309d40fc9480994715ac2ac94851d6e135a5b3c56b0ab213441a284ce968b15642b38cba86670ccc13a81f9290636ea199c1f904ea32442378db884eb07e4017827522fa4eb4199947f1b750cce13a93ad005e45f4a17804b06662d143738dae968b119c6eb433383f209d49d6802f22fa077ca17804704b20ccc2338ce7016e32f2199d47f1b5d09d60fc8463066609d4a4887c7953641f213acd7b285e012c6ab804719c6118ca17833300de0e8c1d6804700960a7c13a80c5059208145a6837d1b2104962b083a3075a0a7c37980b103460ea42b381251afe33546a18d870c1e0d642a08ca2824b1bcc05881251aa633446b186810f8d04962b086f301620e8c0d1812519be33bc53ac68104ef09dc5b641258de602c42b083a30752159c13a81251bd2183c1ac854116cd049613a85610ace29e44c98b6d040a04943408d9116d2373437085408667118c199806e8dcf352c1048d7086670e8ca1780470092012c00a81f90dee0eb437a83a9039a0ccc66d8d4f1a262d146dd85f114ea177414f8d750c1e09d41ac86e71b852d16a1781f90096353c1068b44866750bc0258333168a33661068d56968b07e423185590ace51fc6ca920b00e23742199c3331bae29d6a17804b008e118c1d683a30be21c1415484f50e5a0b62199d42f0746011c2b080490346012c0fc83ad0752159c14f949314ea183c30683590a820e0413c8d8719aa350c6518d0c84f30e8c1d483590ac2068c13c8d09040a343a13cc27919a2081466c42799a36351c6b48d630a5a0ccc13c8b449a37328c1028d9e94eb0e8c1d6829f0ac2068c6738d7f1a3652541be819514e952566ad82051b31524e1d183ad285e011c025829f002a1bdc37a81cd0bba17c40ee8d7f20722bb2a17c463285d52466d58db908ca37220fcc46303f25242a43d367039a17f466393bf9ab6081c6bf4a9b8ad61564637946b09a907e60fc9367277e36bc0e685fd198e356c231920b20fa4eb4a438a9b1bd5521e18b87ba9537159c3509153062a1eee1058d9883f34efc231847703f21894111820f0f7644a46a547bb883a111c37b856b075e15842ac81cd007a34142fe93ad28fa41f49058237198e1bfc1778617093e1414a438d471ad2358c90686471aca1eec3498a9a83f34efc22384631b564eb490586b903f14efe9df847508c65246a188c90a91f31f41048c80a91b35eca2cc2091aad4efe6eb9367839a17c49df4fe38dee37c63798b409ba712548394cc78dee1bd420e9458991b1a2433e8d8690df1bdc37886890d0a32344378c988bc31bdc3788fe3198e098c9b341f98bbe17846f88dd303f2370233ac6f70de619d29dfc6f70dea10749df548b841a357aa44c4ab0851521e6a98d4b1a9e07e46af54858dee1bc412d9366a907375c2378c90a90332446dc84691b55289e4f08a26a8ff36e42338daa8ceb185c33a547d8dee1bd40e6841b0bfa1772a3dd20b09de484aa3cc04b285d37de1048df6a8ef0f2c0c454758616487aa39c315223145463799150a8e3067c55a546f8b520fcc0cf47518bd21d429d1c317274514a6024802d0a5151b624b84d480d3011c034546b84b2341275bc2591d6d061e0148186a8d31cf493f54678fca1f546c754658b16135a9f5d3eb1751518e0ff8e32871f0f2c1c74c33965219146195461837e27aa8ced45b2339507ea0f8ba8a8bf517c7158e5503fe38e2a2fd45f042e082c788545f9e4a08047a854518b16147a3a8c751085904660088118a47b160c91e520f87e6483a7ffc5831ffd4b66003800500ca5082319d2d90caa1bdc31953a785be4f129b8c3fd0b5e46c40cf812b23914cc63599450a5f70d7420252db8c221162324c64924091dde37782270eee347a3eccd110d461f62929c3ed032d0c4e1bb83128cbf05f432f43e587ca4e9a8f7c0fd25b545d62bb9174999f0f3c66743ab875602cc31e839904d91ec69b887b0967f0f9c59f4b4b87c20f741ed8b4aa283396c2388e6a90870f0c38047f38aee15e442141b7838a1fca0d8c1b703613da609d91409e8f043435c92531e8d2a5654a8cc315653d1e1c092fa83ef073c0fb4f3981f647ba726cf391e8e081c7264f39843a4cc2720ce411e72082c7b4545d8b3616742cc8adea8b7003c0028096a8b3187c2ee5457806e1102a29d4531ef1364e2658d92a8ab419c29b4233843608047ad40d7846618ea05ec0bd28a6035c7044db59b6a321aa29c0bd1d8d5106a1f8e5b288239aa859d0b31cd6082471a545187a21c22a27c39d07260c8aa26c0170012026aa22c1cd2889512e2ca8708a8933c5c6bb8d7f19024c7e1078d42a63b4c7c98e50c5878e4312089c3cf022548fe04c81db247e4e72a23c4751f69359e0bf8d66a63f4c7c10e82211b313cfe07f8fe89ca7394c79f543fa87e3edc2348fc0a88b07441345443a87e396ca20c4671cbd50fe23784751f6550f62ba857317c50f8e16483e2a6b73db472282171e2924f62bb857312794cce9ad90eca4e318f405951ef8a02)))) (q (q (q (ReplayFast.packedGroup 6 0x2e49b3804509b6125405c9367004a011426d8b67008619746f3820f2252357a021c04301724d9c01281cd1afe360c10785f7198e350a021c0b926ce009402284db16ce08846438de6804b011426d8b67008609ec9b38da5004a109c05a8dbc804b010c13d9367004a35d402284db16ce1a1c6438dbc804b09ec02193671916488c11b8da50be2011426d8b6703f21bdc37981cd0cba35646de8cb30bca1294012877d0f7216ec33c87ee8b771bdc37a86471b7e183448885dc84f709ec05c4427808a136c5b38c8684f7011426d8b67039a109c2dd827b193217dc32e8cc7291d14161048c7c84f709ec28286f71be237ba282c41d008a136c5b386f70dea07342fb865d198e177430b850484f7011426d8b67039a09ec6d985f70cba331c373427b83f21804022867d0bc6189c3db877b230e0134017841d09b62d9c0e6827b068a17dc32e8cc716bd09ee1cd8559198209ec0618cea8b77109c02284db16ce379c1a2865d197a03446bf44279922375c6d58427009a073466385fb2292187c82d91770ac2159c82a8cc48a0b358c1048d86884f011425286830bbe355c301820d008a07e42139051215d109e0fc802720a207e421385051b2a1cdc680442b8552204a13dc075219a019c01080f91fd102d62528c2a808b010c6e48045016a09ec30c8dba84f717c49b38c8b09161c1413d8dbe816b0114021842b1b761ba40218d8d0be2010c10e820b1aea353c89d8d5919b602d4659442ba6ce375c022c0431b7201147f18dde84eb088498f40459b92328402285bb1922088c6ca404596b616ec30080450cee177c0fc82750f6e1dec6518783182632e46448c9d004a10ac6388cb518e932e63c1877b008a177c0fc820f1a963594012842b195233d465ac25928e51e0e37a86f10f05328e6408c13263d09d602285df04e92d6e2dd8601008a19dc2ef804303f236946ba8c8b16b641440fc8025196609649d191191b820c542158cfa96b7088c6c645bb808616ec6dc427b805e19840fc83ad074651e49718d4f19b60aa413d8b5a9943372405c85bb14e9304e2b08567194129d61108c908193188c98e40b9808636e2022c04303f201146d28dbd0bee52146ba80c91b7629d4645802f03ca0bbc05c8dbf0cfe087c6c68071062a37042308cfa81730d1465980c91b7652146ba80b919b640941048d4e94eb03246dd94850d8308846ba40c9a90a35d41a28cb30bee1b040648c8a8fdf33a46df46c19aea476c6a782050dd23632022c1cd26ce01146f385f7290a331c6bf8d5b040e18662dd8c94808b0114a428dda808b07340228cc70bee44a424086c0808b18646a1820f0b76011230cc209044231f42ddc481286111862f1842b08c21dec2dd91c6808718640218dc88c331bdc3798a7519d229d46d58c13094a129c0218b670de6321c6f38cc10c3240646ac46198fde1bdc1d683a30de619ac0588619053d1fbe0218447204a2d7c01a8ca31a8608843f78c7c994700d40218447041e08243f78c8096bf32b41048ca894eb377c0218b671b56111c53a81f916be321c6f3867d091a305a643c6f70de24f8a609c04316ce111c0fc848d182529d637b86f5039a17c453a85dd120e129425386f70de219544948cc10d0235646c14a758be207e437b86f10c2619545af8a751ab233042538629182529d61d683a3054229d25afc4a5168b19e46154a759abe29d46c1465d8dee1bc42fb825b0cb91fbe023848d00d5009601294888f0717ec18f831726121af2360cc990442360a021c1f900861e0c3608d951bc6088c106821f1922355c6bd861d290a40cc1388ddb1bbe36d467147bb8c3a1ed61058d5a8f07010c36f8de28e6f00bc18a816b0c174ea408e427583f2189a021c6c104ea010c0fc856107463294a168561074607e46528ddf192240942b1c20f1aad09d60218275088e07e43798dd71b56377c248802f0ac601c46f08693203249240f28d0105de11822b1c6f70de63654106939b1aad0cce3dd8d5a808b3264a428c8080871b0435f866104ea111c19986210b7e182c0fc85610ace36ac29b85e30086158c6ed86770c4e1edc3da877b0f06011468b805506864224680842b0dca37822b1c5e303f21bdc2b585610ab21bc42b3856280871b046ca8043290a087c6bd40438d7e09d437581f90d82376c64387b50f06010c67187b70ef636ac2f183330b7e1bd41cd85590de20ea418f8d012612009c35e8429093e12ac65c921b00ea09647f4923e8dc3366c1118c988d8309d46eb43338c161afc13a8447082a07e42b085671bae36ac29b85e3066617dc2fd8ddb1bc219dc31786930c4e1edc3da87370f06072c0228d570dd6145c68b43338bc607e437b856b0dea15842ac86f10de6159c0e685dd0666376c2b1c345290a195465a8d7b093e009433f905108510cce33b862f0fde255c4a186c1232509d61998275168a158c2f886f70dea073431485dd1af6158422385670d7e14dc370852d1a2e081c10e8d5722623652370c2cd1285158e5a2833304ea17c437b86f5039a18a42ee8563001a45f45af86e11b2a08746bd4b5f9b162d7c8968375043a368a5afcd8b040e35a25a2cca3290a0ccc2f886f70dea073431485dd001a078c12c8b450ad615842ac85671222376c6d584ab19692d163788907125e18fc6ed433384ea0ccc2f8870500b6) (ReplayFast.packedGroup 6 0x1e141df83c30e9e061a213c601066724bc2e985cd0cd618248c184270666189c7f58081126a241c432863f0afe06cc92388f3096a22aa313d1830c4d191e48c928d1145189e483893510ca22441f683c3251a1f7c396873d11e649fc0d788c525622002199c5d30b8a0ccc7f686568c1318248678619905a069c43246098bbe161439686230c1223b441183c5059a3542304c1bd0c322122301c5a50a6d177e2ef872d083a106c2468603125223cc2778609126a24bc30cc3e1077207040de8907105a20046a692b10fbe51a446246098de62c5c18b46038e5a161c378841f084223cc58b81b30ade16a4432460189de177a2f1c5e31222191444c45e38c7e19044464125824a3dda2f0c5a50a71177e21589008b770fcc90b454186fa431229fc3f11b4114161fe92c4890b154c7f4442b801a0054231806b08c617342e2841d083610ac316943e885b16ac2b7402980521d42215c5c50b9a118c20d841d288618b473544299216250c31f8944884f005400d80aa8667161435d4317883e10842da85b70add09ee1fe819e84f3241c271892884ef39347204275840a3942104c507085907e6015907e824b3e242968ef681a305a498740cb8196034c0608e0881973ae405d8e4481730f0c32085770e0501c61e58cd2808b0854022406d80da01c477e81951d8901c6235923280db3bfc0ca8ec6808b010c10c8f6a80873e741088f7a804b00f40118d0723c5008e0128dc900464eb402186b900464eb402183171b2a482c24384851922088c6eb404380464eb468280430bfa49242ac85670a4651ec909819106fe0e040904043804651f4021920b090e12140228d99192a01b43da40458046010c9058485090e51f40228c85041a31f4036c61d0dd50116011804324161214a3e822300da1baa021cd950046010c242848728fa011430e8071044602e2038c02328fa18743da8c94808b008c021848504f5010e01193ad07360ea4192810d28fa01bc022804300e2423c0378223004651f430e80b9841a31f2038c39b07520c94086806f00863214847806d8c3a083c6a3404580464eb41cd83a9064a0434037947d1b2a32443098cba8087366464a87bb211d009602180b9004651f401280710c3a0114637806c816b519c6614071804a02d4021862304f6008a022cd5f041a366a012c0b5004a008c2fe85590ace01c402240c98b721cba05ac043004617f4012853f09b6484c54d947d016a187437b841b0dea42fc2b085670a6e32346258d7b0de6316405c93ad019207c45e586c301a21782064cd7916da0acc7f98bf4816b136c011921315365234021406d80da35b41068d4280db082410f8d468087009401180430912375a021c02504ea136c011947d275a00f490587c70086136c05a810d0a5201b4023804b024a342468782051a1902d61cd83a90d720c92021c023241641f401285fd0ace01c40fc40258172008c01280c9008602d49b3948718de379a05ac02328fa36f46dd8c6f0c2635d41038d4e8087032401180250172010c6de8c6f0d81010e05a84db0046010c0e680230bfa331c31184290193008c01280b90bfa073464c8c8b18de032a05ac025004617f40e680b50192322c065d3670665032605a802500460324a438d75043a3632064c0c9016b009405c80230bfa07346378dbd1b364d9c663948b1bcd009605c802328fa00946378c99016a366c370820b1bce184c6af40b58046136c021ca9b016a484a012c44709b6008ca3e93ad0bfa15642b380250c26124c905931d062e0112012c02328fa17f40658025190221bc3408c950c1a326a012c0cb004a1a2434082790046010ca3e402580464eb42a080251afd032e05c802328fa109c13b842b1b060d140658cac8857008ca3e8427085609da021c60d008510ae05c82071abe0d140658ca884ef0eb41d18c8118fa325430682a104ee326a214c0252759109e3118023275a0094a474333990232546638504817302e406c8d7a84eb008c23e9430817302e426d802328fa1f1ca358a9b04ea12243068c71193612a45a2427589b615842ac85b904ea008c9d6946b09b62a6c90981130f8e51f41cd856107460ea405a849324aa423c36886cf2812502c02381a321a909ee84793ac84eb008c26d8a9b24264eb42fe841b0dee15ac1d785610ab2073405a86ff211d02e602d863d09b6008ca3e80b904f6521c199849304e90cce3098d57040e35ea13dc02309b62a6c90980b50f8e02e4a3e85fd039a18a402d8493198e0cca05cc05b0c7a136c31180b904eb008c2fe856b0ab2159c83e920b0f8e135498e93a303f349248a940b98c46016c26d8023275a17f40e68493198e02e4a35802481731584011841b039a17f42ac86f70ad60ebc02d84db0c46124c37f863d275a1354909908f016b008c2fe803d0ab2159c8494045a492148a012c05b075a0ebc1d1931d04425122011c04509b6009402d80b926ce008c24a91288047009405c9367004609d49df4043840e356a011c04301724d9c012805b008a136c5b381f9039a02d46d78d5b0046179425281cb08521de41058d990f0637ac2158de9084e182413d442b883a1bdc37a86f30c2e40642ee442799ce356c1d683a3085637a213dcdaf0bca104c26d805304f637a431787310d2637b430d8dd284f70a5433a40b58ac60092021c02500b6)) (q (ReplayFast.packedGroup 6 0x348b940ff801a03fa354c00d0d51217e006935e90ab00348bd4851801a4f92426c00d226521260068d72907b00349d94835801a432a1abc00d06ad20b600691c8903b00348a847f3801a41a23ecc00d23a91f1e00692fe8f77003466947b1801a1ec2365c00d0d951ed60068cb68f2b00346a0478d801a34ca3c5c00d259d1e16006905e8efb0034830474f801a431a39bc00d217d177600685dc804300340104735a0e6172424e473186ea4232382c4f90dff15f43ec41a9806210fa064c0c903521b866ca8023043234c235dc02319b21aec69546c1a2fe01ba35dc2190406351a30cd2e31d6106a66eb86190dba032437181a90f8e1fba33ac0231b3634e40ff8d5e8353008c1d4839b06460eb42b583a30ab21bc430991a3261606a4316826f06a617bc29484d70ba6376c323c6470cea2be431f8b008ceb19143208b968c8f2e645818643175d186664880c9004634c410b8d948baf008c2eb8c85042231e22ebc0230426087469545d38046174c6958d3f05f633ca2e9cd0305f20bf467c45cd8bd6195a22fc6132615032606486e91bad032622f945908be03242e68a7488bf032422f85d71a86176c64085cd8e6a186403785cd0ba5186602591d88bb7086c3f745d784061fba2e9c561074605a4a38445f8fde080c06486df0dd2174c2b085671aae175ca41845f1b71175e025806f02d247642e6c5cd28fd174e2b083a328e2174c39a856318f9174e2b083a3194a51c4028828d212916760118d350402356a064c59d019235ea2e2cd270406350a064c5610ab21bc437980c888bf415422f40c9881e032210ac2150b8917362b0856722d2117e29d845e8b8b07f46ad459d8dd2375c01182151a6112ae0fe821318f912a60118d431a4e080464044a7989e2da43328c4a894b038c811842987263fa220fc00d07ee08a417090172536060c1d5939d00424cb49da433f807a34148f891e08627075c1244279801a17dc65f42518012448a0fbc1f704a23a8c2528e9e84a312a42558fb483ef3f3475484a71f7101061da927e801b010449181c70019007e3ca878a80370b3c348400d91e6003420f401585760fac928400d862601044918731001a005467081f708421aec416801b09da06fc3c68849106a4c1c39487eb0fe6492a00dc041124606fc41e40158c32003602089230d760c4c7f6873103ee108400680411246167413c81b50e0a217c428887505760fac33290470c7e1ca439b400d86260e0c39881f708420f2400a801b07e6498c39489b306263fb42e985c50caa01044918ce1105a0fcc39881f7084205f41e4801f002a00342eb90111fd21dfc0f2932104a2048c099816505da517c1d884291bbe173419f86c1116117364ab89190c7e256a19fc3eb0cca238446781eb0d860b7c19f44d18b36347a0fbc3130e6217340fb83f105a208a43c18e0683ef007c00a800d003607da210c3f105a24102189c313083f01043c28922883741ac20d8211042a07f47a7441b8f6a07fc99e431389a201042e985cd0b8a005420f841b0dfe0c4c84b912d259219c414685530e5220049c8884c86271bfc67086e109a2136c02089230bb6174c2e2841f083610841bb92c9062619c4099885501420aac2a987290dae1eec279939f02ea135c02d808101b624f441687410f5216ca210c4d10082174c2e287290c8e10849c886570e9e13ca323c04112461bfc394893d09a2136c3708ce1105a16cc3d287a71fea1f5443486470efa330c4a281bf1a2220d433a88c68efb23940df8d11103a19d445c464792b61df432381bf234e2122434c93f126e330c46d485586ee04cc1aa480f851a203a426d36909e51bfe02089230dfe19d402089230dfe1ca464f85c50bae1af439b884d001a078c0da885510d2075c35187bb10ea190479a4675801a006c33a484d836a2132432c37d25811dde1f58776905b166c2cc894690471904692481785823c5a409c5770bc7493405c44d18ba6171420f85e3083613448799438901f4ef48e64801879647322f1c5d30b8a196440087290bc63f32400c04104f2248a3f7c0231a611f1e6ab81ff1b291eee2e985c50cad1ee610981fd042a38da3dbcf071e26081c71247b59e6e080c7b7478d837e205a3c2c1c310011e0e1bb903a8efb256c46a8d11127d1dee15f81d71d011de61e492628ea3506495245e38bc6255444f864312291d3e20f841b28c91cde0da887a8b3b166c2ce887e8e63174c2e686e10cd51c160da887e8a7f0b4429f44d18ba6171420f841b2722134426985910cad1bfe0df81b5101d1b9e1e584108dc3010435d89228d83229c31f88b48d771c8c0e388f2808b1e343d44043808a010a33ad1a701364a8a331c3f90266480a32ec6b91a91149e2c5810d0a4d108608384208c4f075c15e8f128843106c21090d686e30f1c1b8460988024b12258cd4d0c7e1f6c3c684b08c0310046e545e9877249d22efc3bf204e34421b8c2e106e20c92226c6bf0857166c9424427a14216ca020c7270081107620e8e03017639ea20ec0c7016e383a020c72100810cce19980c701a63a5a199ce49019a380218bc0b7017638020c3ce0d018e39e2020c929125e174c2e284270caa0ccc2e6866b0bbe188c2158901120e24d4245863f1bb20c5c31f841d0836008c64c8def1b7a36cc69c80d30082198c22685e91aa2) (ReplayFast.packedGroup 6 0x40c433689510cca33ba456c72d036a22b244dc5d50b9e073c0e6870b0cda199444d90311b3a35840ff8d3a9137226c6cf81ff1ac513661e7810509b24a8a48fcd050072149248cd14928a917ce2f9811f209a4afa1a5c34b068e0ec248bc1cd004208bc3a791f3212d1216242819e8cb3174432c491580ae4202487c5fd249123fe02391d091c700c4026847d00d50ba636482e906a5237e1eb944a80130024002814e91bb03b40bc404380863caa426c3751099234e41c893691a305fc9824209804e0822466c361274d175e2eb931a8a2b157428a48c98046479245bc37b122914062d6850090ff002443f48b38b46494a3ecc39f0fb10a162f88284915f19346b748a18046348a44dc0231a79225e0118c788487008c6934239848608e21c5d32b23890d3e1c5834e912b0ac496f4357a34e0d5a3cac3f70f2921361fb884c911b0f3c4464893878634ba443c0231b2d1f1e1ba87c68a2b15a428a4885804635da3ecc3ad0fb121c693b92bc908b20e415a8845055624dc4428871102a0b34457487190e2209408b93d4910b0f241e682ab126e21de40c883690e30854452484b83a2074c37983f5076120560e78421102a1bcc9e848458556007444b88888f6f1994498421385be4fe20fec7b703fa084c717484391a6007241cc8390e4e071c48f48398e5223ba41bc837038e4b0a405c80b199520561f882d111a5202e0df81b5101520462cd8014900f248c45b88ba8feb073c0e68e811d0e07fc747477785920afc44447198e32215c0e3886a8e3306d40d988f68d17205441c8665108917161bd8d2c8817161c86743038d164a9211ec1d3039a0f341904215837a20a20ddc20318f906ae16f8302822f05fc37984012061007600e81170726073c0e981cd06fe0c8c371841a834b15dc4214117803a0fc41f783f507e61ca408b81a511362564468887711c622cc2cd83bb02f60b7c3bb8952834b1ca400e83f107ea0fcc2ea85cf0b8e1c6432b81a5109621c443e884f056223fa0d2c1b5022f1ca440c801d07e20fbc1fa83f30baa173c2e385d9112a254443588dd115a23244a6817b0b460b7c1df87771291007608b801d019b1ba40664117803a0e6c20840cd839e073406685c51afd03360e781cd28b2085469a401d8e52007420581d103a608f41d8401d88220f2c00e88110e5a06fc44a401d803a10441e583c7019a07340e7841b0c7a173c2e3800b03a6006431686dd0912122c1a88117034a025c26941a5839a191c0d281d706be254c1608f12834b1914320890e822f238c32088de803b03340e781d103a6073400e81a50761007620583cb078e073c0e981cd0836206439186dd06a200740ba8123022e22144088887112a22840d5835f05be212c19c8ce11125045e0e781cd03761904466811711bd06ee0e781cd11a2238c08bc1d706be1eda00ec00b003a045c0dd88c1100d06ee408889503761fd2481c6dd06a123a63db8e3f04023cda199cee51dde0be476b40cd816640c41e5800b0032025c0e781cd019a23a41998e971e323d0406780b71efa3af448182031f15240e005848b25c523a62ea85c70cad239e1018e94819b02cc81883cb0016006404b85d50b8e195c06681cf039a3a140fe8e8c847b002c009801902fa025c11e48d383a2074c1e4944524e20ec2460c8c11ca2058470a48c182c6057c771415782ae056c0af8ed282af38540ab8e1e90331cb440c438d8fb61f7c3ad873d27320e34202486187363fa240cc8190ffa07044774825923224d442b48198e421cb440c893d0e4e173c2e381cf0016004c0e6882509de01ac31688291fda0b6c47788e71e2d209647781b312560b2446089250772209443e89172486353480988d2904b0ee41f0927f0ee21f5448148198e4e24ac390872d127a251441287df0e7a24bc1dc81b310c2206441c884507c249fa430d18310c1209647483b91286209441c4943a306250a474c8bb11f24f2c47449458b0a433c49789438366218249fc58524ad24f639681bd11dd24de2ea85c71fda0f4c32a944491ff19943208f9091cf0b0c44bc2cf112d234e46988ff11ce0f6c2024935837a202a18bc317034e21dc41fc64110950c5e41f86411021061e18b8186925f1cb447748b786c622da481cd4d120520966a6882492533bd479448ff91fe0d74473492386be0da446b49198366069c40f49158276451a488c5ab27bd242e9e882a8901313bc8c144d98016006404b84d90135201e4038641101109e61fb8229054a05f41e983b105ce0ba413c8089011e0082483c4ed139124062768acc91e7003c002809891db0b841b983248a9f12bc2a7850a91cb0ff488948e184621922300c5af0c01236e1fe88c6855b0ab485a48d58796162491388d51fd11eee800932b0f751406280813f0a7521fe00b801110fd2356a3788b51a1509e6114829f205e09e413348cf870205c2463c5a9222600340cf48c58b4e02c2318c60d0c6233fc30686310cd617ac31886550b9a1c8c39082d9052a46c47f68a26917301940318020916b01d4019800c916340041c9818e91573414a1a84d2914f014c22d48a38c62185c2ee4511a15a144435e400d801a400a038c00d00e1227e0069370913300349074891801a4b62446c00d1e7d21fe006943a90f700346e746ad801a1ab243ac00d25d121be006942090d3))) (q (q (ReplayFast.packedGroup 6 0x44ac82692a9001646c23ccc4130832105c3cc44ad8afe12b23ccc57b003f12bc00f850a8e1f125c00c433186622062256c419082a1e62205c099002610ec2904335819215ba198c33103821ffa198c927105e1c8449982cf0b5219c4256840b07c2241446c8727125a0ee4419876f1fea1d74661891d258a04d496387f107fa027c050891b11524ffc33288c30e1e0a041c08331066a3bea419c405037a0d7441591a7118520be0d98862905b116422d85bf000a1102414c05720e51fc69638135089e13ec3f848278c360caa410c3d31fd602247f4808f0bb9207e00291f48a13104c20c8d110d46142240dc4f12305203688e87f18a721b3c19544ad895a249a2a8c5510a15102e493840b09de206448284ad895a1c9c49647bf8b120f4c7f5800b1fd112b61dc857f0959102e40f8863103e1efc3f8840b10f2460c42047f1837a20623dfc819037a1efc3f8918310351fc62c1881f219e20323dfc7bf0fe21edc41d88190b4a0ee441484ad8826105c273863f095a35323f8c81f0fe2460c431481b903e218a3f8c72110320ee440f880d108e20cc2d488210fe2490c40d880b1986209ca0d883a9043070440c4809856e42d23dfc81f0b0215fc2be8909105e202443347998f7e1e6429747fb8ff623d43b188209053202c41348258b1216e240fc72d036623c240cc72d11e1205639188f09017161483248078fca4c0a3fcc63f1b1d1fd65b680a315991f1e0e681a28f8712dc884908a8f7f105c20c876a8f771a3c3e192a48f6b16a418b819e894b05f4252856e8f2b0f5c66b478d801247b23c5c71b15691e163c28e5104023c823c2c1ff0416389a3bec03922f91dde1e9818e8e3315f41af92728d9708a415446ad873a40d22a1c7bf0f823fd43ea85428017002c45a46a9801622e2336c00b1145177600588da8bb3002c4634279801609e22ebc00b0f75175600588d4883f002c20f400d80160032038c00b00e1173e005889e8b9b002c44c44d980162242203c00b11190fee00586ac86af002c43740ff801603fa1a8c00b0d510c5e005885e857b002c42a42658016214211ec00b10990856005884883a7002c41e41d1801620d20e7c00b06ad0736005882c836f002c3e341af80161b2a08bc00b0f290336005878c8153002c3c5409980161e12010c00b0ef9007600587b48033002c2ee40138042002e0e680130016073c0548019003a026403388028133211400e80cd080d007600c801d01320c5c3fc82148133073c04c81170baa173c0e9835107ee0fec336401d815202642ea85cf003a1c8c40a866c8133045c00c80a9039e002c0e8801303a606bc15083510132085418b884300ce175a0d7c0a9039e073420d86e30032513c40c81b70132085411e831707f206ba11ec0a9039e073420d86e3289e206400c801d07e6234c86a421581523db20dbc0a9039e073420d86e3289e206400c83f107fa06ba08bc0a9039e073436e841a813302a442284d9046e007200cc019057a02a438c81171eda02641c98019080602a40e781cd0e32106c0e9823c822f026400c83cd0429026641c80190bb2100c08b40198152073c0e687190836074c00c8099036e0e4c1e983cf11121ddc45d81d71e2608f64818806836f02a40e781cd0e32106c00c8099107223ec0db88890eee17542e680a9039e073420d81d311f21b8c32083231ee23c647c982f9117506de00c8099107202a40e6871903a208f4a22826504cd026605488d30039006638c87f5015200641e4872d24c6202a00cc01900161c643fa81b7013202a40e681d110ee3fc441b8825098a1334867426584ca206408b41b7815207340e881b704ce0f3443b47f58152002c00c801d1112025c40f82bf01061fd238cc3810e31136615e82b51149085626c82148e33033438c87f9908a101e15e82c111f1033605480cd080d1c66374871911761b9441480a9039e073478b87f902d220fc17e86df06f63c147788f1f066a235a41fc0a9039e073478e8f4504063e3a203c0a9080e210a414c0a9039e07340b588028e3302a40e781cd0e32200e3748f168e3305a441c88190e311ff62a9819e8e33100c397912b0e310af615e88448ff302a40e781cd1daa3b641018edc840b08141088e20862f0c5c46b83670ff11fde366871a8b8f0fac80541af835e171a3dbc589223d1a2ea279337064d06de05481d1039a450c00e41b1a08a06c47b282011ce906c610d82031c7106be0db886b0b8e06c40d788028ceb01b455a45d990324ac410a4283844e0a0a0dbc1b1036d171e42b81b111ed0dbe3208ffc847b041411e431786c60dbc3fb41938aee493468840a9924a02a441c892a81530c5c0548839032606f441483d3022e06f441481c110324ac43fe41178e5e045c38c431781520b6a0c9c8ef015310342048317206215840c9884b015200646e5884f10fa103c44d4317832602a4204840f02fe213c44d872310f9064e05488390baa171c1688657032605fc41f8dd8832720e42e385d505a2195c20481cf2062103c33a8641111d02a605484091072171c2ea82d10cae064c0098019062e212c05581cf03a2242a18bc17d062e3762054c193081217542e785c70bb202a445681b512461c942ea85cf0cda028c0d387b7206205f43458cec8f6f1edc6774923814617642e385d50326173c0548cf11096) (ReplayFast.packedGroup 6 0x20144498805109e06d4446484f855e2014122877985561de2402c24505922fc23dec3fd04520f4c44d8485108a073415e93352001121609580f909090cee19d87e68b7b0b449314245848a3132253c5850b6a13bc19a4245848a1cb41578245094e2fc40de87bd0b7a16a41fe9001033e029415e93e7147d1ef60de8c4b147e16f42d483fd200202940cf82bd24860ee4958882102061ef48548081184e2e745e38b211a9a0d741c64543872649da0fcc1f92199129e2538bf1037a28fa287c6a10a1d129e4278245055e162442e82d717e20ee442981b3100a02c42538ac9219e2c8462584db0c823e443468ffd098a150c2be92bd18b9201643990cf09b6201444c8b75255a30da44cc4db0f7a22649568b689133214c1dc8b63187219942a1868c900b2bc45968b2f100a2c6a42ed2b10b123fb400e8777010222640d9885d0b5204c404f84a705b23e1244ccb5118062e2c6028be50cca504a427c721048b31240df8245147d210e0858170848b228c44e8403036a0914157884328ba15dc56e889309da178c5344843855e2274201824510ee0f2c1f8889309e62264427941510863caa451c7231139227e422855d01f2468244ec89d1891214e1f08852913b071c5f8489b87a6390a44cc38325464044082938691270e0c81d424597e20914624487987821f1688887c4848b06fc51f81b510f20912448c41720a521be43782ec848b0abc64f889114fa29a456983c3044e21cc82991a701022a3468887db0eb6075c1224891855e223e1e582d524c521e643c888d94fa3fb455e872315be2b7443ec4e50c7e204243cc2af1fda21f464f872310f22d8c61b8c2f18722e4c444c4d1207a344243ec6a525460414424c089109121e62538b691896313c1f5883e8a830b442a048778b26414c9f391a9011603e415e884484af4eb426b424f849e095c1d8487394fa2af49568a6890df172c2e8886d8cde1c6a42bc10502e11ef631f864116351a96081808f28ed0abe15789c4808b1a943de80449043162441045bd83662b22157c1c1055d011602285bc8007011400142af938a215c157486b87e20f24114913720750abe0dc8a3e8497089c157824a90cf19941c3c63f09ce0aec806868d07120e1c8024863855e089c449485f8b0a13bc934485790ae06b4564485d95be2b7455e8a7d0afe4f1a42cc48d0c3635f2399d2150e6642a240cc3cf1031215e42585d517e1215617381cc90a70f745bb4851839a4df219bc2df066d212e4258c48909f1394613484da0a60764080808b062e2112425c1c31389210e59081d7173921061708ca6907f166c950483d85c24b9a41dd28903e601548cf4839a6fa004a417c0b11f2920ae1fe88e5033e04ac0e648198b12489c7f480330f6b0fe43da807522252056954800b2099201633282b88fff039402a814e8ff71a84375479983be486448f479785a21e461bf90c485730ee415c900c8f0f186c3c34045808a06fc40c4787a0b6427c384c053098d171e36786c70031154632887088a5f04d448844af87e616b425785ba8a1704dc20b441980a64a2c9fb4417811602440094415831a0e4c962441386ba177a198c6a902ed071611385c6808b105441583311032071448e81c30ffe166c0da841919c24b141c9818d038e15dc209841711ea210c45e92a3234e0204285804511d5142e27288ea883315dc2098417038e216464f88671086214c8d392a310ba020429741c5838a1ca449641c58832206447881c50ffd10663c38331103220ac20a891d0b361e4407681070aa2106467088f08833104c20c88670ae6142c3c987a7107216ca2a8c791020e03b42cd86ef02f6154448d4791a55224b23c3c1c7103114262d685bb07e6413495484af8016067a198c4151266205419881c7036607044a0886d0c122012256c135020a233a20ac82b10322104482883b108210540aa84e5255203b482680810f32071c39487fa882b20fc1988921095a105442689050b3251dc0408413082e14ba256c415109a104c20b80ed020e041425784ad010220642cc8509121214be27280448a1320642cc884d0826106428587930f4e14242d984e5117d12be40c8107020a12bc076884d0a5e071c47a452f8b32104c20c850b0f261e9c27285b2895b04140838415095a12be4848843117d12b60828107066212b44258938895b1dfc2a981070b32139425681b50b3220bc43344ad86620fcc0cf8123095a13cc6e244158662104c20c84151226253c27285990aea12bc07681071276142c3cc87910102021c3cb889d0a5e0f4c09181c7036a063c47e883d10f112be198894f095e51dc0e388fc895f0cc44a785750b3213942098419082a105c04084af0f0e1e5c2978123038e06d447e883310f1213619885770afe2432425c8431195212615e8832908320ec4208819036a212464f8819108e071c42c4847820e06349f388469093246c49691a71086230a423d2bd072a022c8f782bd00260e4c978819a908b0ff40e6819a908715f428448418e5220fa2a8c4130832105c2b98550907f0cc449081c711e120ee41d87fe808b01142d9483d87e61ff2022c045095d20ee0e18818907313b443944ad8dda12b241bc021227d175e1e583f30bad20d618b8c7690670fcc3fe91a8905f15cc209841928ee03b4285915d0b65206619889208fe3)) (q (ReplayFast.packedGroup 6 0x1ca432d4b8b99862ed220fc599189d06de0db83af083d2d6e5c48b5a8f371e6c05c4b8989ca070c5c481c70e4626ba5c4d0f903862e244e681c7037e166c4d789670a12151c4e54b898cb226225c2c64318192dde2128fb896eb0b040eb8f1896d3075c9f44b67857e0c4a5b1ca6d0c8a2b9a5afc3f72185107e1ba841e96b7070c4de4979836a070c4bc4b518386264a2a8c55100251e3e2d890e0896715d43cf878f096525860df8960968b06d44b84b3f836a261252ec64314b92cbe2718a42965b07ac7434b21810e50da58dc59b15a12c5e573928d14d92c1e31f864314dd25ce31f8643160d0216042808713ed251e1e9894692ab13ac4b949418e9e25023c6c1690f1903de01380f68d0f1a1c4aa49038636240a42bc37d10ad0a0e158828290230f7c4084ad3891650b22f3c0470f5908262f382088a2b159c28a43aba07608a41f882d107560f2456945118bf2144211cc6ed04710e361db838c883f0f3420f41cf82fa073a581c3dd07c20f7c5424af98c7e42e2078c0f117112bc6054819e855b0edc1564adf879e043c0c44add8cca2fd234ecbe9058e2c2224dd1a50d6e006206bc49b01ad10b634e842c8d9f114431486ce917f1a6c45f46cf8d9e18824a3c191012a251a05fceb9017e391213cc2d10a7e07bc13c4ad3910a099a216c6f308592af62a990ba9537083479d4a8d845601fa544c031005a148253ec049009a496253ac4e5172129a6261826a947f39147b6820b1e79279e7b68f81041a3cf2492c9251f0d1e1679582018f0a393c1008f4a8f0b085ca3144b58f0a12d410b820b1e191e163c28f4c937f3cac4df8219138b07fc7ad49bf9f3a080c7a549b39f3607fc7ac4991a40e14da4b9c2cd0c4a3dea26bc5530abe135a4b5c5bf238515a62b4869c92c71bac4afc5c30b9618b24adc229267601ac017930c92b34bac29b4957a1a625547ea867f1fb1255633d86851fad254e0c0907692a348c413547cb8f96437c29e494f9326028c4bd494d9bee37fa25ac7851c690abe1f883c9096a14fc157903f203243f439b42af87e208a49ac84b500220aba13ac2751c6925260268538928f099c4a19248928b12444868d9304d1250e13685f704cd051e0f78147228d1a762b3869d07612506009880500fd0d861158360927b2edc5d98425176124ee2768bf4925724ac5544939891a00c42494937879a407249ac61b0c1e124a499c4fb0a6e015c227481187c20f6c551459189da20421fdc59107f524c627d92d6925f15e42b98a3c925b064c5fb492b81462d32493c53b0a6e04e48b749259db6141c7ba480d826a16b440644e989d213b460b455183024d121eac3d50d5e154234fc69f011a004a491c6bd0dd5247609c812f1239248603e849c923f18fc15d868c923b201482648f98d9e23e248dcf69225222da329c6531a31244e2aa91f68ca749ac95c464d8ca6193400c469f8d3e004a12bd25d04ad24368be93ad0921242e16482b516b1242627684e51855241636b86df0649240e011931491fb0f841f58b3e8ca3022432848fb8c5218ac00c48f98d8e1b5c3bc47c787fa1f1a27fc4ff0a751cd639a856e91ef0efc3804873a5aa22ba34fc74f2315194604780a88b8f237c328864b0b8e1a7c00c47798ef2237a08ec87322be047234fc4ff0d3d234e09c88d2900b022440248f5827214e4026816e91e3139461648ef97d62f8c6888b8491d70e7c995874e91b716b41fe9001033e04fc0e648d989ca2f82444c7d51a222fba32cc6591112235e0df88b9836a2792444c65921f2222444988b891ab004c97786df1185234e09780129197022413348c7825e03e40b84889917219640e181b5111222f44b98fed036a070c4bc85b10e461ca44c2898310fa438245ed329117922fe3a783b0911306d40e1865912f622e439488b9193e1c8c0da8fed0cb222fc5618a7715822b145448889157522fe32c88b90e4622fa461c0130d524aca45fc1b5159e06d453c8acd10fa2b4245ec1051e724a8c04480130272233a45cc1b5038e196455445f38be609ba32cc17f0b5a4b3432c83d31fda22e41fe82292002067c05288150152023c99481890eee00e42ac826f076248bc90f48b9838622e445e8ce10e46273245ec1c3117219642cd85ad07e6067c09f932b0b7633842848fed07a605fc4e588bd26521d3c93b877f28ee15641d8830b21b618f44c9910f002a272245ecce11fda22f44cd89a110fa264245ecce1132616b42eb8ce11fda22f44df887d13a122f66708d110fa63fd445dc4d113910d86044807f0aae1dda0d5c361035522e68748659115a226c96386090b621b7c97e93f701f2004c03a904d0e5d22d61af8bb4915b226c96381350a7a140488e80530aaa004c03a87769153014c00946598cb20ff496288a5837e228e0e189668cb3196444ec1bf1133071c5114659a59a33842dd8723014206fc0e1896312be25bc0f582b50b3625ac68f8665200d0c3e187921f11be170c32c488d8b46139c00a48738022001408e460b805a182a070c01701c2484242ec2450e52214e44e87270489213e277842f091d143e28788de8fff1ffc14f4805811e004a3bcc6510c960062122cc4d048a1cb440242afa07e0bb2122c245055e0b3415f8b2c855f091415782cd18cd0abe4278805048a0abc3bc81b5037e279a427cc49055e) (ReplayFast.packedGroup 6 0x6224c2c1b50e46070c4c290a70e523554526898113bf16642768427260d195e2e185bf0da918d631a865692df15dc522484b909600540da8ac89097285c4d1801512de06d432c89df0e4606fc42549df8cb22e242ba82a7254602043918b5115ce2bac58392469097277c4f689eb07d6212a5a8d2ad14da21f4538496f836a285c4d1801516a219643918baf14ca2b143948ac312de2b025d7d1a7173b06fc4f24ad995b22b425a8ca17134600545ad87290b62196486a8b5121c22e7482980810f892e760e189708f8b089c15887c501712d460e1898295b319945664a17838e285a526c5770ae62b6250bc015142706d455449f18c820f0c61b49a58cca07124d1c015036a29e24b0d0110ab204140be837d078e0fbc1708801049e472a437c0fb02ed0b164f782c5141904562138cc2802b071c00a811516762d340df8989140d045600a8b5081c32c045cb928d175d00564b080e1022a071c00a8b87079249bc895812b080216bc99591b10de605fc5ce9353076222fc43749a182fe226c1e984850ce24cac9aa88eb117e06241d8871b229a487a00ac115174a258432c80e1038e04545c38729048a16641c189a30b6226845d080150c7a26944f881bf142e21f450949f187e60e449ee8093011a0af44dac99b02e9269626887eb0f3e26d24d1c0e112c2071c08a8b87079216c47f689a3014202c4279838324c60aac5d289a1174219942688fa10fd21d7c39d8281041a1a3a4d1c6a506c20af48cf496181c2258408a888f037e28524b0c11503cf071c5c340e181c204540e38723170d038608a81c7170e03844b08fed0e52079a4d0c4ed174103860e38115170e1ca408a8961022a079c0e38b870796321c829859303b2038404591a9106a27c41bc883b05aa1ba415a8f16906b20d44cdd317233d079e0e1899b1346269443e89a081c3339401183cb07e605fc829859303b249dc8d481e7255e15742e080e1237d27c60e38115170e0b544db89609383106c8e98e52936f0fcc373496183862582436c787236a1c6a08ac1150e4621b2409c9f710262912436c86d022a071c2d7840124fa06fc511486d90da1c8c08a4965837e1d8249ac1bf147921b608a85af080205fc8d8912b26562e749f0886d029e46e41e790d090db2d6c0e890d090970ac44f8422d926a1b5208ac84b038e06fc4b28989148e262439489b7022a290c519887d14890456670822d0e52217408a886d0fd61e7c3b089b4822b0df41f9810d0d7232ac3398d45022a4cac03549b787e60b5481c49b58b3229342d9498986fa40448d38105254605b42a98967a7064d0a4b2ca23020a34a42a983cf070205b493e839d2701212e0df81c712ca1ca442549659096070c4b289b70b2a4cc431e85911369212e87381c31096259c4c489bd139621f44e449899fda272c4c489c912df19042c8484b878e16c44b789dd0aee276c27689c11096300e2cc85b2938313b43d387a90faa1cec05c898f1fda2704601891e9097212c643ca5116b52cbe2688a4294a3164c8d484af031d08d62b58234935702e44d549a38386268a4ffc1c3133927c62cd86650c864a7a4a6cb2f146521b62688bcb198629423b4c22b23151d862768a428d8b4d4c8764601a25604ac8d886090b5e1bcc0bf8593108e18042e8c07d0ade140c2e585d10d8a21b2331c9ff198627c2116c3cd070205fc1fc82e10cc64b9411680cc82db04149518d29011e02242a982bd033a4eac0b643019dbe0bdc17d8f19255e3e4a11dc2df07761dc411d87610601102e2c5840a8443253410382211d1508ee376876f0ee21da43ea823a860b344435180f506090bd689a85bf20910bc61df86ed05e9091e09693c28473089c32086ed048e0bc411c8c8685e7246429d42478dda4a4c179936d048d1c3e269909108721c3a654c40f1e4932961ca80ea994739540af8ee499433284651821903fe3d92651cf33041a3c42650cfad1e4a080c7a84c9d993a328410682231c7132867b2820b1ce932767d68e55041e3d4264dd1411cc1326601d8440991b01540ba4c8b85ce03f49334195832a3aba644c37b0fa1321e158921c8c9f193c62a4c8583d62daa640cb7d03d62f62327c66516d508c6118904287f705d484f86ea876f193c1fd42ad876e0ab241ec37307f220f2406c80d258d31f61fc92e698f30dcc6254c759fde01023bac3e10ee931c609a817498cf0da42ef4c5d86c62a72627c57f246931361b1923498970b849c544df89be4bb207dc0fb0212004a3ddc66505761eea4bdc967034e25ea624c0a3252930e681e8d1e8f7f330c7fb83e485730ae439689c683b7076c00942b9937a26bc4e38c49139243fc15c87bf07fa264a15cc72109ce300c15c8c388f7f16a4889819f0f7e4372624c9c7139226bc4de8c3913120ee46a687db0e761d6c31f82cf09ce1a44043934904320e3261cc72713950ab6156928e986f19943a842ad99ba0ab2578c5ad15e130be2bf863f10ce02dc92345238b06148a613c397045e381260bd40d00d130166028458982735ac1544c05914e30124d8c965136203d44cc4c058c2e44a41514c038cca273257cc57f15f12fa651d89f50c8228e25f2c081178f190405c8bb7a2220b025d8c903045e004a5cec5af0802496c8d84b99845e2d7a5c9c74f1acd0c4e1d2839706490b0616083129723))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36045768f7881c3107c1878485022a141442e859b0ae6038421589090b66064c3d284c59fea330c5e6442b8ce204cc1bd842b0aa6040c9f9818a81c304542cd81090b6229d42d987a70f521f5439d84c507960e0c9319415055613cc32d80e10c8e3cac34882191f3d131608481c7171e23bc9468af6890b045420f81090135107e08a859307ae107c96392c527c20e4c0c78417008e014c09a8484883f107c08a83d7038e223c1eb8015098a19a22a3c59b1259131607683d727ce164c8cd8fe901160e4c15e819b25e24c8220fc11527ce0c3c954904d01f2022c20b82bd083e2174963804700a612169458c70883f166c27c81c7255203b482683d70ae61ca457682d7127616cc3d387930a1a1a8446f84c51ef10f5e9f383d70256214415e43d787fa21140cf80f9090a1574652430f822a151c0e3830f19c24b1c2828bed162a2d643ca92ad18210c3e2a3811510ba16641eb8015083e23c4187441f838e1aba1ebc599021223c404d841f061f064c62d409b87fa05fc37892a925a2413413283d7013608bc18783b08a8f04542c98547258e04d4962850527c20e4c0c784198832105a2a3c59310ba13e40e38547002a1abc5fc8c5b23521bfe07686fe8d5f1ca45fc454790ee2fe2215c6710266227a20fc10917490ba61bb880f06a904560df8a3d037e0ba449a81bf022a071c20f80150856288c6708a3514aa13942cd86ae8857071c08a8599144628cc39489f7148a25342a3441f8a0a107c0e38115144620fc394894d085520fe0848a1490270d743ba479f9fea15e2357cce103261ca45294115925e06fc08a8a3c8bc713b42f14115822a0ba638e87230c1209142cc810906de0ba44b281928857064c5224115822a338421586638e520912215c1150b321ca44094115822a214c28292cd0cc50dbe0e38a1085d3071c515411586de166c4b285b3022a1e943d38671259204cc1fc8ff50faa154c21586bf0d5e15e41bd82e88d5f071c62589f2885710ac51142e985d20d541a9902503e20e5447080190d5e4be23a1cd1f18ad19a65fb870517e10a0e521828313ed198e5118015058b0ed45a58a47058a15e495b87ec8af32cbc50342c585660b121b8c2df06be0ce211ec1c3036a25f2084c23d021215e42bb83711aaa198c0e1872912d9198e11e90e886e308f408485730aee43a439481c313a508f67a381090ae240444974109847a43a411e81b505de042415391a70cc61e7c1b886691346212c2cc87430f4e1e6c2d947438eae071c558886314c519a68d392a327265134082838111da19a43a14663a34e4a8c808855307020bbc00a83fd0cc640023cfc1c7154d1d0e0a9817086e30424153823d110104261c0823d05de278400a8f4706e21adc8d885cf02120c9c017886e86e308f417789e1002a0ff49628cbf06de214c1c0837119861b0c3f38739126a3474091819b014a029c3a141158b3204541b8479b838e23622c8c19f196632d21b8c1c728550b8e17186a886df06fc0e38a2c86770cec661423d8e460bbc1b789850b220f1c3cf8c8710ba1ca411e81c30f3508f61bf817f07e20f1c17090fd047a21fc1b8479b920e1e6c20f85b30f4a1e9c7fa87d5186e330c4d589ac8f37276c4ee898f0f36300a3cfc36f114916461b790f887cf2ec49a5436f85de0df42c8836f07e60054962903910821c8c1f381052022469ca3b85532686198e893886e87cf1be4122866307ce06fc52143e78df2091405c87dd0f3e16641f346638b32198c3f5879f07cf25942d9436f8b2206d417788d7020a469ca3b80810e460dbc4d18b5115821f14532436f91ae1c8c8d3810528ee40442a985550b221be41be83c7036a0fc486288ed10ae4e041558177119e0e9489389190552198441f890106de2ba45e58b170b360f9c8f3436f87860dba41fca7114c229b453283e7107d16461be8cd9020a40448d394770aa6259c66c91a7036a0a9c5618a6f2022154c2aa810528ee0df41e382ef09ca1c8c5758ae70b362c1c163859113460fc4476885727022a840bb88cf074a0f9c89389192782411a66cc729037e291266bc1bf13f9198e0df866299ab14ac42b4c4b945602e45144b17962e2b02476c105079e05f417083f7195a23b242bc381020a51dc8d39393289a312c0a988568cd30e048d286cd22ca19a4333821509364dec375481392ca204c5214b218aee15e44fe49e39642278c5324cd3a29244b4309849299a30b8499c8b9901f5332e02793729733060c5cc4cc7a546469ca26939302a5331616d935890df0294053886e997f0b84099837326724b24052874381f605c2104d001045e438a07bc2090e8603da5d9cbed19862eca65ec49711f532ee8a4930b0c3a14f21dbc5bf0b820eda65ccfe70cd5101e2c9865f080d20e614681ef10712ec60118322883f166c20f4371878e0ff40bf82e1250e0dc4191939717611ffe3ff83b0996f41c48ab40bf88da3f0205ec0bd017e514a65ac19b033e441c93d4cb3a4f600dc55e4cada1fa08f25c4c3fd26ba066a4a3c229128d17b62f6894a8d6f1adc35586d7171130de4c38cc3131d2ebe77f852d1f7d2b2682c8ac905451a167c186850cf619fc7ed46859fc21a147ee47ff874a1ffa5c4c2150e352b2614f903f2032185c3ec4a4d80ae21b250bc22f2315261642589a3002a2614a1149ed81fe) (ReplayFast.packedGroup 6 0x71c391873f0cb20264873473f8e461da439f90e68ed31c8c4298599284602647f6906311b213440c9871d098d1cfe20085af05de1bcc04c87bd13411c560da8aae8db30b3c1618b28889b2d6c32c809887bf0f7c22646b581320424358c1b512e91abe04c8b448cd3026433481b512e226043e292ad0102414c4bc4669836a260a0a5c049029513b627684e515810cde1af833683174464916818a8b870f4c0be8259049e07940c485c328e903c64d880ef01e1066e22d922500a6066a079c2bd033903be07780f31449198e4f981d7142118ee09691a0878b04244ce41798faa1d141e28d8f02f218f404091de835f18ec0d7463995022a0c57c8a768c6b2b745fc462795ba2d32300c3b505664a0a209ca9708262b1a2f1c63f06ba48d20f3c2df03cd0cee361833a8b9f0dcc42043bd86e63342182c3bd0609162e2be92728a9f153c85b443b876a10ea203cd55080d15ce1e58c86849f008c12744e98796294225fc9a3167910d60468768855f0b4415742eb897e1f0a04cc1b501310a6635490090025026604c82eb0532327c5ce43918faa10d214cc1b505320e4404c81b5158d0e460da8099159a0e4404c82eb0ae61c8c58d85e2872313a41c8457581da46f22a7c1b528c115367cb8fa90a0e3b8a176c2ed0fe5152e91691d302ed151e0288cd28a1b0e0c0ba44e98e520baa26ec1b5154d13460da8aaa898f06d455844858c8a2e1200fcaab003e2a920d2c10709f6069489f401f8aea137421284850f4e16cc2a6854b003d12163c487930a9d11361ee8a8288770f6c97d443595f6344458f43d989861482175c1b5038e0baa1c8c099159d0d5e5498c6715b50d2656c8a78865b04b464542f595222a4c26889a285d7026455442998132299a11ac3690c4d03861bd941707ee091c00940b986023dc204cc0b90e4602e420085af01c20264438889c813302e40708099020e173c95e80370721026607080b90a5e08d448485b109e60bd405380e1014a0264084835707b202e4200886d065a0a6403286a9057a0b6c8f78c8b05d60e9497b8e070692085421a85248533029c052809908021bcc0bf817725964cbc21b84350532004c9e98214865b029c07080a5013202e419685cf00620e4629283498dae074c38d432d814e0384052809902ee1ba4a198a2085eb46c405c423581721c8c07080b90b5e100417a852f04690bd695e83d724ed08d617a80b9046a04241ab83d922561004379817f069249b217ac0b9046a1e1c1ab810907b202e420085af0de603842d8912b0b1605fc098812b06920cb487e83b10aca08bc04c82bd0876149436c937527ba133c0159406846b0d5c05c80e1021216c41c8871b07b21004379817f05ea453411a83bb098e4f8493782ec877704cc9d74235876208d431c93dc872302e438d80e103a6107c2e743578e3a02e2196c58b0ade126420540b981720cb46708662865b038405c8853082a2272162c12306e10a0e16f835d06710696083858f2236148435a9456817303842d880b90ec6327c39740b9837e290c0d2889d0e520384523838312120b1450d81330ce24b240ba855d0aa6028402d8283017227d466b886713dd02e616380b90e7e036c0428a32858b291c41f8cc30fca1f5405c89f52796335a05cc7d501722912141c175151203f20d2c0e1108e06fc0d24209858e26920d2c89907061ca407081a5021216c41ab8209143604cc33892c901fa157c88393dd0c7a291c4b789f707762914381879f0fa5082600a8a0f026603f20d2c1bf01c216c441f8209140e0b141f9872907060e44523835719861f943f487d50ebe0a0c800855d034a467c35082bd22a6059419641a5834a2c8447b89fc834b0694522428381420a0a196c58b0b6240042ae851f09d210e49ee863523150b1619682c514450826070832d0a5616c4226838306ae03f4242820881fb211407e8170890b0ff4098812b18ee0734800855d090908262d880e1089a0e0c1ab83fd107e0cb4084817502560af40e6822f142e40042ae84e9041210345c444e982125144672842f098613a4795850d05f23b0405d8e4e8a1b39a405d8ecc86af001c002810b087613641ab84f500564662226c0e10b621ac42264485a0ba01aa104c3fd02fe04ac15e81cd0d2e0822226c0e1065a14ac20f844d090a211407e84fd22a512161fe812b18ee07348a9855d20011136070841f089a211407e816e889b038420f83fd065a04c409582bd039a08bc662441f821610ec29241e786be1c5208ac3b51025038607081150e46107a08ac11501c2182442e8599061e1fc4391890903ce064c28641e781c21c8c08481e6861f0f5c30040e1822a0c3c070888f083f071c5f7430f81c204541eb830f09ca3092187c0e1022a0f5c282885d0212026c61a8c47061e2e6c1df842b0b62071c20f8bc519861f943ea8703279630ca20fc3d716322f8c1e5941516d10c3e07081150212311404dc3d70135038608a830f083e0384242844d10ba045496392c5072637cc2aa92cd19c223f400a859b223a1afc38887e50faa3444286c1c717ed113648480150b3615cc2d981930f4a3fd46618bcd0ce204cc1fc92c906f6154c3628df30efe0e542a3844d06a5121608a841f0f2a4b1c42e92a901da4134070830f0e521e6c27c859b0ae616c42d987a70f26143435088df23fa)) (q (ReplayFast.packedGroup 6 0x2d7414c86eb045602248fc85f328ed065e00a8197193e2fca0cbc0150146168403883bf058a042c3918383040234443e987471fea0f940cb8bd91a3e2f520cbc3ef10020aac0cb4201802a08046314197802a0fa40bd86ed0fa61f7c3a38ff50eba065c091834f0eda089c5988d1f16690b1603885a1077e042c3918fed058a005462f8c63283a30c2162c3e90146168427c8d110fa61d1c0cb81230dfe0e0c0b842af802a314a104c015280101c61048b6f00e208241ef82af0b3e06cc5738665003f007c38942af80e20824157872118b50abe00a81b315c508261048727047b00545b542098e4e005403882090b3e06cc570801f1a3d082600a807103661c7457241c383ae2c12038c1c30e5a00540e1823d1fda01c42cf872918d22b8c5bd8b330146082211ec1c30e5a00540e18c9f00e2167c3778729187a31a45718b7b18c215ec33282bb09ce05ec1f680a309f24a943dd90470fca1fa43b587410ebe128c06d820f0501080600a8c5f04122c9a0e1c0710386071e7f68aed05ae1c2c05780b10c4e24ac75f41c380e2070c3938bf6838700542cf86ef155a30245f38b53180e05ec1f687632552070c15d84e717f603b43f287eb24a213e42bd87930f3a18f4250850e838700549538c06837f31642758c18836b02bc05886351d7d064e00a8c54821700545f94071802a01c43948c530e4a316a038c01517e62fdc38f8bf8802b071c00a401f8fda1cf43004015837e00544518015003e0bd4038810a8213015429f4071838601c47f68109133a01c48298081079607647f681b5120e1be42b982450326080411e82af0ed204044228123178e0dc45e542af978e274211ec3cb03b23fb44c587690202261c162884484030cc44ed8bc7131d01c603883c50f2e2672038c1b50b6213cc48386f90ae609141e5938907e205f4177819300e2505479589c30b1e0e3c2eb8c271c0a37cc9c98561233e0ec46c28341068e0802038c57307964e241f8817d066208a481d82d1248a1ba415780a7196e01c424989d112aa26ea0dac1c30f1e08f40da8fed20a62f94357423d8d6a1e5c35841b58f1e25e437c844d048a443c0da93cb03261f4c11e8ff5071e330c0408bc70d5e40ec1bc89a685eb042c00f801505e9084e1af821285eb070c17a8573066e3fb48298081077a264c48386f9048a16642bb842711750ef6198899713b61f144c7433789be264c4e48c2f13790bd60e1878f0df243ec3348fed12f230bc0dac331167d042e0e18015135d02665868bfd10462d3a00ac0990966224c259801f036a22e400a83bd05ea0efc04c83f30df21964122857709a20cdc5068a0914020e0c66182df06be1f9419c87d502461c046a6919f033e05c40ba86a1140a15742a9810b26c64b8a19bc3bd09a222e400a80990df2196412284dd1796330c36187e70ece0cda26ec0990aee1be432c824513be0ef2268c8b90af20ddc04c8c7d074a19c42a9855d25924f849a98133002a0efc17783c90aee1f943ea87010e061a8431e817102ea047c4cd851f275a09ba17ac6f9013219641228761032506d6259801f0df2026432c824520c6226c7f681b50f86005417a80ed0e0a134461286f90132196412284dd0fca1f549e58c4289bb138c6218cc3185e2d0a268c7c3098f04cc1bb86710aa626d43bf42f5909251da0dac4b30e7e02647f684b3003e06d427681b501323fb437c8659048a15dc19882f5158a29dc4ef8ac085eb06d404c906306620bd456d8a7b10fa2b5a17ac5770df2026432c82450b3216cc3d28ff5032606d419882f512c2131c5748cc31795131e0da85770df2026432c82450b3216cc3d28ff50662064c17a92a30f521cec3d387d5134618fc48f82bb0f9e198434886a10c46219412c82630d0912ce00f8a230df2026432c82450b3215dc19890631fda12cc3de84d109ba06d427284c6896702647f690630df219641228a13002a236425944c7832616cc38a87a51fea2a52259c19317dd007e259801f148a131c0e189ca898f166c04c90631fda196461a885d098e1cfc48485b30f4a1f747fa874316fd1f764ef8b6e898f026432c885d1fda418c61a8c0d098e1f0c4ef8b56803f1ca42598a23038626bc95480ed209a020496881b50b36026483180f91fda196404488d910ba007c3e1943d17ea277c5a6401fa87a0cc4553801f0b661e947fa8a9506f60a623e1c7bd013112ce1988c5b0e5212ca3cfc37b026603f642180fc8f370ff418b81f1206e21541ac478985862ce23b4c3cb10991c563de822907a605f438a8a87020a0dcc8e5802316bd1cfe44980988e2b0b4440046b786ba162a2b9cce10ae5138e1988c4689bf0cc44e644b386622fe21dec331148d0dbe1e98805205d0cc639f86f306de0424198817f0b5e100400a912b23621e8494d9017039a19640a783810d6e4a02198c36f0e46071c2d88a270212508c9518089010219644298599054e3fb41e68769186a041438a84c709a2137431f84e30b6612cc1c087a70fba1e2437e84df0d422ad443f833086df071c39f872306de0ef43cd8099038626623cdc73f002a1ef44ff43bd8e7e1c8c1de436f837e0dba1dec1c7036a2a1a0edc3cd06e62e641de82e123964ce40ed42bd886a0af239fc1c7037e1cfa0c9c59903251cfe391873f14451e1e16182cf14d91da60c694228e7f) (ReplayFast.packedGroup 6 0x414c8d4808101da09941af82ff0b16190462f4265802a2f445e58d110c822eda11dc01505561be432d937f03ae4d34654835f1785072600a83bf160a2c9c59a86a30afa0cda04cc0150036007c1e5816d282a026c391872917ae31b416f835f01324fe41eb8ae282db007c449801a8137007c00d83cb0f0620041bb9415013605b40eb81c90b26414c9f3808b2352038407c86dd10720a6479184f50c31072600a86f9231a196c0eb8f2e82db00543c18b228137005400d801f07961e0c400941506ee1ca42158c6915c602642c9905327ce022c8d480e101f21b74448883905323c8c09b8c1f008e18949194099802a2ccc0eb865b26fe3cba00dc16d0216026400a801f01360f5c7fd81c903662b843c38a9d14d60d7421d86410bbe04a43b98ad50d421cec0838d45156e13ac312801a83933fb404dc015003e07243de823b185200549ec809a8477005437c937f077e2cc45828b1d059e0d741ed8c4e839300541df8ffb03662b8454e8abf059e0bd20b6c01f085604aa094c3bf080a17a42a4823a81370b0c3228087071a4a3204cc01518a6042c04c801f025205b404d801503661e1c08a8a9c82db0054094810b0132007c3de816d15c22a74167811482db06cc0854129802a007c132940281330abc38e8192803f007c04c92b116760264396812901324ac400f816d0b3e0724079918315da136c13e82b7108e2e842cf8d1f195e1f943208390856f0fac37c864724a22c049568b9684fb0fac57b8b8d0c8249420e4c0992562007c0e4820183662a2a0e4d2b1170d05b604c87212562007c5d2412981324ac400f87271745026600a801f013212fc1c082a7234e40445bd8b650aa615c40948a7f0ce226240b692f3168e2d4c5798b7d0d8637941dc86450b3e50643884129802a35545b884f90b4206cc5a9872316fa0cc45a381290d86330c3f380db8e7214c204cc01f0132072406d898900e1036e00a872304021ca48d392a3010209f406d82b7185e199455f8c4917850ade00a8ae11796028c3df40db802a4d045728bd918d630fc05183e50e921d2c3ea87410ebe1cec06d427d802a2b8c5eb8c6d18d2028c9e64201802a2e0c5478bad01464a543328ba88393026409582010702469c951816d2022154c2b892f304fa042c0e486a1260234520e4c3b9056e07241808337a64a1c0213ec015054e314a100c01f00e1036e15d84e70c7e353406d86910712083c13e4099803e08043948723098e0264198c96118f1026600a8c9f151e2eb45d38bab175215f461789f10131080600f812b0ce2154c808807082570054a014099a7e22bfa038c015173d007e17780710402490c2ea801f06d21c840798aed066e041c5a78b73022a2d0a00fc20100e21754921852b02560cc404c801f15da0cdc0838c47022a2f121b8cc330c8218fc58c401f81320cc42958071003e080409585d524862bb468893ff0fa62f2c7fa9307179d0266198852b00e2007c100812b0baa460c26d8369066e041c600859f01310da61008071003e13e437f8336869f46540cf8347872637ca19bc5890b5242a42a18fe8866301c410082ef01e5080600a820116d5072600a8c3f03922cd2196c01518810c3e00a8b22860300545e192ad1609080600f86f900e20804201872f002a0f74187926f225646c409180a1056e0ab49ff843b0ede1d743b287ab0d7e1c6c330910d06020e1c62f906316610c0600a8c3120c62c7217ac57f0bc5080600a801f0df201c4162872f193e131c100819319861f943ea93ee840300545ec8bcb04022f42162c0150e462fca156c0151791007e03882ef003e0ab492185d50e4e1c840798b4916ae2e045768114855b00545b5801f80e2007c92185d50e4e1c845fb82b718b604545e640f3a30617542d483d3003a3fac831889b01120ab4008813101e61aa4475805302ea1ba416c8944855b3fb4278412ba25604ac20091b10de616242d4817d24ee372c95e85d0803f0ab4162801507ba4f240c9859f003d0b1600a80710fe2314a156c01518a61ca408542398e0a2aea0cbc015159501c61628197080601c437c82ef05ea041c11c87212152418c5818081284a0b5c1568a851502297c08a864114e60dec0da81770c72196c015830107190ab63909063055a2ba45368115255a2a7c0da8ac0855b1c8483183bf15a2045498387e50fda1cf44048895066206d45304239802a041c20183bf247229fc57082b720c64af453582d70102089c320936f055a0bec67b823885eb0b1453c819700e20b1417a8721065a1802198c331066e2b049568a6c866f4c1c61787e5112a2992198ca71255a2b12196c76f0ee23fd43ea8d1115b64c1c56b42f5802a48e456a8a7f0d4615f415b83690bd106d608390a906f606d2162c1b3032d091e2ef8ada838700540e141c7802a028c5b541b5865a142c0b84197832e1cb45a681970e5a06d40cb8071077e2abc3908ab30b3e071ca0e8aa6836b065c396819700e21c8412382d715da028c0da424797ea3fb483185a105de2fe437c8c2f1a3e40f4477422b8c8218fc5844197802a01c40cb8aad14fe2b8464f872315aa2b94100cd110b3e30e20cbc01500e20efc177819716a6327c3918b7116fa34443e98ff5198633345a386bf10020b5400a880105560fbc1c18247193e0f2c5bc8fed0d4a2d946a886250c46))) (q (q (ReplayFast.packedGroup 6 0x5dc024841709fa0e6c0be85210992165c03f812317ee2ed43618cc3066e1f9c2a280da80ff2fe403f8bcf06ba06cc04c409ba2a614942ae84c30b7101b600d80411fda007c1eb872700861c84036809b04fa05b204dc01b0e42010c393801f00820f5c7f6806d17ee2ed466188890fc901b65fc881100fe2f3c03682cf0f1101b61ae81b3048d0106021801b0b12007c05c86e5022a309c16d8041020e063495e852507264e4c01b90ed26b1010600d80b90dd2162400f8115184e0b6c060818b06b61c9c021872100da026c020827d026d026e00d872100861c9c0f7406d85b6026c03640c1803e14ac2d483fd11ca067c11d881b281e32dc0b38491006e42a204dc09b10220b24060406d8cb601b4608411581720d6c00d872700861c842c4801f10420f4c8318fe901da0454094413790222f2c16785df03662a6208ac1b5008205b40d981150b160b3c56b404190220104262876e8253006c2c483d31fd203b4831801f104202e41ad872700861c845fc881100fe04a42c581b315b504a65e58bd3059e177a05cc01b0e4e010c390852b017204a440d81f10e6606fc11a83b50426054c076827d17962ad40d984eb14c208e409b8a9882a7054c8544213842609f60d98787022908d632d823503921f4c7fa8cc317662f2c49e89731f7108d632d8bdd06622fac5bb8bfe83e3041c95e8153a726054a0dfc01b0252206c05c87270e4216240df818b05b60ada0a9d0a902e251340a941bf97be30446008c0f162a2fb427583bf026f109404384b08253006c2c4801f0172309c39380430e4204dc0f782db02520f840f8806500c608ec0df8661046a0a8c1a382a0846b44b422f85cb0b7e187449141f1803e05dc0ba810301f207c41f0852b037e054c3308cca8253006c39080430e4e02e400f8589184e04dc0f7812900ca08d411dc5a9105508d60d98ad0825314ac00f801b00861c840bb8175020603e411a8131025108d60a981f1839a23920f7cbf9036b2fdc5c5903d039104de0c692bd09b20e4c9c990ed198902e600d872700861c842c4801f10420f4c00e90631fd203b405c81f10096011c0f78811026e06fc33082a3055606d2109c1b3154106fe2cf87130fca1fb43ea873d008234440df81b315ad06fe2cf8c750e25010602081b315cd04de40881bf055604da0dfc2a30cc206fa0f7c01b1fd60204831801f10421c9c021872117f2084c1df81c90fa63fd46618bb3179624f427384b08393072447741bf837e07ba0f8c01b003a05d402a8feb03e2096425a42139776084c55841f18036007402780ca83df01fc0f78bcb0d6e31920f7c3b5059e40340d98238839334449e58bfc8173006c44d801d00c605d402b890d017106d608a816d83662a5a09bcc5b018306cc1ab40b9803a05d402a84b480ff06cc575406d981e2c545f6863f16e9010e00f801b0e4e05b42cf8043257a0dec0838177005605c4091818d076606d42c49063184e0fdc921879905b64e54330806d07c21c4c3f6873d03660f8c95a406d85b6196c1b88aa9254a1fac3a688b3018202e45f086451615010e00d872706f6490c2c4801f0a5605f40368fed27ce010c16d807f217a4b8c0bb8175026e002c83a927901920b0a03fc37b0e4208ec0f7827d072e489a021c01b00da4f9c7f6816d0b3e1c9c1bd801f07ee162440584ef0392157ca08808b2152489c3d1839507660b6c02183e11bf205941a986bf250a1f943f687d50e7a01fc68886d9256901fe020823480870b6c6fc848900861dec5854043819e010a036c01b0e4e490c3908589003e01fc278806d184e0b6c0f7940d21da4b8c6fc41ef86f60fdc11d829f054a40fc80c92370d7a1bac1a6817102ea040c035406d80fe13c40b6859f00361c9c1bd801f07ee490c29583d3045200740f78137282e05d435f86dd2482256c02382ab0552198438687e50fda1f5439e806d076a0f8495a406d91de01b41df8d11249e2ff2036cab100da2f7203fc16d0b3e006c393837b003e0fdc92187210b1214ac0be82f5184e0c048549227020603e41ca83b307360a6499c818b05b601fc0509075066637e40b283530d7e07c41f08303250907c61b88aa9199a07c43f243718cb63034589833116e90cce39383f70b6a15bc34c850306a61a5409186eb0c460ccc1b4837103662b321b8c2cf0366354455c4235846a2cda1b4c1b3159d0cce5fb8aa911661d240f8c7d511de34449468b0c80ff0fdc03f829f054a18dc0f8866a8603006c2c4801f06f60bd4613872702da167c1fb92430e4214ac0be944d272643240c582db272a0a7c5648661207e429480c87370a061af437b856f0b6a0c041f0871306071f943f687d50e7a01040d98b168603196c199830102061114246862306d20efc5548751060615f45fe43038ea20c0c2bf869c86d32ac46068b13058e0c0a199c33106e234443e98ff5254a2abc5838aa686633034589864317d50c061998eb105fa0bdc7d842f5803a3fac44d808900220a62161c5b5094e403c34c89630a050ade0d9823514e109f69f3841700d603e40bb423b87ee07bc89e933883934f9c40582990aba03e431d416d8036490c390812995a206cc5fc409b95d606cc608409990222a8c53882c30251006e00a8b9f002a026c00f801b07960fc464f816d282a02641c187230dce0aac0e4823b0b26) (ReplayFast.packedGroup 6 0x8a405382790ffe2112069c3f315e202c400a88351efe034c733450fa07602c400a8fa08a1b0fcc578835b02c640ec0588015106a399a285d0f7031913f634389570d021a247f243e9868e102c1f487f9080913e678782071c5113de24480310885005600a93c889db005432744e5802a3212271c01519010ae600a82b889bf0054a0f44dd802a4faa26cc0152319134600a937e899300549a044c7802a25fa262c015131912ce00a8c688963005461e44a3802a2962250c0151851117600a8a1e889b00545c14445802a2f0a21dc015177d10de00a8bd6885b00545ec442b802a30c2213c01515a9109600a89ce883300546304415802a318a209c0151835102e00a89e8880b005455f43eb802a2a721f4c01515c10f9600a8afe87c700545ca43e1802a267a1efc01517550f7600a8bac87b300544d443d7802a27621eac01513a90f1600a8968877f00544eb43bd802a2c121dac01516650ece00a8a6a8723005458e438f802a2cc21c6c015164d0e2600a89f8870f0054518437b802a28da1b8c01514950dbe00a8c3a86d3005452b4361802a317a1abc01517a90d4e00a89c6868f00545714333802a2b92198c01518d50c0e00a8c3e8603005463642f5802a2df2176c01516690b0e00a8c20856f3c847d1820384063d32150c0471c150a6e03a91388507162480880b884fb169440542478fb20a9211cc5a9222634842ec42359f6a485475142138dea1bdc00c420987264772100c01516a606f450541f1802a287c0de8bb883df00549c641c9802a296c0de8c0a837f005457281a714b506d600a93fa835f162469441a59d0e061476c4195802a2cac57993071669063600a8c5082db00545204153991212047b440b9803e010c05c8b0a8253006c42e92c7026a4b1428293e10726106491340b98136006c42e816d008602e45c38bf7022a16944058593223e136c5f78bdb17ea15f435182c70c82189492f4115820e4ae427d818d257a4ddc0948395011604540b492ab08161b6c026853c8137006c42e815302da16942c4911f032a026c0d24195803e054c0218b8717ee07243ed875b17c22c2c043864516cd05b600a804317e5054e02180b98e4e042a03fc01b10ba4b1c1a392c48087006c42e807f0b12007c02192c7026a4b1428293e10726489c20c8df28087007c00d885d00fe16942c48727223e1c8405c880b1236010c0d98787036620441b484131515010e27d80428173007c00d885d00fe16942c48727223e1c84278809b03662a2c3c38acf15a20f846338ac68137007c00d885d02fa4ae40c692bd1a3210dc1cd90a30a2101fe00f801b10ba082428280b9082a4b3404d801f0036217403f92c7041101fe95480f9209a006c42e8795082e4fdc36f807e826f1f046094129a7ce05bc8cd808b11a504562c7810709f64af45448653118e05c409c841681c3065477940db9936036c7e584731f6d036e23b9446817300547fc4099802a0afc587406d802a305200fc01d0e5a006c42e801d112617141c188c70d4a0f4c0be806d0812170c00f80c901321dfc2aa8553017204e44a4850c81731d3c45f83b104de14dc34b8dad0dd50266463817d0112097434d80b8803f006c42e801d11260e0c46386a519c2007c46a406d803a006c42e8383118e1a947f68ce107a61b9c1cf809909ee01b4044880511a64fdc05c850d0dba013433a819681330e0c46386a511aa0264044925d23bd030600a8b7b15c631a4636888d1879026635283d3118e1b9c461839f119501b693091de803f02bc1b0401d803621747f6889b003a006c42e801f0d9a23e4397401f803621740368099003e1cba05cc8d30026230c29e817508ae117200fc0b9123a4aa4826853d049a03e4402807f003d026600d885d00da02e43de822911360f4c38e85ab07fe45942b489270a764bbc469809906c102e644d83d30da604ec07089130112063a04dc2af002a2dac5cf8c4127fe2f22036c01b10ba01b447c86cd11363fb4397801d8b12447c00e800f00222354278406d8036217445680af0036217444d83d306c2234c29e824d12263fa4036804d05b2032a04cc22907a6006c42e817d07fe459485e90c920ea199c892829b06de250c45b86550b2610b203fc13900a614f2036c10301f2250200fc59507aa004422b805900da1ab400f85c680db165411483d50de20f4c0be903f20da1de417682932749007e35387071aba006200dc01f0036041402083f1234e40442a0837d28ee154c9c2801f003601042a08cd48083006c082801f0702010495191a72022154c03683fd270901b6020801b0702007c47681050a56331c0b84041802a010400d8381003e23b4958810502fa4b743de92a320224ca42a985570ab201b403f83b903660b2454e8c5d0eea2b9203fc01500364ac45f9406d84520ffc40e929b0f62427412f81ae80830054020801b2562314a020c2a70037006c396804100da007c1eb8201170d01b6020806d00fe006c2c4801f184e06cc545823b1036040c032817705b61ba4060407f8036007c4108041040101b65c3804180361cb402040438b12041c1ec92bc8083010c00d87210b12007c393804107ae3fb40368107257a026c35086e502e2048c03f8099050605b204cc01b0e42010c393801f00820f5c7f6806d031a0ecc95e8589020e026c35086e502e2)) (q (ReplayFast.packedGroup 6 0x274a2d809702c22e641c484a3225a19041e18c9d049246743ad910b0fb646b41b8413783aa04dc1c783b3035a13148d384d10722139c2798fcc826f02041f8827109660d1c0d683bf020a31e48d3831309a24ccc9c984b1049244b42738757026d09c66aa83c3269a06248d390e10c8209243ad87db0e0615f421281ad084d06261e184d1085609242be929880a301dc39481c3078e0b441f882ab00a206240be92a328ee414c15c8903035a08941d983470fae10120c4cd0503aa0aac86a854f02c20e24251864107864d346ec818706f6488445592eb142e17ec29383710afa1c0c3ed875b07ce0b8c27a4051878e0b44682802303aa0fc415580a10512014448183b103120c3486a854f02c20e24251840b0c820f0c9a6837b271e0dc42be87030fa61d1c4678723024622cc0df416182c2069c1d98641068d01de39481c3078e0b4468283f1001a01dc138802328b600d46ac8eb5012e16fc2e091b1045e2e64335923a84e305fc01184d309ea118c26b900105120a3414a82711bba240c1d89205005e0c349c788fb05da0b747458dff04163a7216ec28d05ba088c1078e8885bb008c138802f05ba37ea176c28d004609c40178c9d02fe0a241d8830d12060a5406382ed05ba395c7098677030a0da2176ce171cba39dc0c2850706e10b760118271005e0a34311820d193a05fc177802305120a3414a827112060ec4017830d1c7638f47088e310cee1182138c17f05124c4c0e6407789a2027428584f300ee3a947cf9221244602dc2df8fd51d9609c41068f5c858f10140d3837a84f305b40e2c1a7032d05860d383b302c20d1a0e1c3c719060d140c482d10c7a0754155872903560c3c0b6808304921d6c3ed83c1055d06ae1c784b306d2058604193fd1b1d03869fb80e0829f022446988ce828316fc9b0413da0da32e2093c9f50c8228ea084cb0714ca190456140ff96c62b02053c9fb14ba28e2028c0510e5a36c2028c383209e011c028800507e203fc16880a681ff0e6420840a7992e47ac418405b8752008c190400d8e46175405383cb07e600342d6819f0ca2063c2ac818900b6338427482b90bae4cac2dd8509259a10b4180841503560f7407f932700ba0eac41d931105e9029e00684e90b760fcc2d6932b0a1233842ea80a704e6134432d927726a6019c03b40d386060bb49568300814f034c00685d509d214242dd81270b9a029c67082b909a2196c279850b1dd2057c73240d3801a175427485090b76049c2e680a7095e134432d807680b700342dd85d500b6034c05381270b99034e0068ce109d20ae428485d501a6042420784d10cb60584257807789e6142c03b80c71d49049e052823c82130f2c00684e90b76034c6f98555021103fe0be80ff00f60c22084c9b7001a13a41f985ad033e142496685d50796134432d837f0dd2505448c81b081a700341f985ad033e13a42ea865101a613cc6fc40d380b61754168823c814f00b4015947680ef38040678e6480b700342dd80a10a1213a42ea84a1055e219c0c6400d8baa217400d835301a60fcc006885d0036016c03b8d851b96165c09185d5014e0ab2069c85d0036016c03b8d85001a0fcc2ea8dcb0b5e064a03bc85d00361754069807706a5034e02d85d50559029e36188cd19861f9c39c901f065a3554038407790ba049c8cf83f3001a067c2a9877f21de01444cd85d509ca017470e400d80b60fcc1e58077207608a4053808f011200344228805039a042203bc05b10ba006c2ea83cb00ee4e2420780d306a60ab40c988cd0d860d9c02e80711cb24f1432b86d705ba252a069c05b10ba006c8d8912b009e02941448009001a053a03bc05b10ba006c1f983cb136e029c9c48076814f063c0698553265501de4db837f136e0d6c02d885d0036175439186e922320d4c03b82ed07ba0cc402e81d7059a388a03bc077089a0f945d08127067607a440b4077919a2f2c1de81c3058e412a02dc5d5031a175403b8fed061e175402d912b03260b1c02d919f07e6067c053912b0baa00542cb80a1038a08f2053c05b233e0fcc0cf85530efe01d44198033079607340068289248901de02d919f07e6067c2a9877f00ea20cc01983cb1be601dc0e68229001901de2ea83f3033e0f2c8cf85531be61dfc9f080a680b7217400d83cb02824c9c0a0805b2686154c3bf813d100a22445c8813d028222442ea805b2686154c3bf880500ee1ca4268407787960fcc42e801b028205f402d93430ac2154c3bf91a900660c5c03b83b1068204f444885d510ba006c15c850d09e638340618e6480b7217400d813d0282224415c85d5102a016ca3b8805224e0de4268865b02c3328c0b181611c31016e1bc83cb0016016c28785d5027a050444880a1102a05f40c7855910d61c8c42e801b228a09e415c8e9b06da137c1ef83e3097e219c1ee450f831e15640a0813d15be2e4a286c1631f49016e13c800b0282217400d813d11220ae4286805b02c63a6a286c5d510ba04f40a08891102a09e432d84d10036142c1e593271cc909e60a0813d1122175427940e589ca0ab2069c189031e42243fe400d87e60f2c0be80d32686067c072800d076215648d440d387e60f2c2a9856112a646a2053c09501120fcc0478af110ba006c15c83cb02fa201499585530ac216bc8d484f30a161434287840f01a6) (ReplayFast.packedGroup 6 0x2840c6801502f207a4140875f0fd24c1c0c94179a5924d4c9f0829900ea003c09981750abe154c2ae83550332436c36b817883330a149d6825709e621620bcc0650aa606640b8811f0a3e10bc8428cfd0a1626fa038c0e5079216f415680e510761c8c03883c906be05e40f58383002a0b2a0bcc03524c503b60768071814601c2076c0e501da0ddc3c1813325924d4c971817481db0394670885d07920e0c39192632076063427a82ab006a20ec058801503de3e847af820d09c619940f393070fc210ea051c0a3029e0df413c813127ea467a051c0e519c2217499f80350146070c0c640e5829e09e2051c14f0a820df41e487e50fd21f543af873b0e461ca40c6821303e603941ce83f3081206d413881bf056a07ac33282e105021b5c48280c301463d14076868d08160d1c37d817881cb053c2a0821303e6063439487230fd21cec3af87e50faa0df41e49039055600d426482ed0dae4a040728271037e07ac332828104fe028406180a3044a1a3c1f486bb086a1a7c0c0886881cb0df43f287d50fd21d7c39d82130a8207cc81c82ed0dae4a0401a818d0e521c8c00a82af01ca0284061919f123e0af425040e58fd21d7c109854120721c8c1558035002a039414042ed806a0aac0c68729029e1c8c2a0837d05c2338442e80b1002a0ab40c986c309ca3d9a170c271037e07ac33282810186028c347840b068e188c3fd87ae842706340a787230fd21d7c2a0837d07920fbc8e6883d055600d40df866504261cc40f481c70501084e17092e50da21b2436b80cd042621ec9408d88829f1a9400f801b020a4a8c0a7885c85d3498410442cb81623d4a0ebc07103ae0c3a0d0c58921523fa498c8047034102ce5198a231486291450d83b907b60b2c059404fa256013c8d842e7a1ca0ae204cc099144e07c428292c704020b4c9448b2c838f071c0cb42e38946069c1a3409985920262043c085010e0e42159c273056607cc8eb42df89f616ac36689110dd614dc48a852485bb23d44024297874a0a5a0d5c1210c12289a05fd433017e06ac72f42c1a0e241ca118c29f04620a8a154c2130fe50a264508243040e225a143cf8b0cf23e32132c10b049306f40b64233803612b44294223a54602e2078c65b09a23e7a043c08701060dea077c0f101de28420eac36506d6113203bc1c1024201dc15c4195832a519c4fb41c3a60e1c8c0c941ab88d639aa0c4cf2b04664fb471940bf88ee02fa081c103185505767d3815d1e0505ee2aa91e8828f0e4c97a4103985a19945b041018c4e18d45ac40fd8aae465a07cc913223d038601b91aa816b456c03640b38c7e15fc6264077a656101a028d30b191a44b201ac729047a0b4418781c3081e00d41688051016601dc05a82af00e20aac070808302d9038632083c305821d5c3ad87c10fb64de48588703078209241c386a122ea1174217852501da0bfa05ac0b5077e0ae41f083d90c82414c04080fc816b00341558c9f0036091405a80f907be0d1c21b81d706be3a0c46380fd09a2224409c80e081fb0d7c0eb82ab05fe32a4076865b099a46a207ccc9f016a190403881d704ca0bfc2ba80fc816b0204043905328ee12c41f1842b088a03b438c4077816601440e1840f006a0b4415580f900ee327c00d80b5048a134432d8101010202dc06380cf010e51dc1f1810303ae3acc7158f2b02a64b8a080c65b09a204041ef84b103ae139c7428f691912324c795410181fa075c03840fda69a062203bc00d081a0fc41df82b907c2131c320905303b205ec04082c10e461d543ad83d70e8e3fd43ed80fd07da168c38892a51a221afc330842500ee040441c40f9816601440e180f9077e0f141f086411b1e020c5db40f9881e03e413c40fd87da0aac112828705e2201a07cd2c90266329c17381cd1b4e05d2059c0510386103c01a82d107e20aac1ea84dd174212cc9a6836f01660d5c05a854f03564b24099863d05120a541748591240a1b5c36e80cd0bfe13d205ac01b0b2609148d480f9028e2242059c4b306be02cc64f859306c246a4076858a81670b7c25983690a9e0c14282836110ba1c8c1988339024603f2028c1c3081e00d416880b507aa12cc1e1805109a2469c1b4854f010614142e7885d06ae02cc39183308167160466183370fca1a843a288dd064d014625981c307aa103c01a82d1016601441ab872303aa0cc41b4854f1b1e14143e9932310b902d60e1840f006a088c05a427187d6069c22e40b586a602d432082ae816b1c8c0598051055e0ab405a827884930f0c38183c10afa0dc205ac50510ba064c05a816c8447070c207803505a205f4028835303ab469c80888650036134432d85550aa61b8c36b824505e632820e1c1b9030e00340b64187835a065a0b0c6dd23fd04de1d981a7071101de15492bb06a901461f883c705c232b41914035881e0b4401a9291223248ac91691d324321034a0a8051026e0e3c1b48ba1010601dc07a8361277216342684137a432474c916922b03aa04dc32084d907120f949dc838d060a1a8c70d80f504463bb209bc1370e520ed209bd1d3245a48ac88c872907be134425193b90106106407a80779cfe39f41118df480a30b4401a91d3245644649488c9d051a061a01ac72903860f1c01181d505a20aac03b805101023adc01a8d590b7e17ec09b90d50a9e)))) (q (q (q (ReplayFast.packedGroup 6 0xb345fa4299837a27aa14bc4b909390a1e38b8b40850b01d486488db01590a062d2908284ff3be47cc852d1f5501c603880da84fb0f5c0d68332816b0fdc05a426d8a7a120407c41eb873e4edc104418187060212079c18303021aa2042c0f3010a09b40f589e484db021407981a701e9088e2d291d908fa05ec29c41eb8366288a0d2c031087e05a62c193d682a30f3413641038366069c51140f5955206f44f240f3844605a40b590a90056006c079885304fa45c494540f3844605ac854802b003a05a400d939310a601ac94584810f6d021611181690b5246540cf8393010a4ac42c480f3025237ca042c0f5010a06f41c08a1481eb05a411185a9033e0ff416c8169044616a40cf919501ea4b8c40590cd02060e04140410381ea05a4111919502d616a4971880b219a490c0cf83fd1af22bb40cf83fd2256027c0808ee11d323d0c0c28a1903d6280a07ac169044616a40cf83fd26a64652042c169044616a40cf83fd232a0b6407a9353044605a48ca85a9033e0ff439382ef248635e489592e31016027c866828123a60b2404286e902a1021632d81a51f22021408141a5837a02145f441519d0e239c74040f58446490c0b485a9033e0ff46bc9195225605ac13f8bbd145a2d6448581eb05b23b640d280f500564334600815125c509fe11182ef02d216a40cf83fd232a028411181690b52067c1fe919502d6202c03290cd05b2189c04f828123a62bb478d827f0cc50a061cf839305d109fe0cf83fd0c4e027c77081851d31088e1c1810b02d6092420182230286006c80891a710a615542a980c11e720b72020c47500810186030804084e31384020423989d60102112c4730081084e2388040840311bc02041f588da01020f9c46b008107c6234804083df119c02041d588ca01020e9c44b008106d62248040835711dc02040f3904203ca07fc0ff1f8106660cc81b4832f00340cb40a38022028a088c1110471050e20180b8826f18440a1405b8736016a091c5ef09ed03c62c490a9005a1f8a03bd19125b6036a027c5ef1931010e39087230086013c03b87230a5e24c41c28077009e14bc1628931024616ac36684fb0a6e24cc3fb916f0a0210040bf818d059e113c38e813705be41740e986e30d2e43dc27980f10f9a3dac12789be826f13ec29b8617126604dc1a8851b25a904de8b7818d0dd64d943be848320f643dc9ab8784809f0b1409b84010fee01dc39192c5236244ac02781ab03aa07a60e082b883571c8c0d541d5827e4b340919025031a0b3c32f8fed082e02a49dd919b005a00e41c288e8826f1c8c021c977058a01dc39180430355048e0ea8122820b3fb415c40778e421c8c03b81ab1a52164c08581b303820ae4119819680ef1c8439185ab035604144bb840100ee042a06ac44f09f6264205dc0d51d9202ec73140d581aa4302095ca29034e2aba084c6c709fd03fe780852d1fbd03960e0810080bf017c02040d3821203fa060c0e502560df406081950dcd0306072812b06fa04dc0828d290ae20f3c03d839d07ea0fc419286a1031a13440cb80c10dfa08f43e980d31fea4a9a095c0e5025604de03d801b048a4a8c96385050d890396132807b06fa04dc0f482c701ca4ab417141e9a67e06568dd8034826f01ec09b83b519c24cfc01a82730e462c94268819483bb13f44ab81dd050d079e86c911e83bb255c33e86831f21072630f80590b4a416a0dfc2c9037d070e05881011c9606fe16682b516a9056e781815b1cdd06d67d78f9d0d023dba06dc0db092a01020ccc1b503323daa0dac6890cfe3e820ccc67d1ee505e6011907d241612dc841414388fe4262077c3fd20e20b04602832b0285025e0aa80ee801340040cf838b0012002c43040099b0a002404b414f867e09aa091c3d906ba0f82076c657252d02fe24980bf0081035e02b91b4810f5104020407b80f6021a04cc1c106a5021e39490ea80f70f443788099010e0dcc1fc8d67259204cc03d932d052e02b2043c099010e035c01a933e81af0a9c1324087810e063442e82a704e60aec39481f10e3a072433286c305b220bc153818d070207c415d827303ea475c0854099854e09e2043c2a704f20a9c1c080ed1e720f4467092c5026a4b1c96685ad04020e741cf9353031a0aec04f86b3234a31c419193f700261f2c03a80d702460edc0ee80870131048e00c86cf25c5035e32480d70c9613cc970808724463a42076c2730a0a289c1be80e480fb01f445440e5806a43140da40b5a536076a020c041016903469e793da81434d4c971406d85b2208416d4041956a01b402089b9101a05ec2788129014101064dc840310a60104050c1bd145d0076958801c80ab028406891310686015482a8cd3017e01b42d2817b123103460b4806f02d24154898893922c5028e00b83cf080e51344f640a1a0b244c41a181e902460d6c05080a3092603b407280d1029e433c2c2858722620d0c02a93570a2e1d644b588e5051a1a120a7d1310146124c0508ab481db44c4051849301420d0c02a935720ce1e2a068c0d10e420632072c41308760cec16140d1a262028c24980a1068607a4091835b183a2f0419d8c2281470d0c0b493a901a10286898834308c61e3405f407180ce01bc026848c802b053c05183c901ca338442e80ed00e20ddc8e6878324de19c496482ab006a) (ReplayFast.packedGroup 6 0x29c243809700460ea49d483290632147c9a340a7992201742b583af0ace129c15c87ef02c63654374821b1bad025e02e856b075e159c2b08559094e0ae401183ad0de2025c0698d0101a2046c319826f0de2029a069c15f1921025e02e856b075e159c2b084a705720bfc01183ad0dea1bc424380d32612048409494050266099c02e81c10372025c2e9872d1421025e20780971a0104ce02e856b075e159c2539264825301741d7856b0ace129c01183ad24ca09ba090c6f10cb6029e6ed81b9014d034e02e82b90ac2156401183ad075e0e8c378856701a2046c9d8802d0c66005c13785d9035a278c0698cc0820b017400f8104823b1c8402e40878922021a088cfeb00b9043e7f6805d0182007c410810ba2060ae206fc89703763252066c84f00b90306396805c81731b5437540a38dd2023e0518f15011e23a2051c1fd043a0812048c6e904ee0b7413a821d040e07c47a4408f83fe085c716407b9c8a07d47bb406d800a46aa02ec08f06a6017403d809100da05b2048c015100101b603d806d038901ee02e872900ba1c8c0c9809102da017405c82af014601ec13c40b9852e0172051c18d07821f4c99182ac81230aec02e818d002a003439183830dce0fc405781c7016213b475f407b99c2091202ec10b011e100c03d872f00ba1c2c158812b049101ee047835300f6050c124408f830e07040dc81c302d9020e058865b01a60d246f740158e5a005201ac1652741005601a818d0e5200340ca80151fda0ae43918083035a09f46178346811706b41a44083835a1012040c157191d007e958801e80ff0294843406d80da24c403f879f025605b40de810b0e520054157818d047a020c187407f80fe05b404081b9044d0206132807f84660d4a036c01d00fe01b4090407f80da4b34095826480db00340b681b9044e00540368ff30b9e0b52036c00d02da06e411392c906ee005415d813300fe09cc01a854b00d901fe9a993e1023e05c2036c1d71e290176021872e808f011c95882b9003a440a023c04700ba04ac45e80c080bb011c00e82b9035a065c4bb4047803a469c7f68977032a0f3c2c9818f010200748d389771fda355403d818d032e06b41df84c5084a19041e1857d0e061f6c3ad824b0f22265200ec01d011d00860668358803b0074094801d0b26433c00e8fed00ba028c6aa81d10b2600847f481d9244e022c2ec80df008e05f485184ef09860e74036919500a6021c37486e30bd901b62d4856f0152015c28180870dd20b2202ec01d1fda00342c980211fd20764913808b0bba2bb416980df008e16a40be818b1e2a460c85184ef0986129420b805d232a015c16e405d80a60b040434021803a3fb42d4859307264cac0cf80210012433a010c2a707260f3c2d4819f2656008200ec00d00ba023c00e858900fd0176047811d00da011c04881af021e0f3c91382b9001a017408880b8823b01b40238091035e043c40c83cf244e1624006805d022202646f988e50eb20c4a036c00d00d9044657690ed11c9037e2c483a3073617647f4409180ba0034155805d011e0264023858903160ae400680df01220e141a182db1e2d037e04780470dd2024204cc5890b520d3a048c05d033602e2004c5890b52024420b84b90f6a037c09f84290011008604790a901be026404790a9244e0e4c186839b072e16a42c488b1008e01740c5817f03363c5408882c100420472088c08f0b1201740c5819b1e2a0c3402385a902fe073408882c18dc60b9a088c05d011e066c02381110582021a0cdc00d05b50446047804700ba003424884ef26a60b6c15c8cb701724b341c24021811e489c1c985a90b1222c4854804700ba0034088802109f60294169819b0922416478b419b83360b3a186d08b0a260442173d2010dd202e415c84ef05ce0be625b803b0a3237f2173c3031eda0be44ce40b99eda058c7224099a306023a023c047009245e43d690a8808f16a48ca819f008e0e4c993408f8386017400680b90131017602e800d011e3fb417342338382070e006810a811f0034119801e80bb3fac044808f07a616247f485d90802003400e85a9061a3fb415c88210382017416c81c2862700341c2831510050c362f3917903390c1651981bd17c109c62c2916684733f347dc81d51f8508ae11c8271185506ce0d9822a86073ef47e381f11ce10c067da8e6103e23efa16ec2dd1eed0bfe2db8334824f16fc093800f20e5035636e80d482af371c0d58dd48233046402b815685eb1ba40ba42f38b4a452448c85e085e31ba406d42efa3a6488c0769220824f170421c849c814f029c4fb8643024d08ae5fb822b162219042428c2a85db04ec174c6d312250b96526870910d9089e39683528107020c1134289851212ac25442e3896e1462158c9cd0e420d4a113c227056221e2170c2b905bf3fb44ae42dd9c8a07c47ba42cf9f023dd40f78f76818b0b2c0628baf1fa50b2e7688ead0a5a3b12164c2e50d5617b2163cec71d8a07cc76742c59d863b140f78ece8587060401592d285333a9c74f81ef1d410a5e00a830e8257006c42e4103825606cc14c407980f20a5a01bc0370986433205cc0b9234e030207ac10301e90afe481811e80fb160c27d925900fa15ba15ec2cd056a0afc57a42a7854e0aee166818c854f1cb415342ab85920afc58542a78592)) (q (ReplayFast.packedGroup 6 0x3e8a07dc0fb006a111c9458171005a03d497192c681f7040c07d412f83de3e5a081c12f00920594122819b082e13c202ac665140d00d60c08153027600d402a810300d6084c0178f9b04323caa081c623048a030406180fb826a03d2061c17b02da04f4176826f01820194122818101ea236c06140d99486069c56640b3818202cc067c4e7060902ce0b58103037a19c40594055806a054c09d819900aa188c246845100ca05b41228181018203d433888db026a07ec061d2c7013e0b6414280ce80ab054c09d80fd03320154125822b1f6900d60b68153027606640bd81e702c2088c246845100ca05b409e81170ab6156407e8055006a060407d92fd02e2234c29a822f054e1bac2fd91f920de488480a849b1aba0a4c14e80c301b108be07e80af049a08ba12ac11d0161093616a8259151908be06c87f5059a030e0618f7a81b33b2406c8eba81f703ec06082d9054e3e0207dc22300ca09140c0823b01f6474c81d80f481f708ec0b6813d0ab6156407d831b061608bc1d883f104f1088e0b6813d05da05ec13781811f46080e1118f2c83cf054c09d80fd03320154125817b0302246c035826f005e079c8a5822b1e5627147ce41e782f605b429b86dd1f81054e0c08049009a012c0a9800f1f81054e0f38f988277060409d8065005e246c0a98f21049a3e648a48202849b3e8c8a58f9882a704ec032891b005e054c8a4914b043f087c10c822383fe3d8210fd0211e19054e0178f2900ca246c0a9845f03fe3d520a9c02f03da3f0209dc06b0902122c0a98fc103023e6409d81e7841a3d5209dc06b027606047cc80f320ce4c2c6bc85bf03ce07b610c8f2883cf06040cc8f991b7200d491081e5079a087c09f86eb1eee41bc145415380d6122c240818102a6079c7cc415382a601aa0f3cf55041a3f020a9c153197500d60b68163032a13ec53e8a8904d200d4035419982da06640ca8a7d23b1066601881990bfa07340f3419991c63ca447181811f32048c4718031043207b4035804b033107b610c812302da238c0318487044605ec09d8919033307fc7ab405d9a0a484c046805c8007000c3a981ec830705b42b2824d0c6e0a1c29c400f8dba14f2003c007001e01aa0b4c16302d20204003873482df03540c1902c82d72f842738bf481f313ec1344055838a065402a8271048a030413a80db02ca03e436b816f01ea05940b5816d005a236c0ce868b27c2047a0b7c1c5032a0154138827501b605ec0b681650a720134174810902d6045c06a896b0cb603042ad855925c217dc130826304aa4c2ca3a916d076205bc1fe80cf819e2f2c5fa82b316d9033e0cc82a71d22033c13b4279848a03d213bca9b1ef509d60e2811701aa196c02a86dd01f2059413a825b04c637e213ac6dd01f204ec02a81650dd205ec13784b480ab01540c092fd02df091405dc0c101e901560b78177026a015413a8277032a07143e480d5281a17d46c99213022e0914060916d01761074081867d031109de374817684eb0bc40bb427180761f220f9c2711f6a3ecc0f98fb684e309c47df81ef1f9509c60ea82131f810846108821f1e590176138805c8013002402e401f803e0172137c2f300b9026604c805c8447088c02e426d84da01720b4c16900b906960d2805c84d346cc02e42678502017203ec07d00b907260e4805c81e303c402e4265a0ae0172125d1af00b90926291805c848b1edc02e41a18342017207cc0f900b9090e412805c83cf079c02e417b82f6017207ec0fd00b908ee11d805c847b0a0c02e4233894e017210ec85f00b9085e405805c840f24fc02e4205918a01720fec8e500b9076691e805c83af3ffc02e41d1a8de01720e6d47b00b9071e958805c838b447c02e41c3a44e01720ddd22900b906ce921805c835f465402e419ba15201720cbd18500b90656890805c8327445402e418fa19e01720c6d11700b9061e3d1805c82db169402e41638b0601720afc5a700b9056e2d4805c82af1cac02e414389de017209fc72700b904f62dc805c826716dc02e41298b6a0172090c58900b9045e2c3805c81ab161402e40d382e206040b740d19eea010472240a780ba169406a408380ba161430691c11fce19ba02dc05d0b0a183409e40478c060172019c5bf0885005602e85590ad60ebc2b384a70066016c00a8df3008e0e8c88986f10de6020c39686f10cb60b5c57681b31b05011e1d186f7075a1bd437991b7053e0a9480c87368067016c087805d0ab2016c7f4818f006615ac1d785670ac2129c00f82b900460eb437880c105b209a431980470c1643c437980b101ca056a00ac05d0e5a0174068805b0ac20ebc2b585670ab20bfc00a801f1fd2129c01186f7075a1bd437882d911f6029c134931d0c66182a068c015021e016a00ac05d0ab2016c0c78561075e15ac2b382ff094e1bdc1d686f507461bcc1d48df32726034406980150dcd034e16d9359054a406408b40d18dee1bd41d182d508222bb447d8d6d048608646bf40a780ba0ebc2b5856700b6129c023405b80b6029c02e8561075e15ac2b382ff03021bdc37a88fb1bae176c64840a780ba15841d7856b0ace0bfc37a86f711f61b846eb4097843224a202dc05d0ac20e8c04b80a701a2016c01680d32156067c396895c81a7008c1d486b90645034602e8561075e15ac2b3855905fe) (ReplayFast.packedGroup 6 0x10c80c40b991c644a4a1480b9096e020401181cd0bfa00f49d681e3115e006430d811302da099c499888a8227030445384c3022644a416c81ff07fa04344ae40b9810202e408e85fd02473564103411d91c644a4a14410781aa071205cc8e3225231bca14408191c644a404084c1017102064719129010202e408388e32252394c3d9811d039a00f40f1920d121e0cfc104824903ae1574453922518e6068c34287f4823b041c3d984b711c644a414480d510b609ac08e8c05054605b4841856f088614cc13d940c823b0af478b4107a252238c2fe82a71e2d020604085c10c0e185c021866a810345bc00280110c0e05b489488e30512110c105908301021ecc57e40ff8bea19b205cd0b301723e02076c1891e2e1ee434484f88187123c09d4059818e3a52028c00d00a2016406180ec80b3452402c861f20b232c43e840ed801a3912061c20f1e7902e672281ab1ef101460068623017e021c02893ad021a0732028cf15001a086c722400d8136136c028818f01aa0032028c09b09b6014204dc1810172030c079806300ca3de400f801501da3e0404d812d13ce08641a68f15122e1bac1a5831d23f1026e05c818113ce026c0618065018205546bc823b04c1026e0618f790286030404d8181005a4bf405d40ed83023db2061c0c31ef202e40979191059e130c11f8031025600b476d8e930182061407a8a430476095434240c389e23de205cc0c10172214c09780c31ef2122c27840c3825e003205cc0b9030200b406c801b018203d4295801b005a030c3718924818706cc06086e30a4a2fbc36e811d1f1206f40f840b989163de4245800d014303540c78050812f1224083408581b612340608447006a021482c89e6805b059400fc0a1005a007c36e826d02c101460d280ba803f025c0c0802d003e187402886d302c1007e01680b902c20284031802d018604cc05d81c7003e062a05cc181005a0304091841a812f028409f826d030205c406086eb063e214c04b80b90902416400689be817311f424080fd0302018c06a8217030e133c0e4905b0282097c20d409784fe025c07f409b838e026a050c0a109e204bc0168160814303040d280f5005b00b40ad8217035e09ec050402d835e056c0cf8393005a048400f8df2805b04fc0ad827b036603040c0802d05b235e415380ed035e0a6c895818102e2056c13d819f036602e2016c18102e200b497181ae8173068405c40ed84da1b744f340b99af2030416c8181024e03b40d3839304122544917896b063e02e20d3c2ef0835049e6bc80c105b2060409389c083430304429918f0dba030416c81bf0249053e006814581aa04f209bc2c5016e0a6202ac055148504360868163070232ac32e8673090e04f2086c65d021a0e0406c411b837206b44f240e583a244ac13d80e4822f0684016852900d206ba00ac39b002901b606d806d017d04260df814f055503e62e588290211024e07c807f8dba065c0d3816d01821ba416c82db1fda045c07a83fd044a01fc578809312b2096c25a4117a25204dc25a40f9834e010607c81d9008603240208087018244a416c82db1fda07a408b850501e9045e16d8fed05b208a40b6895d04f60ff408d807f15e2051408b8093070a221401f41e98dd60fec8aa8827035e257207cc6e30082021c894813f01821b9416c82db1e460c7c07c88c102ee41bc17083fd049d069e097806e82d703f4125411b81620a540fe41178612046a070c13b01b605d402b901a81b305dc01892d2819f2af409e40b38276038405f400d801a02cc15c400d81b2033c27381b9049a003452140d9819e036415c84e7035a2b32067c0cf018205aa067c403019e08f40f440cf9856100c06740b389b603640c7811702b6069405940d989b6069406c8a33034e2ae206cc4e701b10696122812a820f05ec0608269057206a40d2810702c609be0c780f484d3030406a818f038a0982131c0c121fd098607a812b21fd09360e08bf4846343744d7422f837207045114225851a07f2111c19d033e0ff49a9421385ae2bb40684041991e37540208da88417125c24c801908ae004a0ffc2db0d960b620f8c1f1149d07ee0308e6c809f0be4027403380660caa0fac3f7046101ee03d8f7883333f140cc8fba80ab015452341f194921b0c50e41eb91e6116a0f3cf811c8a08047bb410382063e62068c0d11f0105a617e82f71f51049e1c981ea80db049c0369078824f075441680c909f605b40b180810ade049c2208c99000a05a20ead09b087a06a421f85bf15de02fa09dc3010276396c0ea8e5e80ef06544168076833307c47374047808e054e060812385b6007c07a40478dd21b8c023812901820b6c00f82d9023a13c40a986130b9605fc33883fd047614140cf841f2502214c09183bb049e12d40b28199176a06f450d41998d862fe462383630a99011e06086130b961b8c37482d905b6011c0bf815b031e0ff411d80d5033e4a0411583bb049e26cc79540478c1e05ec02381e6824737f4091803b02ed054e309860f1ec6054c739820b0dd23eaa0a9c06f0c1e06047d581530c263d8c0ff8f3115a63adc76880b71d55054e3078153045603547e481f51ce601bc097819883cf04ac07a4199831e058609580ba82a7183c7e9413b860207d41128fb2825f05b410b80fb818208f407d4103825e))) (q (q (ReplayFast.packedGroup 6 0x6c021848d002201ba00dc0430046006a021c14300dd008e244806e8037008c00d80430546117c30983f7048d010e2f382650abe00f610b806e804717ac26985e70f5a012c151862b032d006e10a805a8023001400d803502860044246804311f5004601a8143003600142fe803d275a34141e6805d086a004400c8093017e00b403180f310ea241468293ad079a025c0119015010a0a4c1458620812f030416c80848127006c2fe8d05006a00440a186290031004601a821d012600d40a18005003617f46ac82a7001a02fc01e80b10021024e00d8d0504a617f46ac805d275a00d40a180230182001405a809326b24cec9ae82a5017e085415380808127006c2fe8d59006a050c0028093010a02fa049c3ff0742006c01193ad1a0a02d401e8035028603040028489054e02044648381147d02060078853045a049202ec035085e006c68293ad007a17f406a8143031e008c00290bd015e076c1148081017e151c049805d015640a404b8eb701360a74008c6290021026e0d2838102e60afc1d38c7b199231fa04bc22901aa13540a8856d0522240c4429426812700d40a1801b1a0a020400280bf011f18a4326408181aa00d40a1818f0036018c9b5907509aa31bc04240358036001401a942d0102021c2f891810c5a02440238086806b006c01a8081a75a043490540358036001401a808f0102021c2f891810c5a011c151408f800a006c0cb8087010300bc0c0802d25a500d606082d9054e003416e401b818200d400d812f0256020422f81b301e9020600d8081010b0a9c0064081803600d40028081028600a402388828053050c0cb808501820b6416d8229046e04bc095802d0302127c047902b25c624dc37180931e4215347718f9702d200a2049c1b30182024c0de83631435024e45a8b86811f050c0cb80c105b600b40ff82c3028d021606082db098608fc47f814703fd02060aa809701820b6c0b5825f00e303f4132401b814200d40608005028601c417a801b10a6246c09c912f0286024c048401b806a0bd400d80c10dd203d40d9813100ff44bc25a40718dd2050c2f7862d0c26011c0474035800a00d403880bf0986021a038c03501820354097802d02560b0c0a1826e8083087c15b4035800a0084097812b006a03040a180d504dd00960128102806b0014010802d0302036409b810303e640ac10884db0136004c012c2030432083478581ef1e11008605f8143010e1304012802102a5009604380c1002d0086a148087017e13040a180c10026005e08481e68027030411282d8800b00140a180a1000a0214218842f11c600d404080250286004c00c80710376085c0b6905b0232089a009c0c1027e001422a861f0c36185c042843311c600d404080250286035400b927b22ce06c4009824300420b6c78b80ed0442090459240219e4601fc135814705b225743cd929b0709005e01a80d502821ddc0a08005006a020404288e30c3e01fc22a8433111611442e4842f004a008400b850300810086791807f0866004c4ae843102b60cf407380e301d21b948a7838507f20082042c005006a050c07e8186810311ec65e818680830cf40ad895c806b001404080250082030401a8071810a0b6c1558f16806b0b6c0a1844708fa00ac0388181006a416420d408181820014020802505b60204042c1c9042d02068a580a280ff037c2b1859c8083025402080c1009b056c07a4041842e0012012c00501aa008c03f84331a0a009425e808d008205b42298550808301fc682802528d6132c25e8005009a01049d68307121e10cc21888e300460204008837f0702064410e80b111a22572040c08d0286035430b845511160774009838113920dd4153808502b1009603f8d05000a10c40a1801908a21154012401981aa0064326946c804b01fc002804d00824eb4219802520b646d444583810286081c682890f03224eb41838433085e008c25d8081002e10d4281816f02b602bc210895c8103004c1ba80d501020216073814d02b615ba040c14302f603aa03fc005009a01040a1807f08aa036c0c0940880ff00140a1804301aa00642fb80ce80870354021404d82860354308847b0be20064021c4971fce0d141324041800a050c2238043009a11f40179409006a416c2df81e300820a9c0424043800a050c06d8025086210cc7298d59253a081a020c25b04b2064a008c019115e078a002c0c1008201fc0218081225250c472980db01720b6c12d825909ae024c22d924108b2489400880050dd616fc0f287c7063e05d48fd895c81030104a18807f0086036c05c80fb010203fc04980b90452251c07780f481ff078440f81de810302e40118381060e0c5407f82db010103fe468819112b903ee011912908b6229c3038459180a001435685bf05b6079492488d103220e044ae40d1806a01ba05cc2d90101010603f912900824644a14404180fe010c05c8041017201fc0218080817303ec0374081854e034203fc04322524b6c8a586110c5a17c4040807f014502060218dad02d5010e3c080810172185c07f80430226047406a84d522de015c0c18606823b238c06491892252216c303816d01aa05ec2b741138bfa482c6ac870e808745bc002860702da238c8948043039a05e4418920d121e075a021cfe3096e45bc002860711c644a442d82670886) (ReplayFast.packedGroup 6 0xce11782b8804f00440cf8393033a014c13d80ad00ea070c9f0822301820a9c0698381023e0b640c6805120f63e0200ac011000e001410b8014801f00440038005042e003c00ac0150182042a00ac0c10035003e0088057000e001410b80c100420ae4153813502ce06041c080d720b2416c2e586290776003c00a82d900a23e0200ac011003205fc10b803303fa0ff411d9041049e009c0fc801504b9009e01f84790311003e00c80c1013a0b6c0288026800f001c0078021803a0102007c007035a03048804007800e030400782630037006407a400f803a00440bf80570182003c15c801f0042035c172905b007a1724314817707f6147428a801b002a04cc2b7892100f207f420e8055037a0402007c0110182085c91281350461001e00880c1002e001c4ae817f044606740cf827b008a014c1d182b9042e00840349079001e02e2003c011002e0304090813d002a010c7f68217000e012487f819d04f6045c9008212809306b488080458022027c072815c80870044090813d09e20ae423f8479038206b45548099033a09ec0888089054202b201ec2a700ca003411d82d8806f004415c84f1003e06340ea80e08067004426d814e806339140638e92804f0164723402180220082005c00b053605da011caed05ae0b72010c8a7244a0672004c01104f607f405287a101aa04f40108009106d008608a812a803f04d400b4019818208f2008c0c102da0044095804c802f007c0ba40118022056c881401182b643fa007d35327c201f401940058dd20014008800f017d004606080050dd2003c01180170dd2001400780110702021c9d68023017607f42788037004100460118011003203040fe895c80330014374800f0032021c2788129000d004600286e9001e009c2788087003200aca06808700320044015c15b000d004604384b7002242f401580310a2608ca018c0870986466a015c087098604843f14017810e13c4261803d002d009e06080050dd2003c04380370022008c27884c1004e00ac00b829105b6221c69b4017810e130419f8016805700640088395072645ac1888016804f1ba40028023001e13c40438037275a005c1469428802f021c2608027002d008e00780050dd203040114027898229a2011c2d9054e079a002c005004e116401184f0804f0014013802308b1009e374806d23220016013816d01f20012013c16d028a1ba422380d100d9001600284f0804b056c0bf82dd03ce013c03d40238b96001200dc02d01b5001e0be84c30386066c1e782e305d500061158fcf0c7a0004615800700363a8c0fb8cfd035200c422081630bf201dc0bd818f016e0924163802d182d006e037802b018208f4479806a800f08ac730805f0572030411e8007017e036c21180c71d4608d40ca81ea800f001c1158e6100be0ae4060823d016623cc83c400184563f3c31e90f50002018473040078456000473080c71d450006317863d045601bc67e86e9000e0554060823d005a3ed47cd91390dc61b7477385e503ee3f447e980f70a0e0bec34986050002011200ccdd7192208046dc40119baa36dc1008c8e8007021c0078103000600b4037400f830201ba001c0c110a60b3c1ad800f1dd63f040e981b50006030404382cf05b200948d1828d026d000e7db8027010e51e40178f6105b20b6ca16806b039609cc12c82c500920a640398f0101ba0cbc001400f801e07b41ad8087005e1b02007c08700de07bc1ad808725a600bc10c8f26800b006c0028023028602fc06185ef01820044314805b00c6012c4ae801b000a008c0a180bf0182030c2f7862901aa016c03186e90032023402188fb115e02c421980cd02fe056c15383fd10e6017442980a9001d017605f88fb0dee14ac28180e701d2097402e4063817e030c16d8d050145016e00280c10046006c0a180bf01861ba447d804300b622bc058828f204a02f202ec0bf01864d6c04081b72759016e16d82ab1a0a4d6a025c0950031010e10e802380220304011823100460106060822e802f021c16d80168047008c00d80050082021c26184c1018200f400b404180460074060801b0022001406a86dd0082029c42e803d0086184c153812505ba053412884c3096e333c12b80a2808303040208fed05b5010600d8023003a030400880050082010e0cb862d110617bc0fd819905ba19ec88240418c26024430981cd0145008e0608023007b0b6408782da8047006c00282a700f5006e020801100360014011803d275201bc021848d085e035409e820500963fb407882d509960772025c11b12f500f6008801b22c21fd401e8eb9056a2db201ec0c105b1008e0088023008601c400d80110046010c041803d000a03542f3813d02be1b749d4885d02960b2c4a7808b0dd2057201ec16d002200f200dc01b0083004402180d5031d006e00893510022006c03780430082008c025805b09a6023c16d405b81aa4564067404b8022008c00d806f00860b441f880fd030e092c015934f0bd60524318916307961ab4154815702810106002801b00960044021806f091a24e48b1843100824b84091404b8036103c16d8011008603540c780110036103c16f401b8182006c01880050022010c037916300ce473c21882a300920854083885300b6012c092405b8546214c062804b83ea185200dc0050022)) (q (ReplayFast.packedGroup 3 0x1b8c0e780090606272c4e186a31339000e00880c1003a01bc10b803280030014060800b005a00f41618007018200f4153800d005a007c96982d90026036401781fd00060a540238883000200a42784001840e000411c400b800a05dc06082a702aa001c00580c9006e009416c823b0076021c4af8034801700140bb8017026206cc003800b007600e403f80868017004410b80c1002e0a9c00c823b05b200c400580ca800b003c1c08181054e0014003801500261ba424893ad2851005602886e91f01003e00e8011000a085c02082b8800f00440608007000a085c0078015033a067c13d8053015a0e4c03a81c3004e) (ReplayFast.packedGroup 1 0x182000400d80c12206098a000c0070182000400180210462004415c82170192035409e813f0182041401580870046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27966 : (runProg 6 (evenMask 217) (s27966,get4 s27966 0) p27966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h72 h80 h84 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27966 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4092 u39 39) u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z992 20),Z5103,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1595 93),Z5737,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),Z6726,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨Z1171,(R Z5231 u120 120),Z1171,Z1171⟩,⟨Z1851,Z5984,Z1851,Z1851⟩,⟨Z2850,Z6947,Z2850,Z2850⟩⟩,⟨⟨Z492,(R (R Z4560 u39 39) u103 103),Z492,Z492⟩,⟨Z1329,(R Z5439 u120 120),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3181 u64 64),(R (R Z7377 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4933 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1455 124),Z5586,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2339 45),Z6474,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3639,(R (R Z7667 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4147,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1008 20),Z5138,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5782,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,Z6793,Z2626,Z2626⟩⟩,⟨⟨Z300,Z4366,Z300,Z300⟩,⟨Z1196,Z5256,Z1196,Z1196⟩,⟨Z1930,Z6034,Z1930,Z1930⟩,⟨Z2946,(R (R Z7002 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z511,(R (R Z4631 u39 39) u103 103),Z511,Z511⟩,⟨Z1354,(R (R Z5482 u39 39) u103 103),Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6350,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7515 u44 44) u108 108),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4987 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6524,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3739,Z7708,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z5167 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1761,(R (R Z5818 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2749,Z6819,Z2749,Z2749⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4438 u39 39) u103 103),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u20 Z1214 20),(R Z5281 u120 120),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨Z3011,Z7120,Z3011,Z3011⟩⟩,⟨⟨Z555,Z4675,Z555,Z555⟩,⟨Z1389,(R (R Z5524 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨Z3395,Z7573,Z3395,Z3395⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5028,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1508 29),(R Z5668 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3827,(R (R Z7776 u44 44) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z4222 u39 39) u103 103),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1139,Z5210,Z1139,Z1139⟩,⟨(R Z1817 u103 103),Z5845,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,(R (R Z6856 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4500 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R Z5303 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2043 8),(R (R Z6142 u44 44) u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u124 Z3087 124),Z7234,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4908,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,(R (R Z5551 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6434,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3564,(R (R Z7612 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z931 u84 84),Z5062,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1557 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3880,(R (R Z7823 u44 44) u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z996 20),Z5108,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u128 Z1641 128),Z5745,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2588 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z4326,Z281,Z281⟩,⟨Z1177,Z5238,Z1177,Z1177⟩,⟨Z1860,Z5992,Z1860,Z1860⟩,⟨Z2859,Z6960,Z2859,Z2859⟩⟩,⟨⟨Z499,Z4595,Z499,Z499⟩,⟨Z1336,Z5455,Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6244,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3209,Z7491,Z3209,Z3209⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4958 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),Z5601,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6486,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3672,(R (R Z7671 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4158 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z5144 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R (R Z5791 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u124 Z2662 124),Z6800,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4391 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1200,(R (R Z5260 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨(R u124 Z2975 124),(R (R Z7017 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z531,(R (R (R Z4636 u39 39) u103 103) u120 120),Z531,Z531⟩,⟨Z1358,(R Z5490 u120 120),Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6358,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7532 u44 44) u108 108),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4997,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1495 93),(R Z5643 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3761,(R (R Z7715 u44 44) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1118,Z5172,Z1118,Z1118⟩,⟨Z1773,(R (R Z5823 u39 39) u103 103),Z1773,Z1773⟩,⟨Z2768,Z6824,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z365 8),Z4450,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5286 u39 39) u103 103),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1968,Z6102,Z1968,Z1968⟩,⟨(R u124 Z3029 124),Z7146,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z559,(R Z4694 u120 120),Z559,Z559⟩,⟨Z1402,Z5530,Z1402,Z1402⟩,⟨(R u45 Z2301 45),Z6410,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3462,Z7579,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3848,(R (R Z7780 u44 44) u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4228,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1143,Z5216,Z1143,Z1143⟩,⟨Z1822,(R Z5864 u120 120),Z1822,Z1822⟩,⟨Z2831,Z6860,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4518,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),(R Z5309 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),Z6150,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7267,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨(R u20 Z1424 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3589,Z7633,Z3589,Z3589⟩⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨(R u29 Z1567 29),(R Z5721 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6660,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1000 20),Z5116,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1653 u80 80),Z5752,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2604 113),Z6751,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,(R (R Z4340 u39 39) u103 103),Z291,Z291⟩,⟨Z1182,(R Z5243 u120 120),Z1182,Z1182⟩,⟨(R Z1868 u108 108),(R (R Z6004 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2866 u64 64),Z6974,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z503,(R Z4608 u120 120),Z503,Z503⟩,⟨Z1344,(R Z5460 u120 120),Z1344,Z1344⟩,⟨Z2170,Z6254,Z2170,Z2170⟩,⟨(R Z3234 u64 64),Z7496,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z722,Z4966,Z722,Z722⟩,⟨(R u29 Z1483 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z6504,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3707,Z7678,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z5152,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨(R u113 Z2708 113),Z6808,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4408 u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨Z1947,Z6062,Z1947,Z1947⟩,⟨(R u124 Z2984 124),(R (R Z7088 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z543,(R (R Z4646 u39 39) u103 103),Z543,Z543⟩,⟨Z1369,(R Z5499 u120 120),Z1369,Z1369⟩,⟨(R Z2212 u44 44),(R (R Z6376 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,(R (R Z7550 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z784 16),Z5005,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1499 93),Z5653,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6550,Z2435,Z2435⟩,⟨Z3767,Z7724,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4200,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,(R Z5179 u120 120),Z1124,Z1124⟩,⟨Z1799,(R (R (R Z5828 u39 39) u103 103) u120 120),Z1799,Z1799⟩,⟨Z2778,(R (R Z6832 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z369 8),Z4462,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1229,(R (R Z5291 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1972,Z6120,Z1972,Z1972⟩,⟨(R u124 Z3034 124),(R (R Z7156 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,Z4706,Z563,Z563⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6418,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3495,Z7583,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5038 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5688,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6618,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3868,(R (R Z7800 u44 44) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4238 u120 120),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1147,Z5221,Z1147,Z1147⟩,⟨Z1830,Z5956,Z1830,Z1830⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6866 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z472,(R (R Z4523 u39 39) u103 103),Z472,Z472⟩,⟨Z1309,Z5425,Z1309,Z1309⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6170,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7308,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4922,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1440,Z5567,Z1440,Z1440⟩,⟨Z2329,Z6456,Z2329,Z2329⟩,⟨Z3615,Z7638,Z3615,Z3615⟩⟩,⟨⟨Z980,Z5090,Z980,Z980⟩,⟨(R u93 Z1581 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6680,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1004 20),Z5127,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5767 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),Z6759,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4356 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,Z5251,Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2933 113),Z6978,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z507,Z4620,Z507,Z507⟩,⟨Z1349,Z5474,Z1349,Z1349⟩,⟨Z2180,Z6270,Z2180,Z2180⟩,⟨(R u128 Z3246 128),Z7507,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z768,Z4980,Z768,Z768⟩,⟨(R u93 Z1487 93),Z5623,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6512,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3718,(R (R Z7698 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4174 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5161 u120 120),Z1101,Z1101⟩,⟨Z1755,Z5806,Z1755,Z1755⟩,⟨(R u113 Z2720 113),Z6813,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4424,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1210,(R (R Z5277 u39 39) u103 103),Z1210,Z1210⟩,⟨Z1954,(R (R Z6076 u44 44) u108 108),Z1954,Z1954⟩,⟨(R u124 Z2988 124),(R (R Z7111 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z547,Z4655,Z547,Z547⟩,⟨Z1383,(R Z5505 u120 120),Z1383,Z1383⟩,⟨(R Z2237 u108 108),Z6384,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3333,Z7568,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z5013 u39 39) u103 103),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6576 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3813,(R (R Z7749 u44 44) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4211,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z5185,Z1133,Z1133⟩,⟨(R Z1812 u103 103),(R (R (R Z5834 u39 39) u103 103) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2783 u120 120),Z6837,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R Z4483 u39 39) u103 103),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5296,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u124 Z3080 124),Z7215,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z567,Z4730,Z567,Z567⟩,⟨Z1412,Z5541,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6426,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3530,(R (R Z7605 u44 44) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z908,Z5050,Z908,Z908⟩,⟨Z1552,Z5701,Z1552,Z1552⟩,⟨(R u113 Z2519 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3876,Z7808,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4247,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,(R (R Z5227 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1845,Z5976,Z1845,Z1845⟩,⟨Z2843,Z6896,Z2843,Z2843⟩⟩,⟨⟨Z486,(R Z4538 u120 120),Z486,Z486⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3158,(R (R Z7346 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4928,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1446 124),(R Z5577 u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3632,(R (R Z7660 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z986 u84 84),Z5097,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1591 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),Z6719,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4102,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z993 20),Z5104,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1606,(R Z5739 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6727,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z261 8),Z4316,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1172,Z5233,Z1172,Z1172⟩,⟨Z1854,Z5986,Z1854,Z1854⟩,⟨Z2852,Z6948,Z2852,Z2852⟩⟩,⟨⟨Z496,(R (R Z4590 u39 39) u103 103),Z496,Z496⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨Z2133,Z6224,Z2133,Z2133⟩,⟨(R Z3182 u64 64),(R (R Z7379 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4935,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1458 124),Z5593,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2356 109),Z6476,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3642,(R (R Z7668 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),(R (R Z5140 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1712,(R Z5785 u120 120),Z1712,Z1712⟩,⟨Z2628,Z6794,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z308 8),Z4368,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1197,Z5257,Z1197,Z1197⟩,⟨Z1934,Z6038,Z1934,Z1934⟩,⟨Z2965,(R (R Z7009 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R Z4632 u39 39) u103 103),Z512,Z512⟩,⟨Z1355,(R (R Z5483 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6352,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7516,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z776,Z4989,Z776,Z776⟩,⟨(R u93 Z1492 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6528,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3756,(R (R Z7712 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4184,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1114,Z1114⟩,⟨Z1762,(R (R (R Z5819 u39 39) u103 103) u120 120),Z1762,Z1762⟩,⟨Z2750,Z6821,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4439 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1215 8),Z5283,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1963,Z6086,Z1963,Z1963⟩,⟨Z3018,(R (R Z7130 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z556,(R Z4680 u120 120),Z556,Z556⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6404,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,Z7574,Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5029 u39 39) u103 103),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1509 29),Z5675,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6596,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3829,(R (R Z7777 u44 44) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4223 u39 39) u103 103),Z176,Z176⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨Z2792,Z6857,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5305,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R Z6144 u44 44) u108 108),Z2044,Z2044⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7241 u44 44) u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u16 Z582 16),Z4909,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1418 20),Z5553,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2321 109),Z6436,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3566,(R (R Z7616 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z932 u84 84),Z5064,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1564 29),Z5718,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3881,(R (R Z7825 u44 44) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z997 20),Z5110,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u128 Z1645 128),Z5746,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2589 49),Z6742,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,Z4334,Z282,Z282⟩,⟨Z1179,(R (R Z5239 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1863,Z5996,Z1863,Z1863⟩,⟨(R Z2862 u64 64),Z6965,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z500,Z4600,Z500,Z500⟩,⟨Z1341,(R (R Z5456 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2158 u44 44),Z6246,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3211,Z7492,Z3211,Z3211⟩⟩,⟨⟨(R Z719 u80 80),Z4959,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),Z5602,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6488,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3674,Z7673,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4159 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z5146,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,(R (R (R Z5792 u39 39) u103 103) u120 120),Z1736,Z1736⟩,⟨(R u124 Z2668 124),Z6801,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4392 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1201,Z5261,Z1201,Z1201⟩,⟨Z1943,Z6054,Z1943,Z1943⟩,⟨(R u124 Z2976 124),(R (R Z7020 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z539,(R (R Z4642 u39 39) u103 103),Z539,Z539⟩,⟨Z1359,Z5494,Z1359,Z1359⟩,⟨Z2189,Z6360,Z2189,Z2189⟩,⟨(R u128 Z3306 128),(R (R Z7539 u44 44) u108 108),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4998 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1496 93),Z5645,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3762,(R (R Z7716 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1119,Z5173,Z1119,Z1119⟩,⟨Z1774,(R (R (R Z5824 u39 39) u103 103) u120 120),Z1774,Z1774⟩,⟨Z2769,Z6825,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z366 8),Z4451,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u20 Z1219 20),(R (R Z5287 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1969,Z6106,Z1969,Z1969⟩,⟨(R u124 Z3030 124),Z7147,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z560,(R Z4696 u120 120),Z560,Z560⟩,⟨Z1403,Z5531,Z1403,Z1403⟩,⟨(R u45 Z2302 45),Z6412,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3464,Z7580,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5034 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z6606,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3854,(R (R Z7797 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4234,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1144,Z5217,Z1144,Z1144⟩,⟨Z1824,(R Z5865 u120 120),Z1824,Z1824⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6863 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z455,Z4519,Z455,Z455⟩,⟨(R u93 Z1299 93),Z5312,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2049 8),Z6152,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7272 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z605,(R Z4917 u120 120),Z605,Z605⟩,⟨Z1425,(R (R Z5561 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z6450,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3591,Z7635,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z941 20),(R Z5069 u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1568 29),Z5723,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z6664,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1001 20),Z5118,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5753 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),Z6753,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z4346,Z292,Z292⟩,⟨Z1183,Z5246,Z1183,Z1183⟩,⟨(R Z1869 u108 108),Z6006,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z6975 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4615,Z504,Z504⟩,⟨Z1345,Z5462,Z1345,Z1345⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨(R Z3235 u64 64),Z7501,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4971 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1484 93),Z5619,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3708,Z7679,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1751,(R Z5798 u120 120),Z1751,Z1751⟩,⟨(R u113 Z2713 113),Z6810,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4414,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1206 20),Z5267,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1948,Z6068,Z1948,Z1948⟩,⟨(R u124 Z2985 124),Z7090,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z544,(R (R Z4647 u39 39) u103 103),Z544,Z544⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨Z3319,Z7552,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5007,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R (R Z2456 u44 44) u64 64),Z6552,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3771,(R (R Z7734 u44 44) u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4203,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5181,Z1127,Z1127⟩,⟨Z1800,(R (R Z5830 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2779,Z6833,Z2779,Z2779⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4466,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5292,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1973,Z6122,Z1973,Z1973⟩,⟨(R u124 Z3035 124),(R (R Z7181 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,(R Z4714 u120 120),Z564,Z564⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6420,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5040,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5692,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3873,(R (R Z7801 u44 44) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4239 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6867 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4524 u39 39) u103 103),Z475,Z475⟩,⟨Z1311,Z5426,Z1311,Z1311⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6180,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7309,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),Z4923,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1442,Z5571,Z1442,Z1442⟩,⟨(R u45 Z2330 45),Z6458,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3617,Z7639,Z3617,Z3617⟩⟩,⟨⟨(R Z983 u84 84),Z5091,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z6694,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4143,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1005 20),(R (R Z5130 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5774,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),Z6761,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4362,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,Z5252,Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z6016,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2934 113),Z6984,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z508,(R (R Z4623 u39 39) u103 103),Z508,Z508⟩,⟨Z1350,Z5475,Z1350,Z1350⟩,⟨Z2181,Z6272,Z2181,Z2181⟩,⟨Z3263,Z7508,Z3263,Z3263⟩⟩,⟨⟨(R Z771 u80 80),Z4982,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6516,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3719,(R (R Z7705 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4175 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z5163,Z1102,Z1102⟩,⟨Z1756,(R Z5807 u120 120),Z1756,Z1756⟩,⟨Z2731,Z6814,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4426,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1211 8),Z5278,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨Z2990,Z7112,Z2990,Z2990⟩⟩,⟨⟨Z548,Z4667,Z548,Z548⟩,⟨Z1384,(R (R Z5513 u39 39) u103 103),Z1384,Z1384⟩,⟨(R Z2238 u108 108),Z6386,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3335,Z7570,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z790 16),Z5014,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1505 29),Z5661,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3814,(R (R Z7750 u44 44) u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z141,Z4212,Z141,Z141⟩,⟨Z1134,Z5186,Z1134,Z1134⟩,⟨(R Z1813 u103 103),(R (R Z5837 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2784 u120 120),(R (R Z6841 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),Z4488,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5297,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨(R u124 Z3082 124),(R (R Z7231 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4732,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,(R (R Z5543 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6428,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3531,Z7606,Z3531,Z3531⟩⟩,⟨⟨Z926,(R Z5053 u120 120),Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2520 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3877,(R (R Z7818 u44 44) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4248,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5228,Z1167,Z1167⟩,⟨Z1847,Z5978,Z1847,Z1847⟩,⟨Z2844,Z6897,Z2844,Z2844⟩⟩,⟨⟨Z488,Z4546,Z488,Z488⟩,⟨Z1323,(R (R Z5435 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z6200,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3175,Z7349,Z3175,Z3175⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4929 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1449 124),Z5579,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2334 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3633,Z7661,Z3633,Z3633⟩⟩,⟨⟨Z988,(R Z5098 u120 120),Z988,Z988⟩,⟨(R u93 Z1592 93),Z5733,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6720,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4103,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z994 20),Z5106,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1628 u64 64),Z5742,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2586 49),Z6735,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4318,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1173,Z5234,Z1173,Z1173⟩,⟨Z1856,Z5988,Z1856,Z1856⟩,⟨Z2853,Z6954,Z2853,Z2853⟩⟩,⟨⟨Z497,(R (R Z4591 u39 39) u103 103),Z497,Z497⟩,⟨Z1333,Z5449,Z1333,Z1333⟩,⟨Z2136,Z6238,Z2136,Z2136⟩,⟨Z3183,Z7489,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z682 16),Z4936,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1460 u84 84),Z5599,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2357 109),Z6478,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3644,(R (R Z7669 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4154,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5141,Z1042,Z1042⟩,⟨Z1723,(R (R Z5789 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u20 Z2647 20),Z6795,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z340,Z4378,Z340,Z340⟩,⟨Z1198,Z5258,Z1198,Z1198⟩,⟨Z1936,Z6046,Z1936,Z1936⟩,⟨(R Z2970 u60 60),Z7011,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z519,(R (R (R Z4634 u39 39) u103 103) u120 120),Z519,Z519⟩,⟨Z1356,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6354,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 Z3300 128),Z7517,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 Z778 16),Z4990,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1493 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3758,(R (R Z7713 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4186,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1116,(R (R Z5170 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1763,(R (R Z5821 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2754,(R (R Z6822 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4440 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1216,Z5284,Z1216,Z1216⟩,⟨Z1966,Z6090,Z1966,Z1966⟩,⟨(R u124 Z3026 124),(R (R Z7138 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3452,Z7575,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5030 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),(R (R Z6601 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3830,(R (R Z7778 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4224 u39 39) u103 103),Z182,Z182⟩,⟨Z1141,Z5213,Z1141,Z1141⟩,⟨Z1819,(R Z5849 u120 120),Z1819,Z1819⟩,⟨Z2796,Z6858,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z4508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5306,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),Z6146,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7243,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z593,Z4910,Z593,Z593⟩,⟨Z1419,Z5554,Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z6440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3572,Z7618,Z3572,Z3572⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5065 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1565 29),Z5719,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6654,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3882,Z7833,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z998 20),(R Z5111 u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u128 Z1647 128),(R Z5748 u120 120),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2602 113),Z6743,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z4336,Z283,Z283⟩,⟨Z1180,Z5241,Z1180,Z1180⟩,⟨(R Z1865 u108 108),Z6000,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2864 u64 64),Z6966,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z501,Z4603,Z501,Z501⟩,⟨Z1342,Z5457,Z1342,Z1342⟩,⟨(R Z2159 u44 44),Z6248,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3232 u64 64),(R (R Z7494 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4961,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5604 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z6500,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3675,Z7674,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4160 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z5147,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,(R (R Z5795 u39 39) u103 103),Z1737,Z1737⟩,⟨(R (R Z2677 u84 84) u120 120),Z6806,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4402,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨Z1945,Z6056,Z1945,Z1945⟩,⟨Z2979,(R (R Z7061 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z541,(R (R Z4643 u39 39) u103 103),Z541,Z541⟩,⟨Z1360,(R Z5495 u120 120),Z1360,Z1360⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7546 u44 44) u108 108),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5000,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1497 93),Z5646,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6546,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3763,Z7718,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨(R Z1788 u39 39),(R (R Z5826 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2770,Z6829,Z2770,Z2770⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4454 u120 120),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1970,Z6114,Z1970,Z1970⟩,⟨(R u124 Z3031 124),Z7149,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z561,Z4702,Z561,Z561⟩,⟨Z1406,(R (R Z5534 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z6414,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3465,(R (R Z7581 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5035 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6608,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3861,(R (R Z7798 u44 44) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4235,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1145,(R Z5218 u120 120),Z1145,Z1145⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R Z2835 u120 120),(R (R Z6864 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1304,Z5420,Z1304,Z1304⟩,⟨(R u8 Z2050 8),Z6154,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7280,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4919,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u20 Z1427 20),(R (R (R Z5562 u39 39) u103 103) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2326 109),Z6452,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3596,(R (R Z7636 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z962,Z5072,Z962,Z962⟩,⟨(R u29 Z1569 29),Z5724,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),Z6668,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1002 20),(R (R Z5119 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5763 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1184,Z5247,Z1184,Z1184⟩,⟨(R Z1870 u108 108),Z6008,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2927 113),Z6976,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,Z4616,Z505,Z505⟩,⟨Z1347,Z5463,Z1347,Z1347⟩,⟨Z2172,(R (R Z6266 u44 44) u108 108),Z2172,Z2172⟩,⟨Z3237,(R (R Z7505 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z729 16),Z4974,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1485 93),Z5620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3710,Z7683,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,Z5159,Z1091,Z1091⟩,⟨Z1752,Z5800,Z1752,Z1752⟩,⟨(R u113 Z2714 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4416,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5269 u39 39) u103 103),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1950,Z6070,Z1950,Z1950⟩,⟨(R u124 Z2986 124),Z7095,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z545,(R (R Z4648 u39 39) u103 103),Z545,Z545⟩,⟨Z1380,Z5502,Z1380,Z1380⟩,⟨Z2235,Z6380,Z2235,Z2235⟩,⟨Z3320,Z7558,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5008 u120 120),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1501 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u128 Z2469 128),Z6554,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3793,(R (R Z7741 u44 44) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5182,Z1128,Z1128⟩,⟨Z1801,(R (R Z5831 u39 39) u103 103),Z1801,Z1801⟩,⟨(R Z2781 u120 120),Z6834,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4468,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5293,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1974,Z6124,Z1974,Z1974⟩,⟨Z3051,Z7203,Z3051,Z3051⟩⟩,⟨⟨Z565,(R Z4716 u120 120),Z565,Z565⟩,⟨Z1410,(R Z5538 u120 120),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3527,(R (R Z7598 u44 44) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z883,(R Z5047 u120 120),Z883,Z883⟩,⟨(R u93 Z1535 93),(R Z5698 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3874,Z7803,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4240 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z5224,Z1154,Z1154⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨(R Z2839 u103 103),Z6869,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z478,Z4527,Z478,Z478⟩,⟨Z1316,(R Z5427 u120 120),Z1316,Z1316⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6184,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7313 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4924,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),(R Z5573 u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2331 45),Z6460,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3619,(R (R Z7645 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z984 u84 84),Z5093,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1583 93),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2554 113),Z6714,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1006 20),Z5131,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5775 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),Z6766,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4363,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1194,Z5253,Z1194,Z1194⟩,⟨(R Z1920 u103 103),Z6020,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2939 113),Z6986,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z509,(R (R Z4627 u39 39) u103 103),Z509,Z509⟩,⟨Z1351,Z5476,Z1351,Z1351⟩,⟨Z2182,Z6278,Z2182,Z2182⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7509,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4983 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6518,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3735,Z7706,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4176 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z5165 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1759,Z5809,Z1759,Z1759⟩,⟨Z2734,Z6815,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z359 8),Z4427,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u20 Z1212 20),Z5279,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨Z2997,Z7113,Z2997,Z2997⟩⟩,⟨⟨Z550,Z4668,Z550,Z550⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨(R Z2239 u108 108),Z6388,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3339,(R (R Z7571 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5021 u39 39) u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1506 29),Z5662,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3823,(R (R Z7751 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z4219,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1135,(R Z5188 u120 120),Z1135,Z1135⟩,⟨(R Z1814 u103 103),Z5842,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2785,Z6842,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z4494,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R Z5299 u120 120),Z1254,Z1254⟩,⟨Z2041,Z6138,Z2041,Z2041⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7232,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u16 Z571 16),Z4904,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1414,Z5546,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6430,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3536,Z7607,Z3536,Z3536⟩⟩,⟨⟨Z927,Z5056,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5715,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3878,(R (R Z7819 u44 44) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1169,Z5229,Z1169,Z1169⟩,⟨Z1848,Z5980,Z1848,Z1848⟩,⟨Z2846,Z6906,Z2846,Z2846⟩⟩,⟨⟨Z489,Z4547,Z489,Z489⟩,⟨Z1327,Z5436,Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6202,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3179 u64 64),(R (R Z7363 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4930,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z5580,Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z6470,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3635,Z7662,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z990 20),Z5100,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1593 93),(R Z5734 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z6723,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4090 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4106 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z995 20),(R (R Z5107 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u128 Z1639 128),(R Z5743 u120 120),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2587 49),Z6736,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4322,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1175,Z5236,Z1175,Z1175⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨Z2856,Z6959,Z2856,Z2856⟩⟩,⟨⟨Z498,(R (R Z4592 u39 39) u103 103),Z498,Z498⟩,⟨Z1335,Z5452,Z1335,Z1335⟩,⟨Z2156,Z6242,Z2156,Z2156⟩,⟨(R u128 Z3195 128),Z7490,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z696,Z4954,Z696,Z696⟩,⟨(R u29 Z1468 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6480,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3671,(R (R Z7670 u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5143,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,(R (R Z5790 u39 39) u103 103),Z1733,Z1733⟩,⟨(R Z2649 u60 60),(R (R Z6799 u44 44) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z343,Z4388,Z343,Z343⟩,⟨Z1199,Z5259,Z1199,Z1199⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u124 Z2973 124),(R (R Z7016 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z522,(R (R (R Z4635 u39 39) u103 103) u120 120),Z522,Z522⟩,⟨Z1357,Z5489,Z1357,Z1357⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7524 u44 44) u108 108),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4994 u39 39) u103 103),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1494 93),Z5633,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z6538,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3759,(R (R Z7714 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4187,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,(R (R Z5171 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1765,(R (R Z5822 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2757,Z6823,Z2757,Z2757⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4448,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u8 Z1217 8),(R (R Z5285 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1967,Z6096,Z1967,Z1967⟩,⟨(R u124 Z3028 124),(R (R Z7145 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z558,Z4692,Z558,Z558⟩,⟨Z1400,Z5527,Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3460,Z7578,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5031 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1527 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3847,(R (R Z7779 u44 44) u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4227,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1142,(R (R Z5214 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1821,(R Z5853 u120 120),Z1821,Z1821⟩,⟨Z2828,Z6859,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R Z5308 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2046 8),Z6148,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u124 Z3093 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z594,(R (R Z4913 u39 39) u103 103),Z594,Z594⟩,⟨(R u20 Z1421 20),(R (R Z5559 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2323 109),Z6442,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3575,Z7628,Z3575,Z3575⟩⟩,⟨⟨Z934,Z5067,Z934,Z934⟩,⟨(R u29 Z1566 29),Z5720,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),Z5115,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u128 Z1650 128),(R Z5749 u120 120),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2603 113),Z6744,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,(R (R Z4338 u39 39) u103 103),Z290,Z290⟩,⟨Z1181,Z5242,Z1181,Z1181⟩,⟨(R Z1866 u108 108),(R (R Z6002 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2865 u64 64),Z6971,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z502,(R Z4606 u120 120),Z502,Z502⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨Z2161,Z6252,Z2161,Z2161⟩,⟨(R Z3233 u64 64),Z7495,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4965,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5606,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6502,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3677,Z7675,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,Z5796,Z1749,Z1749⟩,⟨(R u49 Z2682 49),Z6807,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4406 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u8 Z1204 8),(R Z5264 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1946,Z6058,Z1946,Z1946⟩,⟨(R u124 Z2983 124),Z7084,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z542,(R (R Z4644 u39 39) u103 103),Z542,Z542⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨(R Z2211 u44 44),(R (R Z6374 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7547 u44 44) u108 108),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5004 u39 39) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1498 93),(R Z5648 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z6548,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3765,Z7719,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,Z5177,Z1122,Z1122⟩,⟨Z1789,(R (R Z5827 u39 39) u103 103),Z1789,Z1789⟩,⟨Z2777,Z6831,Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4456 u120 120),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1221 8),(R (R Z5290 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1971,Z6118,Z1971,Z1971⟩,⟨(R u124 Z3033 124),(R (R Z7152 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4703,Z562,Z562⟩,⟨Z1407,Z5535,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6416,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6610,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3866,(R (R Z7799 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4236,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1146,Z5220,Z1146,Z1146⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6865 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z471,(R (R Z4522 u39 39) u103 103),Z471,Z471⟩,⟨Z1307,(R (R Z5423 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2067,Z6156,Z2067,Z2067⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7284,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4920,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u20 Z1430 20),(R (R Z5564 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2328 109),Z6454,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3614,Z7637,Z3614,Z3614⟩⟩,⟨⟨Z979,Z5088,Z979,Z979⟩,⟨(R u93 Z1580 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z6676,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3958 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),Z5125,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4354 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1186,(R (R Z5250 u39 39) u103 103),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2928 113),Z6977,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z506,Z4618,Z506,Z506⟩,⟨Z1348,(R (R Z5473 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2179,(R (R Z6268 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u128 Z3242 128),Z7506,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z750,Z4978,Z750,Z750⟩,⟨(R u93 Z1486 93),(R Z5621 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6510,Z2382,Z2382⟩,⟨Z3716,(R (R Z7690 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z1753,(R Z5803 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2719 113),Z6812,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4422,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1209 8),Z5272,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1951,(R (R Z6074 u44 44) u108 108),Z1951,Z1951⟩,⟨(R u124 Z2987 124),Z7101,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z546,Z4652,Z546,Z546⟩,⟨Z1382,(R Z5504 u120 120),Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6382,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,Z7567,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z787 16),Z5011,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1502 29),Z5656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u128 Z2475 128),(R (R Z6574 u44 44) u108 108),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3794,(R (R Z7748 u44 44) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,(R Z5183 u120 120),Z1132,Z1132⟩,⟨Z1811,(R (R (R Z5833 u39 39) u103 103) u120 120),Z1811,Z1811⟩,⟨(R Z2782 u120 120),Z6835,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z372 8),Z4470,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5294 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7210,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4720 u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1411,Z5540,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3528,Z7599,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z894 20),Z5049,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1536 93),Z5700,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2518 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3875,Z7804,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4246,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z5226,Z1155,Z1155⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨Z2841,Z6871,Z2841,Z2841⟩⟩,⟨⟨Z483,Z4534,Z483,Z483⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨(R (R Z2082 u72 72) u120 120),Z6185,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7336 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4926,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1445,Z5576,Z1445,Z1445⟩,⟨(R u45 Z2332 45),Z6462,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3620,(R (R Z7653 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5094 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z6718,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1007 20),Z5133,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5781,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4364,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1195,(R Z5254 u120 120),Z1195,Z1195⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨Z2942,(R (R Z6994 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z510,(R (R Z4630 u39 39) u103 103),Z510,Z510⟩,⟨Z1353,(R (R Z5481 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6282,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3293 128),Z7510,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4986,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6520,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3737,Z7707,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,Z4182,Z87,Z87⟩,⟨Z1108,(R (R Z5166 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1760,Z5810,Z1760,Z1760⟩,⟨Z2748,Z6818,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z360 8),Z4435,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5280,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z1961,Z6082,Z1961,Z1961⟩,⟨Z2999,Z7114,Z2999,Z2999⟩⟩,⟨⟨Z551,Z4672,Z551,Z551⟩,⟨Z1386,Z5521,Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z6392,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3393,Z7572,Z3393,Z3393⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5022,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1507 29),Z5667,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3826,(R (R Z7769 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4220,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1137,Z5208,Z1137,Z1137⟩,⟨Z1815,(R Z5843 u120 120),Z1815,Z1815⟩,⟨(R Z2786 u120 120),(R (R Z6849 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4498 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5302,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z6140,Z2042,Z2042⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7233,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u16 Z576 16),Z4907,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1415 20),(R Z5547 u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2319 109),Z6432,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3540,Z7608,Z3540,Z3540⟩⟩,⟨⟨(R Z930 u84 84),Z5058,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),Z5716,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3879,(R (R Z7821 u44 44) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z244,Z4252,Z244,Z244⟩,⟨Z1170,Z5230,Z1170,Z1170⟩,⟨Z1850,Z5982,Z1850,Z1850⟩,⟨Z2847,Z6911,Z2847,Z2847⟩⟩,⟨⟨Z491,Z4550,Z491,Z491⟩,⟨Z1328,Z5438,Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z6206 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3180 u64 64),(R (R Z7370 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4932,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),(R Z5582 u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2337 45),Z6472,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3637,Z7663,Z3637,Z3637⟩⟩,⟨⟨(R u20 Z991 20),Z5101,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1594 93),Z5736,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,Z6725,Z2574,Z2574⟩,(R (R Z4091 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27966 ok27966)
