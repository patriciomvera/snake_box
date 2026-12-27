import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s30524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211649) (lf 57349) (lf 57349)) (node (lf 319523) (lf 123155906297886) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1130517868027969592) (lf 117111747289221) (lf 117111747289221)) (lf 9224444023324234301610)) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448785) (lf 882780300735184904) (lf 5436448785) (lf 5436448785)) (lf 17114783959)) (node (node (lf 44533509398537) (lf 6420169582758764707864) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996881045) (lf 1062934733606715404) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 108864805060676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 14429659287) (lf 8264916049926136627228) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 13288562758) (lf 1548349) (lf 1548349)) (lf 70925010329681) (lf 3359055))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7527136367765052981292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335753) (lf 108862053875782) (lf 14564335753) (lf 14564335753)) (lf 8523735147)) (node (node (lf 86321394720901) (lf 6420169578360718196752) (lf 86321394720901) (lf 86321394720901)) (node (lf 91276186993368266130636814) (lf 9371909865326282195008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 108861181181966) (lf 16309215443) (lf 16309215443)) (lf 140753999134936)) (node (node (lf 10134659219) (lf 6641602569237720039448) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270054) (lf 85221681463310) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777877) (lf 135254426697816) (lf 1777877) (lf 1777877)) (lf 3440925)) (node (node (lf 48932092846101) (lf 7896071240443822080028) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 16510050422) (lf 4362592287) (lf 4362592287)) (lf 942183) (lf 3178841))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 7046897703) (lf 9371954890327439704108) (lf 7046897703) (lf 7046897703)) (node (lf 59928820162629) (lf 118757658525784) (lf 59928820162629) (lf 59928820162629)) (lf 15973843152)) (node (node (lf 1171471) (lf 6641602564839673528336) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 85221278965768) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470319301) (lf 108861718052886) (lf 134704470319301) (lf 134704470319301)) (lf 141304358953199)) (node (node (lf 99516339626131) (lf 8264952076524132401176) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288703129) (lf 1130522263658627092) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 972867685371478052) (lf 2056415) (lf 2056415)) (lf 3506477)) (node (node (lf 7969822186296669536392) (lf 7084324430306089467934) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806208975238779568176) (lf 1130511269750145062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047258181) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 963875879145463872) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468587) (lf 9371864819434403758126) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 91268592222216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662517)) (node (node (lf 96217938911367) (lf 9371756716550672252944) (lf 96217938911367) (lf 96217938911367)) (node (lf 1990835) (lf 1130534357481406472) (lf 1990835) (lf 1990835)) (node (lf 65426915254295) (lf 101166210285606) (lf 65426915254295) (lf 65426915254295)) (lf 2105537)) (node (node (lf 7822230218758660702340) (lf 123155503644696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1130538756467507222) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 114356189265968) (lf 794719) (lf 794719)) (lf 3473729)) (node (node (lf 846763051944411276) (lf 7896017198347805163550) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 108862053597232) (lf 1614019) (lf 1614019)) (lf 7047274567) (lf 3211639)))) (node (node (node (node (lf 1138821) (lf 864770297789153296) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 7527055302971760164908) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 1130512371275055172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429720636300764741676)) (node (node (lf 24740957921293) (lf 5756068777307456864272) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 117659824472116) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432081) (lf 7969660049559096819724) (lf 14027432081) (lf 14027432081)) (lf 2023639)) (node (node (lf 10035389090457605750792) (lf 7895909108658213191704) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424759972) (lf 698139315632504846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 135253084520516) (lf 53332287348761) (lf 53332287348761)) (lf 3375377)) (node (node (lf 10671546503) (lf 7822203199355556839452) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 16846028880) (lf 4094074925) (lf 4094074925)) (lf 1585337444088922200) (lf 3162451))) (node (node (node (lf 9463472261) (lf 878296495940796446) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 105564659515436) (lf 11745419399) (lf 11745419399)) (node (lf 118760544960648) (lf 1130537660177088582) (lf 118760544960648) (lf 118760544960648)) (lf 17114718439)) (node (node (lf 112710479126669) (lf 7822122127965194256400) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971431) (lf 116561923440716) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 140747018862606) (lf 1744981) (lf 1744981)) (lf 140753998905528)) (node (node (lf 1220629) (lf 7895981166252251250712) (lf 1220629) (lf 1220629)) (node (lf 1107989973884518550) (lf 1130534357884059662) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101272217) (lf 17180917864) (lf 15101272217) (lf 15101272217)) (lf 3359007)) (node (node (lf 10330573028832560988168) (lf 8265060165114212745244) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 828752501791981604) (lf 8523341855) (lf 8523341855)) (lf 106994141370981130044981282) (lf 3391835))) (node (node (node (lf 9597689991) (lf 864786790463569966) (lf 9597689991) (lf 9597689991)) (node (lf 7046832165) (lf 8264952088618760306734) (lf 7046832165) (lf 7046832165)) (node (lf 12249124497688531386436) (lf 129752774836328) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7986896979)) (node (node (lf 3154255887) (lf 8264916043329066860560) (lf 3154255887) (lf 3154255887)) (node (lf 4362477613) (lf 747682759421771784) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406084) (lf 135249997512726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099197104318)) (node (node (lf 99516339658901) (lf 7896071238244798824472) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 16845553686) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 828752498369429540) (lf 1728667) (lf 1728667)) (lf 3522863)) (node (node (lf 237595) (lf 8264916051025648255006) (lf 237595) (lf 237595)) (node (lf 11806492703664705568816) (lf 972868789379727398) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7852564549) (lf 3211625))) (node (node (node (lf 9731907717) (lf 13087801408) (lf 9731907717) (lf 9731907717)) (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 5436399631) (lf 118756383326216) (lf 5436399631) (lf 5436399631)) (lf 16443416757)) (node (node (lf 783713206245908614) (lf 105562780467216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93089501971846011145191444) (lf 1130481581190922252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 140748629475366) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 17044108140551) (lf 6641539521041959993372) (lf 17044108140551) (lf 17044108140551)) (node (lf 2056381) (lf 393243) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 7305793459875714990136) (lf 8523604055) (lf 8523604055)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 7822284265248361283614) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 118757658394672) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (node (lf 3557138469) (lf 95669054717996) (lf 3557138469) (lf 3557138469)) (node (lf 14564253893) (lf 107762542248004) (lf 14564253893) (lf 14564253893)) (lf 15906726061)) (node (node (lf 42334217805837) (lf 6641512492847125954576) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 139650057355316) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712273) (lf 9396092940) (lf 1712273) (lf 1712273)) (lf 17249001717)) (node (node (lf 114908697043081) (lf 6420178589958019465240) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 747682759824424974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 135253218738246) (lf 14564384981) (lf 14564384981)) (lf 3490065)) (node (node (lf 7895918115861830975622) (lf 9371729701549977747484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 16846094424) (lf 12953559213) (lf 12953559213)) (lf 9445746397716005191888) (lf 3391829))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 112161729380396) (lf 3288653861) (lf 3288653861)) (node (lf 630859) (lf 114356189265947) (lf 630859) (lf 630859)) (lf 140203773452463)) (node (node (lf 112711552835717) (lf 6346391609265000529936) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780147877691534) (lf 139651667968076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 9932505108) (lf 64327403610181) (lf 64327403610181)) (lf 2056435)) (node (node (lf 29138736029701) (lf 7084333434206809341976) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825639449) (lf 738675560972320788) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844098957338) (lf 747687701318516772) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3490079)) (node (node (lf 119307280507029) (lf 116558702215196) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114341567) (lf 972867689868099620) (lf 17114341567) (lf 17114341567)) (lf 1925351) (lf 3539291))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 10134610055) (lf 10134610055)) (node (lf 3825606665) (lf 7896071250339426730030) (lf 3825606665) (lf 3825606665)) (node (lf 112713566560397) (lf 138005084799080) (lf 112713566560397) (lf 112713566560397)) (lf 16577880275)) (node (node (lf 3154370575) (lf 7527055287578597376016) (lf 3154370575) (lf 3154370575)) (node (lf 11215908654132681342992) (lf 1130504670667014152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 101166076067876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1729453183866765376)) (node (node (lf 117110136316053) (lf 7896125281440327368728) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 85222217875478) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 828753594659766310) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 1269907) (lf 7822203200455068467230) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 1062940781927301158) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676901) (lf 3309933))) (node (node (node (lf 1138699) (lf 963886874261880899) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449698319) (lf 738665108900970504) (lf 7449698319) (lf 7449698319)) (lf 69826975260759)) (node (node (lf 26939175854093) (lf 112159850332176) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 1130494775330652172) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 14496235568) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 87421443301523) (lf 7895918118056491204636) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 12349300792) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 972885278631592004) (lf 8523603999) (lf 8523603999)) (lf 3162439)) (node (node (lf 10551960982613777399822) (lf 7822338308443889827870) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940561512599404548) (lf 129752774836272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16577781927) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 878307490654584856) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 7822230229749414133804) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 1130534361507938372) (lf 14564253833) (lf 14564253833)) (lf 15906480301)) (node (node (lf 112709673787531) (lf 83572547584016) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060971) (lf 7896161332227578953792) (lf 61026184060971) (lf 61026184060971)) (node (lf 102158438002440724053245970) (lf 738667307924226060) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17248985305)) (node (node (lf 114358941237388) (lf 7895918115857467949080) (lf 114358941237388) (lf 114358941237388)) (node (lf 16577405095) (lf 1130504671069667342) (lf 16577405095) (lf 16577405095)) (node (lf 14564384921) (lf 130855843250256) (lf 14564384921) (lf 14564384921)) (lf 3408153)) (node (node (lf 48929945346069) (lf 8264952078723155656732) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 16846258284) (lf 12684992669) (lf 12684992669)) (lf 1153045214430691536) (lf 3408215))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (node (lf 3825606695) (lf 9371900847131911159852) (lf 3825606695) (lf 3825606695)) (node (lf 1679437) (lf 1071971068778758224) (lf 1679437) (lf 1679437)) (lf 17248936145)) (node (node (lf 7527046280383705464964) (lf 7822131135164449013776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 139652204838996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063486623812) (lf 118757188632596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 115457138711704186634747998)) (node (node (lf 83418980840614172431630340) (lf 95667712540696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515701) (lf 1130504671472320532) (lf 1515701) (lf 1515701)) (node (lf 2056413) (lf 747687705076613156) (lf 2056413) (lf 2056413)) (lf 3457321)) (node (node (lf 119309428007049) (lf 123155772080156) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 91269867372582) (lf 12819226783) (lf 12819226783)) (lf 8929278100447367282850) (lf 3440993))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606016802824) (lf 7822338317239982850094) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 8117504253868195217548) (lf 78074452492296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1675403390463279188)) (node (node (lf 87420906365063) (lf 7084360451406527102992) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482931) (lf 1130522262853320712) (lf 1482931) (lf 1482931)) (node (lf 65426915254355) (lf 11006705700) (lf 65426915254355) (lf 65426915254355)) (lf 17249067233)) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1130517865746268182) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 972868785957175334) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 9371729702649489375262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 1130537658029604902) (lf 565315) (lf 565315)) (lf 1099008066820014244) (lf 3195253))) (node (node (node (lf 13624254603) (lf 14362894422) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 105565196386356) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879407054862) (lf 972852292208689160) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114783987)) (node (node (lf 44533509398543) (lf 117657408552976) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447573) (lf 891797947766325260) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 17180917808) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3449251)) (node (node (lf 10671562903) (lf 7084324429206577840156) (lf 10671562903) (lf 10671562903)) (node (lf 1400987) (lf 13154345028) (lf 1400987) (lf 1400987)) (lf 17114587351) (lf 3375437)) (node (node (lf 999903581552459926) (lf 116558836432926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369609413) (lf 138005084799024) (lf 15369609413) (lf 15369609413)) (lf 7449976939) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 878285499884830736) (lf 548871) (lf 548871)) (node (lf 352291) (lf 9371954882630858309662) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 138001058168888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941613)) (node (node (lf 24740152582155) (lf 15033983072) (lf 24740152582155) (lf 24740152582155)) (node (lf 103915460010125) (lf 9371864822732938641460) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223377) (lf 891787499989942280) (lf 6510223377) (lf 6510223377)) (lf 2089207)) (node (node (lf 10035244958226898321416) (lf 6641530511643681980440) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702859460757) (lf 1130533258238197772) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 114362363281476) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 10671546515) (lf 94568469331996) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 16845946950) (lf 4362575925) (lf 4362575925)) (lf 70925010280529) (lf 3408207))) (node (node (node (lf 1409392645) (lf 10469531676) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 7822284272944942678060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118761216065732) (lf 138001997692998) (lf 118761216065732) (lf 118761216065732)) (lf 8523735087)) (node (node (lf 95117487743109) (lf 6641530507245635469328) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 123158187999296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 114358739402766) (lf 14430134419) (lf 14430134419)) (lf 140753999134904)) (node (node (lf 14161191059) (lf 7084324427007554584600) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270038) (lf 137998239596558) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564368537) (lf 140751984918616) (lf 14564368537) (lf 14564368537)) (lf 3473693)) (node (node (lf 10330428896601853558792) (lf 8265006121918684200988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 16846340214) (lf 8523358271) (lf 8523358271)) (lf 843843) (lf 3211609))) (node (node (node (lf 2617434119) (lf 918841537910636588) (lf 2617434119) (lf 2617434119)) (node (lf 7046750217) (lf 139649520484396) (lf 7046750217) (lf 7046750217)) (node (lf 44535388872717) (lf 138003205652568) (lf 44535388872717) (lf 44535388872717)) (lf 17181819088)) (node (node (lf 1140973579) (lf 7084324422609508073488) (lf 1140973579) (lf 1140973579)) (node (lf 4362477615) (lf 698134917183275016) (lf 4362477615) (lf 4362477615)) (node (lf 121510599237781) (lf 114359276273686) (lf 121510599237781) (lf 121510599237781)) (lf 9445881521099734106334)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 85222084116500) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 90166933192740) (lf 1826971) (lf 1826971)) (lf 3359023)) (node (node (lf 972878684850667656) (lf 7527046288075924013086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 96718788228421268288241712) (lf 891803996086911014) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7852630117) (lf 3195235))) (node (node (node (lf 9731907719) (lf 963877535526600768) (lf 9731907719) (lf 9731907719)) (node (lf 11611234443) (lf 7896161322331974303790) (lf 11611234443) (lf 11611234443)) (node (lf 5436432455) (lf 9127198728) (lf 5436432455) (lf 5436432455)) (lf 134706483601589)) (node (node (lf 711647915559436422) (lf 7527136352371890192400) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 1130537656016338952) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 114360350015526) (lf 65426781003847) (lf 65426781003847)) (lf 17248821441)) (node (node (lf 7822230220957885309060) (lf 139648178307096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548467) (lf 11007123492) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1153035862406725680) (lf 8523620447) (lf 8523620447)) (lf 3506497)) (node (node (lf 990878240020267148) (lf 98966650126366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 138001997414448) (lf 1630403) (lf 1630403)) (lf 7047274535) (lf 3228023)))) (node (node (node (node (lf 1204357) (lf 878307490117713936) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 7822203208151649861676) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 936856485035114564) (lf 15503909063) (lf 15503909063)) (lf 1639370194860736556)) (node (node (lf 42333143965709) (lf 5829855753602429288464) (lf 42333143965709) (lf 42333143965709)) (node (lf 846771849111306380) (lf 9371909858729212428340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 9395634188) (lf 15101206733) (lf 15101206733)) (lf 17114783987)) (node (node (lf 10035389090457605734408) (lf 85772107743256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759956) (lf 1130485979371716622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 114362497499206) (lf 53332287332377) (lf 53332287332377)) (lf 3408145)) (node (node (lf 118208171532423) (lf 7895990175650529263644) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 14496235547) (lf 4094074909) (lf 4094074909)) (lf 1585337444088922192) (lf 3195219))) (node (node (node (lf 10000343173) (lf 783713201077731358) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 9371810775139363586092) (lf 15503581351) (lf 15503581351)) (node (lf 118761216065672) (lf 1107994368239648838) (lf 118761216065672) (lf 118761216065672)) (lf 16040911023)) (node (node (lf 112711552868493) (lf 8264843985735028801552) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 9371900864724097204300) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 738668407435853838) (lf 48933972369477) (lf 48933972369477)) (lf 140753864687800)) (node (node (lf 29139004465171) (lf 8264916047727113371672) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1130538755930636302) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 135255768875116) (lf 15101272217) (lf 15101272217)) (lf 3408159)) (node (node (lf 10330573028832560971784) (lf 112160655638556) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581247) (lf 882795697320525860) (lf 1581247) (lf 1581247)) (lf 1892581) (lf 3440987))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 3825508361) (lf 98967723868206) (lf 3825508361) (lf 3825508361)) (node (lf 12248998395249496195084) (lf 138004547862632) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16577896691)) (node (node (lf 25840603750411) (lf 94567664025616) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288702993) (lf 1130494775062216712) (lf 3288702993) (lf 3288702993)) (node (lf 8117540287063797563540) (lf 7674737329858134196246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9408965512754617893054)) (node (node (lf 117108525703317) (lf 8265006119719660945432) (lf 117108525703317) (lf 117108525703317)) (node (lf 499755) (lf 738675561106538518) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 891802893152731172) (lf 2056395) (lf 2056395)) (lf 3244337)) (node (node (lf 253979) (lf 94568603549726) (lf 253979) (lf 253979)) (node (lf 11806492703664571351088) (lf 1130522264866586662) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 6778560549) (lf 3309929))) (node (node (node (lf 10268778629) (lf 1144021520621748288) (lf 10268778629) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 9371909855430677545006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747471) (lf 9127657480) (lf 7449747471) (lf 7449747471)) (lf 134705544077493)) (node (node (lf 783713206178758790) (lf 9371810759746200797200) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 10403020812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 12348489776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3219847)) (node (node (lf 47830836387863) (lf 7084261378811794538524) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 1269808) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 936849884542795832) (lf 6376054815) (lf 6376054815)) (lf 3227973)) (node (node (lf 1302559) (lf 7896071241543333707806) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 138003205521456) (lf 55531042086981) (lf 55531042086981)) (lf 16040911047) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 9371729710346070769708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13356277897) (lf 138001863475268) (lf 13356277897) (lf 13356277897)) (lf 130307900154029)) (node (node (lf 81000834017446539126980612) (lf 7084234350616960499728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 7822338327135587500096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 130851279847436) (lf 15101206673) (lf 15101206673)) (lf 16577896665)) (node (node (lf 79724123619464) (lf 7084261376612771282968) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416606375) (lf 1130494775464869902) (lf 12416606375) (lf 12416606375)) (node (lf 119311441764505) (lf 140750776959046) (lf 119311441764505) (lf 119311441764505)) (lf 3522833)) (node (node (lf 1253401) (lf 7084360458003596869660) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 1269864) (lf 12953559197) (lf 12953559197)) (lf 1153045214564942040) (lf 3424597))) (node (node (node (lf 11074117765) (lf 954849988058832926) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 9371864818334892130348) (lf 3825524773) (lf 3825524773)) (node (lf 15772262603) (lf 114359612014672) (lf 15772262603) (lf 15772262603)) (lf 1144045712696983726)) (node (node (lf 112711552966797) (lf 6420178585559972954128) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260774) (lf 117661971955796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 101165002326036) (lf 48933972254741) (lf 48933972254741)) (lf 2056427)) (node (node (lf 46732801155093) (lf 7527055291976643887128) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 747682760227078164) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 101715094462601) (lf 9371900838335818137628) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564847) (lf 90170356203556) (lf 1564847) (lf 1564847)) (lf 1990887) (lf 3318163))) (node (node (node (lf 11208351879) (lf 864790088998453300) (lf 11208351879) (lf 11208351879)) (node (lf 7046897713) (lf 8265006131814288850990) (lf 7046897713) (lf 7046897713)) (node (lf 121509793800333) (lf 1130534364192292972) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243)) (node (node (lf 81604190059559036492267526) (lf 8264925050528321617936) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 882790748243132424) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 108862657576996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105599)) (node (node (lf 99516339626117) (lf 112160387203096) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 137998776008726) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 91266444820518) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 1269899) (lf 7895990176750040891422) (lf 1269899) (lf 1269899)) (node (lf 140750441922748) (lf 1130533259983028262) (lf 140750441922748) (lf 140750441922748)) (lf 16443547845) (lf 3342701))) (node (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 7527136372163099492404) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449665551) (lf 7969732104954111623176) (lf 7449665551) (lf 7449665551)) (lf 1684415537856004182)) (node (node (lf 44531361898509) (lf 9371864802941729341456) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 85221546786828) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 852016) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 10268893331) (lf 86871887822876) (lf 10268893331) (lf 10268893331)) (node (lf 1466539) (lf 16845832248) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 972886378143219782) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 86441664369572064459407374) (lf 112160789856286) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565910645915652) (lf 138004547862576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15503777959) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 954846689523949592) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 7896017206044386557996) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564335813) (lf 1130537660042870852) (lf 14564335813) (lf 14564335813)) (lf 130307497500845)) (node (node (lf 95118293049483) (lf 9371630615761105649680) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 116561118134336) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 82472901722126) (lf 14430150867) (lf 14430150867)) (lf 17248985273)) (node (node (lf 114358941237384) (lf 86871619387416) (lf 114358941237384) (lf 114358941237384)) (node (lf 16577355927) (lf 882790748645785614) (lf 16577355927) (lf 16577355927)) (node (lf 15101272277) (lf 135253889826896) (lf 15101272277) (lf 15101272277)) (lf 3424537)) (node (node (lf 48929945346057) (lf 98966515908636) (lf 48929945346057) (lf 48929945346057)) (node (lf 864795044384964764) (lf 15973179502) (lf 864795044384964764) (lf 864795044384964764)) (lf 876645) (lf 3424599))) (node (node (node (lf 13221798021) (lf 1144021518340046878) (lf 13221798021) (lf 13221798021)) (node (lf 3288653833) (lf 117659287601196) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921925) (lf 1130537660848177232) (lf 44535388921925) (lf 44535388921925)) (lf 17248919761)) (node (node (lf 7527046286980976582794) (lf 86871082516496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959233624260750) (lf 123159664394326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544182333624451366932) (lf 140747421515796) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 115457138711704186634616894)) (node (node (lf 86321931657363) (lf 9371729699350954491928) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 1130512368053829652) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 8781397866791225835556) (lf 1810587) (lf 1810587)) (lf 3375405)) (node (node (lf 828746454143238280) (lf 139648446742556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 137999849750566) (lf 17114325167) (lf 17114325167)) (lf 1876069) (lf 3473761))) (node (node (node (lf 13356032135) (lf 918839882200670272) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786848186376) (lf 7896125293534955274286) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 8707800064226900869260) (lf 81372987424776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1675403390463279156)) (node (node (lf 96216999387271) (lf 7527082309176361648144) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 85221278810120) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 135250937036836) (lf 48934106587159) (lf 48934106587159)) (lf 17249067201)) (node (node (lf 6641530511650192507012) (lf 9371900836136794882072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 352283) (lf 1130522263792844822) (lf 352283) (lf 352283)) (node (lf 14832738461) (lf 936849882931986480) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 1279055281468424212) (lf 7084360459103108497438) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 581699) (lf 138001057775664) (lf 581699) (lf 581699)) (lf 1892455) (lf 3277173))) (node (node (node (lf 11476787339) (lf 1144031966183538774) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 9371810779537410097204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879004368910) (lf 74773770403848) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577880279)) (node (node (lf 26939175837705) (lf 123154966773776) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 936833944040112140) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 12348883000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 118208171548823) (lf 7527046286976412385308) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 16845930564) (lf 2056363) (lf 2056363)) (lf 14967038111) (lf 3391821)) (node (node (lf 999903581552459918) (lf 9371900839435329765406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13758931077) (lf 1130511270958104632) (lf 13758931077) (lf 13758931077)) (lf 16040960235) (lf 3473791))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288798419763216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 139648580960286) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1130537659237564472) (lf 1630279) (lf 1630279)) (lf 59930162339885)) (node (node (lf 42333143932939) (lf 17046683715) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884133) (lf 7896161325630509187124) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 972852293282758664) (lf 53331750395921) (lf 53331750395921)) (lf 16577781975)) (node (node (lf 10035389073414974177288) (lf 7084252369413516525592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 1071941932861472780) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 118760409858116) (lf 53332287348821) (lf 53332287348821)) (lf 3293453)) (node (node (lf 118208171532435) (lf 9371720694350722990108) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 13959299099) (lf 4362575917) (lf 4362575917)) (lf 12987084341976450662480) (lf 3457359))) (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 7896071249239915102252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882010476680) (lf 1130533262130511942) (lf 972891882010476680) (lf 972891882010476680)) (lf 17114718443)) (node (node (lf 112709673787525) (lf 7084252365015470014480) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 9371954901322555981888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 130851414065166) (lf 16309182611) (lf 16309182611)) (lf 1153056760913395896)) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 1130533258372415502) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564368537) (lf 15972810856) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 10330573011789929414664) (lf 105563585773596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228243487) (lf 747687708499165220) (lf 4228243487) (lf 4228243487)) (lf 942187) (lf 3277145))) (node (node (node (lf 4764917767) (lf 11543273516) (lf 4764917767) (lf 4764917767)) (node (lf 3825606693) (lf 7084360467899201519662) (lf 3825606693) (lf 3825606693)) (node (lf 59928820162573) (lf 1130533263338471512) (lf 59928820162573) (lf 59928820162573)) (lf 17181802704)) (node (node (lf 25840603766799) (lf 7527046280379342618640) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 10402988040) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206597) (lf 118757322850326) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099734106302)) (node (node (lf 117110136283283) (lf 7527136356769936703512) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 137998642249748) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1071946878650023972) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 972878684850651272) (lf 7822194193255813709854) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11806492703664705601592) (lf 1130512369261789222) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7315693637) (lf 3309923))) (node (node (node (lf 10268778631) (lf 12885426211) (lf 10268778631) (lf 10268778631)) (node (lf 15772000427) (lf 116559910174766) (lf 15772000427) (lf 15772000427)) (node (lf 7449747531) (lf 101164197019656) (lf 7449747531) (lf 7449747531)) (lf 16443547861)) (node (node (lf 783705509597364358) (lf 7822284257551779889168) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 1130538755527983112) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 11140923430) (lf 47834326425623) (lf 47834326425623)) (lf 17248821441)) (node (node (lf 1237015) (lf 6346391615862070296604) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 11141341222) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 118754235842608) (lf 6510338079) (lf 6510338079)) (lf 3522881)) (node (node (lf 990895282651873428) (lf 9371756724247253647390) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663171) (lf 114359611818032) (lf 1663171) (lf 1663171)) (lf 7986864231) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 918841536031588368) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 7895990184446622285868) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 1130517868833275972) (lf 14430036103) (lf 14430036103)) (lf 1639370194458083372)) (node (node (lf 42334217707533) (lf 6346364587667236257808) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674276) (lf 123157382692916) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432081) (lf 101164465455116) (lf 14027432081) (lf 14027432081)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 9371648634557661675544) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 10403037198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937112) (lf 118760544075846) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3440913)) (node (node (lf 14429708439) (lf 8264925057125391384604) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 14496784472) (lf 4094009373) (lf 4094009373)) (lf 1585337444088873040) (lf 3342675))) (node (node (node (lf 11074084997) (lf 878297595452440606) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 7822338316140471222316) (lf 15503515783) (lf 15503515783)) (node (lf 118761216049288) (lf 1130538759688732742) (lf 118761216049288) (lf 118761216049288)) (lf 17114718383)) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 117661435084876) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972369429) (lf 1062927584633159694) (lf 48933972369429) (lf 48933972369429)) (lf 1040507)) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 9933119508) (lf 4362543157) (lf 4362543157)) (node (lf 1777817) (lf 135255903092846) (lf 1777817) (lf 1777817)) (lf 3440927)) (node (node (lf 84122774184073) (lf 9371864809538799108124) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 891802896575283236) (lf 12953575599) (lf 12953575599)) (lf 1925349) (lf 3473755))) (node (node (node (lf 11208302727) (lf 11677319203) (lf 11208302727) (lf 11208302727)) (node (lf 7046897701) (lf 7527136368864564609070) (lf 7046897701) (lf 7046897701)) (node (lf 12249124497688531386380) (lf 130852286480488) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662547)) (node (node (lf 2080497675) (lf 9371720687753653223440) (lf 2080497675) (lf 2080497675)) (node (lf 35737416605713) (lf 85221278351368) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 91270471270436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105473)) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 747682760361295894) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 972867686445547556) (lf 1663131) (lf 1663131)) (lf 3326257)) (node (node (lf 1286299) (lf 9371720695450234617886) (lf 1286299) (lf 1286299)) (node (lf 106115624304824) (lf 91269867831334) (lf 106115624304824) (lf 106115624304824)) (lf 16443613413) (lf 3195245))) (node (node (node (lf 10268844169) (lf 13690830915) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 7449698375) (lf 135249057988616) (lf 7449698375) (lf 7449698375)) (lf 1103514964915290292)) (node (node (lf 1187857) (lf 7822338300747308433424) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 9396248588) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 13153894448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260675)) (node (node (lf 47830836371475) (lf 7526983236581629083676) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 1007664) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 972878681561825336) (lf 1040479) (lf 1040479)) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 10402725936) (lf 46734412128261) (lf 46734412128261)) (lf 16040911015) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 783709901133471768) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 7084360466799689891884) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335815) (lf 1130533261996294212) (lf 14564335815) (lf 14564335815)) (lf 15906676941)) (node (node (lf 86321394720907) (lf 7526956208386795044880) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 112163071557696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 135249326424076) (lf 1728595) (lf 1728595)) (lf 17249001657)) (node (node (lf 936828446616682632) (lf 7526983234382605828120) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819308711) (lf 85221681004558) (lf 12819308711) (lf 12819308711)) (node (lf 1777879) (lf 13959495760) (lf 1777879) (lf 1777879)) (lf 3277077)) (node (node (lf 13745439023113) (lf 7527082315773431414812) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 2056296) (lf 12685058221) (lf 12685058221)) (lf 1153045214564942032) (lf 3539285))) (node (node (node (lf 13221601413) (lf 963877533244899358) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 7896161321232462676012) (lf 2617548809) (lf 2617548809)) (node (lf 13758980235) (lf 114357464531024) (lf 13758980235) (lf 13758980235)) (lf 17248936173)) (node (node (lf 6346382602072256233604) (lf 7084261372214724771856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 9371909876321398472788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 108861583835156) (lf 64327403610133) (lf 64327403610133)) (lf 2089087)) (node (node (lf 29139004465157) (lf 7822203197156533583896) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526453) (lf 85222083657748) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 7305658340891777351716) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 119309428007063) (lf 117658213859356) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564831) (lf 1062939682415673380) (lf 1564831) (lf 1564831)) (lf 1892547) (lf 3375457))) (node (node (node (lf 13355835527) (lf 954862082686738484) (lf 13355835527) (lf 13355835527)) (node (lf 7046832137) (lf 105564793733166) (lf 7046832137) (lf 7046832137)) (node (lf 130305886822541) (lf 1130537662727225452) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138)) (node (node (lf 87420906365067) (lf 95667175669776) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187603) (lf 1130511267736879112) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 114360215797796) (lf 1761367) (lf 1761367)) (lf 17249067233)) (node (node (lf 117108525670533) (lf 9371864807339775852568) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 1130504671606538262) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 7674674288259443916838) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 1286173) (lf 8264925058224903012382) (lf 1286173) (lf 1286173)) (node (lf 140750441922744) (lf 1071947981182058534) (lf 140750441922744) (lf 140750441922744)) (lf 16443547813) (lf 3285391))) (node (node (node (lf 5033271307) (lf 14228676692) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416781) (lf 7896071253637961613364) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879407054918) (lf 747672308155727880) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1684411689229664342)) (node (node (lf 26939175854089) (lf 116557896908816) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 137998104920076) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 16375513136) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 118207768879251) (lf 9371657643955939688476) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 13153894427) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 1107999865462128720) (lf 17114603743) (lf 17114603743)) (lf 3260743)) (node (node (lf 855771350710796430) (lf 9371864810638310735902) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 130852286480432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1108016365720617126) (lf 3383707)))) (node (node (node (node (lf 7158066364012550996100) (lf 963853888912908312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 98967589650476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027366537) (lf 1130538759554515012) (lf 14027366537) (lf 14027366537)) (lf 1067481769849749676)) (node (node (lf 112710479093899) (lf 5829873768000938803216) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 9371900858127027437632) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 90169483231246) (lf 16309199059) (lf 16309199059)) (lf 16443449529)) (node (node (lf 114358941221000) (lf 9371657641756916432920) (lf 114358941221000) (lf 114358941221000)) (node (lf 16577257623) (lf 1130511268139532302) (lf 16577257623) (lf 16577257623)) (node (lf 15101272277) (lf 140751448047696) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 48932092846103) (lf 9371756723147742019612) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 16846274670) (lf 1564735) (lf 1564735)) (lf 827459) (lf 3473751))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 1105927) (lf 1105927)) (node (lf 7046832167) (lf 9371909854331165917228) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921869) (lf 1130538760359821392) (lf 44535388921869) (lf 44535388921869)) (lf 140753462198480)) (node (node (lf 7527046286980775231620) (lf 9371657637358869921808) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 139652339056726) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 6789140490831622602772) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 115457138711704186097745982)) (node (node (lf 99516071190675) (lf 7084360455804573614104) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581241) (lf 936833944576983060) (lf 1581241) (lf 1581241)) (node (lf 1827027) (lf 828752495148138532) (lf 1827027) (lf 1827027)) (lf 3391789)) (node (node (lf 972861642219094152) (lf 6420241643651337650206) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325151) (lf 1130504672680280102) (lf 17114325151) (lf 17114325151)) (lf 7315726437) (lf 3490145))) (node (node (node (lf 1122313) (lf 918841539252813888) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8265060175009817395246) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 82472499068936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13724904574675183108148)) (node (node (lf 96217938927759) (lf 7822230214356251344912) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 137997836943368) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 140748495257636) (lf 65426915254343) (lf 65426915254343)) (lf 141304358772929)) (node (node (lf 7822122132367603810436) (lf 117657945423896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1007659) (lf 85222218334230) (lf 1007659) (lf 1007659)) (node (lf 1826911) (lf 972878680487821360) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 1279055281468424204) (lf 7527082316872943042590) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 614467) (lf 107762541953072) (lf 614467) (lf 614467)) (lf 7449944167) (lf 3309941))) (node (node (node (lf 13624270987) (lf 15033172003) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 7822338320538517733428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 1152996279987863560) (lf 1712209) (lf 1712209)) (lf 2023667)) (node (node (lf 44531361882121) (lf 139647641436176) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 85221547245580) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 135252279214136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 10268893319) (lf 7822194192156302082076) (lf 10268893319) (lf 10268893319)) (node (lf 2056347) (lf 13288128539) (lf 2056347) (lf 2056347)) (lf 17114587295) (lf 3457357)) (node (node (lf 8191210140077751713934) (lf 117658348077086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 1130512370469748792) (lf 14295801989) (lf 14295801989)) (lf 16040943819) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 878297594512916496) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 7084333445201925619756) (lf 1351843) (lf 1351843)) (node (lf 6912925767) (lf 891820488761327684) (lf 6912925767) (lf 6912925767)) (lf 1639370194860933196)) (node (node (lf 24740152582149) (lf 17047249022) (lf 24740152582149) (lf 24740152582149)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712333) (lf 78074720927756) (lf 1712333) (lf 1712333)) (lf 2023655)) (node (node (lf 10035389090457605750796) (lf 7526974227183351070744) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 6936804533563976614036) (lf 1130534357749841932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 130855037943876) (lf 48934106603545) (lf 48934106603545)) (lf 3293455)) (node (node (lf 14429642899) (lf 7084333436405832597532) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 13959913552) (lf 4362575901) (lf 4362575901)) (lf 1585320401457315920) (lf 3539279))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8265006130714777223212) (lf 1368103) (lf 1368103)) (node (lf 114362498449544) (lf 1130534361642156102) (lf 114362498449544) (lf 114362498449544)) (lf 16040943791)) (node (node (lf 95118293082253) (lf 7526974222785304559632) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 139650862661696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 135249460641806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135256306548920)) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 1071941932995690510) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1843417) (lf 16509747304) (lf 1843417) (lf 1843417)) (lf 3522845)) (node (node (lf 10330573028832560988180) (lf 9371810766343270563868) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341871) (lf 90170355744804) (lf 8523341871) (lf 8523341871)) (lf 942147) (lf 3359067))) (node (node (node (lf 4765048839) (lf 13087637548) (lf 4765048839) (lf 4765048839)) (node (lf 3288637449) (lf 7527082325669036064814) (lf 3288637449) (lf 3288637449)) (node (lf 59928551661581) (lf 1130537661385048152) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395)) (node (node (lf 2080514063) (lf 7822194185559232315408) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622097) (lf 738675560167014408) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470204565) (lf 130851950936086) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099733975230)) (node (node (lf 86321931657349) (lf 7822284261949826400280) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 1130537656821645332) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1153011673150652452) (lf 2056403) (lf 2056403)) (lf 3506479)) (node (node (lf 1269787) (lf 7895981169550786134046) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601584) (lf 1130517866820010022) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7315693605) (lf 3178857))) (node (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452171) (lf 9371900848231422787630) (lf 11745452171) (lf 11745452171)) (node (lf 7449747527) (lf 114358336749576) (lf 7449747527) (lf 7449747527)) (lf 16443547829)) (node (node (lf 783713206245908618) (lf 8265006115321614434320) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579221) (lf 698136016963354636) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 135251071254566) (lf 65426781003799) (lf 65426781003799)) (lf 3162371)) (node (node (lf 17044108140563) (lf 6420178592157042720796) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548443) (lf 16845684774) (lf 1548443) (lf 1548443)) (node (lf 778327) (lf 140746079141936) (lf 778327) (lf 778327)) (lf 3547567)) (node (node (lf 990895282651873420) (lf 7527136360068471586846) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1728707) (lf 138002668585008) (lf 1728707) (lf 1728707)) (lf 7986798663) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 963877532305375248) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8264925065921484406828) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1130522266879852612) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726093)) (node (node (lf 24740957888517) (lf 6420151563962208682000) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062944631225090188) (lf 9371954894725486215220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843409) (lf 114358605185036) (lf 1843409) (lf 1843409)) (lf 17114783959)) (node (node (lf 114908697059465) (lf 6346391613663047041048) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 738675560569667598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 130855172161606) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 14429642887) (lf 95667980976156) (lf 14429642887) (lf 14429642887)) (node (lf 12953559221) (lf 14496522328) (lf 12953559221) (lf 12953559221)) (lf 123710025179345) (lf 3375445))) (node (node (node (lf 13221568645) (lf 864777994370547742) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1130522267685158992) (lf 1663051) (lf 1663051)) (lf 140203773485231)) (node (node (lf 112710479093893) (lf 9371648630159615164432) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 123158993305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 82473304375316) (lf 46734814781461) (lf 46734814781461)) (lf 2089211)) (node (node (lf 46731190542357) (lf 9371720692151699734552) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 16845537300) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 135256305746036) (lf 680011) (lf 680011)) (lf 3473695)) (node (node (lf 101715094462613) (lf 7896161312436369653788) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 1130512369127571492) (lf 12953575583) (lf 12953575583)) (lf 1876163) (lf 3490139))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (node (lf 7046733833) (lf 7822284274044454305838) (lf 7046733833) (lf 7046733833)) (node (lf 114912724082829) (lf 138004682096744) (lf 114912724082829) (lf 114912724082829)) (lf 16443662515)) (node (node (lf 2080497671) (lf 7084333429808762830864) (lf 2080497671) (lf 2080497671)) (node (lf 4362477585) (lf 137997836484616) (lf 4362477585) (lf 4362477585)) (node (lf 9002984002601856041108) (lf 11006246948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 70927023611969)) (node (node (lf 117108257235077) (lf 9371810764144247308312) (lf 117108257235077) (lf 117108257235077)) (node (lf 1007677) (lf 1130494776001740822) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1071946878650482724) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277107)) (node (node (lf 1302683) (lf 7084333437505344225310) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 137999850209318) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676933) (lf 3244397))) (node (node (node (lf 684626317392527492) (lf 13691805772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 9371954891426951331886) (lf 26941055131661) (lf 26941055131661)) (node (lf 5033746447) (lf 140746616209416) (lf 5033746447) (lf 5033746447)) (lf 2023543)) (node (node (lf 9346855575561) (lf 8265060158517142978576) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 738675560435449868) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 13959299120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3285391)) (node (node (lf 10256777027746147745798) (lf 7822131141761518780444) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564827) (lf 2056240) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 891820485338775620) (lf 778271) (lf 778271)) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 9371810767442782191646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115702338) (lf 16845176880) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 16577781959) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 864774695835664408) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7527082324569524437036) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382921) (lf 1071964473856475204) (lf 14027382921) (lf 14027382921)) (lf 15906676909)) (node (node (lf 95117487743115) (lf 7822104113566684741648) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 9371864829330008408128) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 140746884644876) (lf 5839167571) (lf 5839167571)) (lf 16577667257)) (node (node (lf 936828446616682632) (lf 7822131139562495524888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416508055) (lf 137998239137806) (lf 12416508055) (lf 12416508055)) (node (lf 14564384921) (lf 129756331606096) (lf 14564384921) (lf 14564384921)) (lf 3277079)) (node (node (lf 31337759301653) (lf 7822230220953321111580) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 15838961772) (lf 12685058205) (lf 12685058205)) (lf 1153045214564909264) (lf 3359063))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 116559775957036) (lf 7046750245) (lf 7046750245)) (node (lf 1053954476615417994) (lf 138002668781648) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040960209)) (node (node (lf 7526974222789667537028) (lf 7526983229984559317008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260750) (lf 123159530176596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 114359142055956) (lf 64327135043605) (lf 64327135043605)) (lf 70927023792239)) (node (node (lf 46732801187861) (lf 7895990173451506008088) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 137998641790996) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 7969741127546529169444) (lf 1810635) (lf 1810635)) (lf 3326245)) (node (node (lf 101715094446217) (lf 9371909845535072895004) (lf 101715094446217) (lf 101715094446217)) (node (lf 2089151) (lf 1071946881670430756) (lf 2089151) (lf 2089151)) (lf 1925315) (lf 3408225))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (node (lf 7046897673) (lf 9371810776238875213870) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898132676) (lf 76974940848136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157)) (node (node (lf 96216999387275) (lf 9371729694952907980816) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289920812058490978322) (lf 1130512367248523272) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48934106587207) (lf 118758262374436) (lf 48934106587207) (lf 48934106587207)) (lf 17249067201)) (node (node (lf 117110136348821) (lf 7896161310237346398232) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007679) (lf 1130511268676403222) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 828753597881057318) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 95668115193886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140750441906360) (lf 1130534359494672422) (lf 140750441906360) (lf 140750441906360)) (lf 15369543845) (lf 3482023))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588385046542) (lf 7969741112153366380552) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1684415537855905878)) (node (node (lf 44531361898505) (lf 9371900831738748370960) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 882790748511567884) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 16509747248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 87421443301511) (lf 6641602571436743295004) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 13154607172) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1153035862406922320) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 999886538786652302) (lf 7896161313535881281566) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295867589) (lf 138004682096688) (lf 14295867589) (lf 14295867589)) (lf 197919140266084) (lf 3408255)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 9371756731943835041836) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564237449) (lf 1130517868967493702) (lf 14564237449) (lf 14564237449)) (lf 1957999)) (node (node (lf 112711552835723) (lf 6346382602065745772560) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060943) (lf 117660629778496) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 9529851918) (lf 14295916691) (lf 14295916691)) (lf 17248755897)) (node (node (lf 1543675923) (lf 6420241640352802766872) (lf 1543675923) (lf 1543675923)) (node (lf 855785096216887446) (lf 1130512367651176462) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622493337) (lf 130856380121176) (lf 123709622493337) (lf 123709622493337)) (lf 3391773)) (node (node (lf 48929945329673) (lf 7822284264148849655836) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 16846323828) (lf 4362592303) (lf 4362592303)) (lf 876647) (lf 3539287))) (node (node (node (lf 1543626759) (lf 878297596391964716) (lf 1543626759) (lf 1543626759)) (node (lf 3825524745) (lf 123156845821996) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 1153035862407077968) (lf 42336231399437) (lf 42336231399437)) (lf 17181819116)) (node (node (lf 7527046286980976582788) (lf 6420241635954756255760) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416622125) (lf 139653010145376) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 7969732111551181389844) (lf 119311307530389) (lf 119311307530389)) (lf 115457101795695841518534718)) (node (node (lf 117108257235091) (lf 7527082313574408159256) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515673) (lf 1130517865612050452) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 891802890870849572) (lf 1827019) (lf 1827019)) (lf 3457325)) (node (node (lf 972878684850667668) (lf 6641602572536254922782) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 882796796832153638) (lf 1581121) (lf 1581121)) (lf 7852597349) (lf 3514795))) (node (node (node (lf 1677860873) (lf 954868679756505152) (lf 1677860873) (lf 1677860873)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 90169080578056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662549)) (node (node (lf 96217938911371) (lf 98965710602256) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466515) (lf 1130533257969762312) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 11140464678) (lf 48934106488855) (lf 48934106488855)) (lf 2105569)) (node (node (lf 7822230220957885309074) (lf 9371909843336049639448) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558540946620442) (lf 1130537656955863062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 101162049536048) (lf 6510338135) (lf 6510338135)) (lf 3440961)) (node (node (lf 103914386137229) (lf 7822230222052832739358) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 138001863180336) (lf 680003) (lf 680003)) (lf 7986815079) (lf 3162487))) (node (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 8265060178308352278580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223437) (lf 7969822176946659196936) (lf 6510223437) (lf 6510223437)) (lf 17114783975)) (node (node (lf 44533509398541) (lf 6346382606463792283672) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 137998105378828) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 140749837434936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 118207768879239) (lf 7895981168451274506268) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 13288824902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1843297) (lf 3490125)) (node (node (lf 303139) (lf 9371909846634584522782) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 936849887965347896) (lf 125908377247941) (lf 125908377247941)) (lf 16040943787) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p30524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37061d68dc08dd71abc3754d89839a3622093c1d1024d1956358865484d7082c13546c38d5e1b0a363c6af0d8d1b2635786c8845f0824117443787ca10da0f0c1cd03c1078e0e681e283d307340f44223840e088a10fc207043d0886103822088070f8420146018d661802253c3e7094d0876103821c83ef073c0fb41fd839e07f20fac1cf03e939ee1db8e08817f1abc05f47e582e2007217ac2f506fd0a562e084ff0fc90a3e14783650529393e34486a69b5f013c6ed47e5804e393a3b7c3b31b5d0ab610487e505520ab4189c31306fd13fe27f876e9cf315e46fb47a38ac61e8a73bc06f0012039273ac5fd0ee539062ad8e409ce71edc3c8c7f10f21393e1ec85c11c9d39c66da83c088130f6c2044e6f80b637621f9c3d907e5102626f84089cdb01e42a74e6b80aa376a25fc4bf0a9d1f363f787cc9cd3172425b865c88a709d42e2844708a5399e36c8e658aea16523aac7f50eaa0d7a731c3b10db60f4a730c6890649134e015806e899f133c29a84d28fd31a2427e47778ab2078a17cc7770fd219d2177c2f905de0dfa229c5f90c11114622984510a9d19e633c85b88f871fbc3e185a88fd31ecc3f446f38de61dba3efc7ed0fbd00861ec802107e5397e38f872a8cef09a41bf46738cee16843394e5d87b6179c26e84089cb70ef472cc57d03f1395e3bb84ff89fe17da72ac53f08ad13fe3d987ca89fb13f429e84fe9ca700e40dd45138a26394624d84fa9c9f12cc1f943278bce13a42044325864a0dac1934717800e0642188c7d50e2d0c361888363061939360bd857b09f5392e53c8e4987060e1450e4cd18a7214cc1db86c6898b1a0c262424b9c92334466c824b19f53346127825719a139266358c65049a317a723c20700660872722c3a10aca37fa721c12102b538e624785271c71390600b809d1b4d1cfe3eb873e9c7f097c15242258bae089271ec3b3063d38ee09081909c731b7c2cb4d9f854a1ab46cf4e378242058271ac6e107a916b62d585ad0c661902719c077017138be0a18e2e8b330eb46f045978b3214cc2cb4e318af613da717c5590795079e0e681e69c5b01dc05b4e2b893a1952714c7730fb31fbc3ec4e2780ee038a712c20b04c60072711c3ad0799004e00985b88fb71f543ed4e2185b20dfa70fc2090bda16e23f2c5ed009a08ba3a5c7e50e95387613082b08f271fac3c9473583fe1cd410943c3873e0f0a70dc38707890fc61ec83f08ee31fb43b84e199c32386c672823119b1386e124823d199938666678cf3046e337a326c6b10c99385e1ec85c107e11936326854e9c2b385407f80f11945385664380f9191d384e090815c9c2310c42254e0f82f615ec0fe40bf8afa0ef436440bb8176002405f4e0d890a041a6d2c3b51b4937fe6ff85889c17155c1fb84589c131abc2bc868f0d8d381e0e583a501a207c2702c4870c89380e1d886af0cf21b5c3634e018b1637fe1e38dfd8f7a1efc3b141f9839e07e26fdc5750d5e1b74375c3b10d911ba627781638df21cb20afc15f0016058a1ebc207005a175417e822287ab0f5c1b083d48bfb001437586e8881f17f421b405980b2103a6fcc6af0cf21b1c29e86548f47162c35e871b8fe61ed227ac7b900071fac38d4001800600043d1440f87c613d42f7840e9bef0eec3654df5867e1aa2262c3b70d89130626084c50a9d37ce170837e9be319a43534def85b20c823d2c03902c11bbe37787a50a191b2e35786ca9bcf0f84103803b00391f76130828a8de71bcc3ee4b2796522c9c2a747378f661dba37bc6f70e6d01fe0e9807e8f4714343d183f28c9f0bcc2ea864f0cd91bfe399858b0dfe1f02394cde70e5137b630f82b69bd711dc6d1c6fb0e5d1e166d187849b1315546c44de9873207923c0c7811bcf1fd43da4de582aa050c00e4de3827e053c00e4de184c20ada0f2c55903c9377e2ab84ca9bbb1b342c54ddb87c6103a6ecc3e30be6103a6e7c1cd1b9d375e1c983d29ba318646e847038ed61f943814dcd839a37326eac7f50f011c563ea87148f9f1f943e747698fde1da26e9c7b50f2f1fd43cb4dd1890e116a3cdc71f0f6d1bee37d87848e7b1fc439e46f98df21e6a6e7c55b1b9b0e4c0f347358ede1ecc39a4dcb872236e23d1c7690fde1e8a6c5c55b1b151b1635786c49b93073c0e980e29b8f09841594dc58102180c6dc4dc380be318a6e0c391079936fe1a08d8e85770ca41b982ba9b7b02bc0f34dbb841608341bf4db984c20a426dbc6fb0e1e041a6dac75d0e3f1fc438f47118ec6041c37ec6fd0e2107ee07081fa8ea31fc43a84db3892e13ba6d8c0b1042a0a4a6d7c2d91b5b09841ca837e9b570e5c6d4c1490795369e0f381e3072e05826d2c1cf02f207e2074c0c5193d039e073800f01d11d9637f87648e931bfc3a44d9f9b3e1af26d1c7d70ff536861528d9f8ff61d163eb87448e871fd43a14d9d824200726cdc1cf03f5366624d84cc9b2f1d6c6cac7f50e51364e3fe87318f7e1cc23f9c7f50fe536461b183209b1f0e3c1e64d8d878e1fcc3fa875a9b1707340598d898732079a6c3c39f070e072415f83c701121d8c0ee87258dfa1c926c2c1c9011207746c1c1070e3e1fc43854d818ac2162a0f2c1cd029607921e5c1cd03c90f261e58349079135fe0e4838703b535f60e58565074207ba6bdc43308ad35e630083790a9d) (ReplayFast.packedGroup 6 0x16227c0c4830ac23dfe7b78f7d8f36162a7bdc58d020e3de638987c09eef102c2114f75815e07a27b9c5450a7e13ea7b8c1f104ff1ca42c4427d84fe0d2c13e4f6f871a02240ee4f6d8ac615944f74f6b8102030408c4f69892e141c25e42b98776382215ac2b906da0ad27b3c14b0eed36fe1cb8dbe9ecb125c3c54f638db23d863168f5c9ea31a3c7a84f5f8296132a7aec3bb0d913d6e2aa8daa8ff31fe435d4f5981a23d5e31182a49eab02a40f14f538dbe164a6d0c6231b421afa7a0c3471e810d061c7834107a13d460c083229e9f0ea42b886bc9e9b15d42c94dbf829207823a4c2a50e9211e2328c3ad1b7d129e0918651094d399636e8e649bdb03046f64f4b9e8a0a927a4c34307a1087e2e8821e9e8f1a0c3634f458e621d1a7a1c3931df5399e24585531ccd3d061c983d09e7f1d0c1524f3d8152373a79dc6230d7d3ce62ba86d50b253cde3698f358c5a1312226c43108993cce29585969c7b08a471e46118c2e18442dc4f3187461aea1e1c32d078532761d58c9c9e5f0e6405381e10276051c0308e251e353cb60518f2c9e1714ac7854f2d812e0072795c2d906153ca629f845c8927124c08e4f278cde05941924f0b8dbe3c2a792c43108913c761cc8f1c9e471fcc35e4f21893e049a78fc2351aa51e5639387949e3b155476c4f1b814e0784148828b028e3c5a78cc28b1e2f17441114f1582920c2a789c3911dcd3c4624d84f89e1f029c0f04f0d8dc23c123dfc3470f7d3c2e24985969e1310c423c4f0782a20c2a782c34707a93c0e02480ea9e03186405582909dff368c23c4efd87560cf41e64efb87560cf41e84ee187723b8277cc3a90d76364c0f841f381a215bc356862308f21e0c3c386fb0eae1ccc3fd81f309ce1afa77bc56d08623bc277ac6230d793bce09681da9de31af43c284789ddf0ec436e83d29ddb055c1e54eeb86860f523acc7590ff93ba63c487fc9dcf0eb41e94ee5875a0ada771c5551af1154628e85509dc303743e245518aa2164a76fc0dd056d1d263a487869dbb1df43914edb8baa087a21bc4370a9d3b6605381e68e331c7c38c4d8f87560cd46c74ed7867a0f5276ac03704393b4e0b2866f06453b462aa8dcc9d9f15540f34ecd87560cec1e84e0d811a031416081f11c1a3b2e387872e9d9300b41104d9d80a23672763c57b03f1361625b8d848f63014c3d84ec587260f32761c75b078d3b062bd8d9a9d7f175c01d8e9e9d7b00dc2ea830504453aee3cc84ea9d73175c01d84028bff125c298426b8bfe09aa75bc12105f6058275ac2fb044510ce21986009d670b641914eb18be608ba141c2f705053abe3c987a69d5b0b641d983229d5714cc27d4ea98b560882753c3951b713a96055845a9d4705d409343f389660fca750c669099d0a0e141821c9d3f08bc111876f04413a762eb82229d37175c1104e998812137c377c6ef0ee939d608f8073004639d274bc04b036601ba73ac3db1cea102274ac02d04393a4e19581be9d230524230c3970ab60f2a22dc45b0a6e1182747c6190c811ec615787b089870ed419144bf898612fa740c5c11d0110260228408993b0cec1e647eb8fd63272746c4e31bb316243ab87b69b230b641834d4f85c238aa669c2690b711fae6c887ea898f131c20147eb8fd6334a21dc43b0f151fae3f5804d1bb135161d783d28fd71fac64e4d3b8cd213223f5cd910fd534d634f8d468e071714039802504ea024c38183f08fd733543f58d35009e34ea3f5ccd50fd6013c2358d4f1bb608f42f58d449d170edc1bf4e898b7a395a743c71f1afd3a161b281e69d0716f42fb4e8189fe1f5a73fc2ff099139f63e485f69c2f0eb41e84e118bd6376a6dec3bd0afa366a69dc46b1bb617ac69d4d4f88d6376c2f58d4e9b4f051409347d7804a1f5a6c8c46919a936162e483f29af30e4c1e54d4b875e07d26a4c2db024d34ce16f81268f671ecc6a48d33047a34f269fc55b03c534e62ab8baf8996151422c47f5867e0c923f8c57d03f91fbe21a807e8fdb2eb45d7854e85770ecc15d47eb9a9634d411e8d3e8fcf1d6c1e243cf9b220f3a137c26f05ce0d7a3ebc4431c2d1f5604a801c8f8b15dc6cd47bf8dc60f523dec55503c51ece3d98d43047234e23d9c24104a634c23d8c5ed045d1ebe0e68da68f5b0e346c247ab8d6635e2193c3db064d1d9e23f8e1083b707240ed41f1839607c2109c55b1b7907fe0ff821283bb07240ee41d78392075a0ecc1c903b10fbe1ec83ee87eb0f641fa41f3839607ca0f7c1cb03dd07b60e581ec83f70ee40fd46bf8d5a1afa35dc6ad0d751ae635686b88d7b1ab435e47338ece1cca393c7670e4d1c4e3b387128f131efc3c4477f8f7e1ef23acc7bf0efd1bd63ac86f48e9b1d643a646f18f661bc2383c7b30e0d1c163d987048efb1f5c3be47398fae1ce2387c7d70e1d1d4e3f587528eaf1fc43ab435f8fe20d7a3bdc7f10ef51e2e3fa878a85af1f5416b47a98faa1f9a3a7c7ef0e9d1bb63f686ec8dcf1fb437345a98f8a16a2298c7b10a611e9e3d585308f1b1eb4298478b8f4e14c23c4c7af0a611d5e3d4853089331e3424c474f8f161262376c78909310d7e3ab835e85af1d3c16b40058dda0012373c6e700091bc637880048deb1bd40024777839a1dda112c207044938ae3588e2a9c1f073c707440f87ca103a703c56f1c0d)) (q (ReplayFast.packedGroup 6 0x148421547d18ae207c23a6ce070e6f365c1e2470380b63ac22e5c31909f50fd659083f5186511162228bb904aa2f32222c23b04862fb21f8c43f0f150dd634084f684e3043c5b58aeb01e203ec58680491589043e5b5810f040e0824624410f86ea043c0ffc02d172609c45b5410f97260dd45b581d103a60074129824903fe01bc2d7810e83ff124400f410f96c62dc419b8222803f043c6198375021e2dac00f81ff0ba200b4111825306722ffa0ffc10f16d6092466a410f888a17e4087861f06ea0824381822703fe301c23483f083ff074c0e885f9041207fc00e8b6b021e1ec457580ff0a9a14ec1ba870308b2110c08c880c83ff11145b581ff0bf20dd408787b1005a09245878469175911165b581ff0bf20dd410481d103a60f8c00e802d04e309245b141ff8bf2153429d837504121c0c22c810f0f622dac575837903a20d9c0e98c110886009422283e3003a00b4015828b17662d0c13885cb03fd111659083f588d23082087cb8706ea17e410481d103a6043c016801d07c61cda087cb6b06ea17e4222854d0a7608243818459003e0de41b3828b0e9a0fd40878c1104922eaa087c069021d1d360e881d3003a16bc2db861c888b09b438284450e991c160168826888b150c2a484450e0a17cc1fa82711766094c5d483170632376c20c84fa888b1014222827108ce2eda3a6cafb04e2335239bcb8716fe119c5cd473596c609145b847058a9a150c29d854915f209c43f6470383a2074c1f0802f00391bde6248b6a8bf32dac5b2823d1725111657c846716090fc660b8b1b0f622efa1bacb9316d60954562429b8bf6387a13bc3e107c610a213ac1d1039a14ec2a4815d1cfe056a139cbe117ca11a458a401f803e2daa0ffc3e903fe1cd41f8410f81fe110c462401f972e09cc1b383790522153429d854904ee111400f8375005e00ac22f84cb00d2043c7d2829a821f09d42238a2d118a17e407880ff1612043c59e45f989662e32049c07301e2024a1bac2771589007e1b38379052209cc00f8277158a11140178b770a761534017845f005609d4223837508422cf407f806911890dd6210802f005a00ac1ba81cd12f631243d885f9124a04b40978a170cd228b22fcc0671c2a23121bac1cd12f60d9c29d83750a920c3c2688a17026e28b2222cac3005a0fd67d48aee84ef2bac00f827307ea09545908277055e08ec5e643f584aa0fd4608803b048f091c5d943f581f6071a0ffc1cd12f614ec2a48137025a28b449285230995071e2238702803f007c12a8b9280eb1f4439b83f0803f09cc2fc801f07d2111414d401f8bf22b0c13a8ac106ce0de4148827306de07fc15b8b9b003e15340e381cd0a76074c0e7845f15a6171422984470fa21f4c4bd89c30e0a1cdc3a683f501c6030414b80ed01260b4403a83a1070e15bc0f8872b0e3e1d5c25781da8bf309cc03481d3039e0de41b781ff01c60ada14dc29b007600bc563429b95a600b45d541ff853607fc5b145c78aca3dc20ffc1ff048e11161248ada83ff2bac29d854d04e600bc22f836706f20a4414d8b9b088a00bc0ff8bab088e282414e883d174907fe017824903fe111c60841ff8462171c01585f9003e0734504897b0c120b143e988c50dee019c41e81ff124a04b4599429b973614ec2a681d303a2379c22f8273005a0d9c1bc829105362b0c12a8afc8537074c0e782751052111c504883d01d60a6a41eca090a860dbc11785f10d96188c519482995a609546084445888a3e8c580444584e209d45da429b888a0a7c14d8bd4888b15342a1853b0a922c4414e8b2684ef074c0e780ea84e70d9c1bc82910a9a074429d81d304e62fc45798829174e09dc22f83e1003a08245dc823717d909de5d3827703a2074c41e8445088e2f945ee83e1003a08245dc841d046a2b32414c36706f20a44413c1d103a6210a139cbd106ce0de414881d103a6209c139827510862bba413cbd106ce0de4148883f0a9a074429d81d31f4e117c413883d1052043c56488438442081c2d7801c90830e841e2483d83a2074c4208843003920a6414844508822bda414cafb088e302a413c37903a20dbc0e981cf056220f4414801d104e2b9c4204829839e210c4148ae781a22c6c2238ae69f4f0d9c1bc8291107e07440e98de718912b267d38231048e2b227d3cba504762b1a624cc49049208f45d24c49976608c45e6410f821e37225e8c36706f20a4441f81d103a62f44624801d040e3e9a624c36706f20a4441f8bd118923e9e1188bb4989316bc110483f83a2074c104801d0b5e20fc6248221176931261248c48907f14ec2a683e108be20fc13988431f4e3ea61248afc9f4f0f842238fa58492304241fc5af07c220fc13a8843088e08845d5483f84422bba41ec1d103a620fc41e801c9f4709cc5774fa182d607b2377c4dd0dde397275fc5f300b63afa7cfc09103b93e7630786150b713b7623f809103ba3b742264f9b8b9e17342644f998af61a240c684fa80fb156403e80770a9e0da40f34ea182b23a827cbc48707f610b27cac185031600727c9c5630d5a07243ab410b8596017c0854f8984be03247c44f91876a15ec0c681f89543157c2b18aa09f1f0ed40bc81f49f1b15ec0bd81f68f3b11dc37d879c9f1715ec0bd81f89f130b047c3c3a70c46367a7c2c3b5031207d27c1cf6f0f36) (ReplayFast.packedGroup 6 0x83476e4da98c5a02fa0fdc395077236fc6d4809b015a14cc29c81fb1f8600726f6cf4f1bda1f425b5cb6f16d53ca62998f2896d72dac3b74fd3839e0ed40bc83230d0e3f46359826506fd3f3e1ca82170cce0c226d7c5711b5d1a3634681088fcb05dc3f24d15816634527e6c6d319513f2e10b866706193f2636984c49b6f36dc3974fc782e23c827e2c3a503e13f0e0e882db1b593f0633386a69e2b038478a4fbf842a05341864cc39982330c2338cc69eeb054c7ba4df785b207341cb814916660c1c2ea868b044237dc0198fa897a303141d28bd09f7b039c64f4fbb8e7e1c8a7dcc4870c3218f27dbc4871d1d3ed610a8e2c9f67191c1394fb19b3601dc6244293872a185c10b82929f5f015c1174fad8afa36927d5c14102a60072009c3b705b21b4c6fc84c50d063b643548e7b0c4a18a441e8321064614b40098e1f003606427d4c53303d13e9e6da83c69f4b365c1e34fa387ee116a7d0cd9703e13e7e1cf83a113a93e267ca81f89ebf36547034f518d0620f21fcc3f918413d2e1b9836506f2334a797c37306ca0c2278ac0df00393be609e801c9de70b7432a427384e62c9a6fcc2dd0cc237e2776c52d0d4d39e63408e789dbb0b6c00e4ed98cce1a8a758c5210d552ec62ab83f71762132274dce07074a3d2a68ac55b03d1301e0a88c068dfb050400e468d8dfa1d8a345c3bb0d5e1a343458cd299c7345466a823719c539d61e58e7503cd334e6dd8cd306fd39fe16382cd141d39d601880b89cd3079c1e580311c65390636986429c2b0b741bf4e0d87c20f8c2114daf818a07c26c2c37f1b7609942dc4bff872a2ffa626c217051d31260fc8d9b00a20392620cd97078130ce01a8402984310b46d78422982f0fdc22b4c11818e15bc0f84c0b842a0a3a603c3f70a46133a5ffc28d05db0bb41bf4bf58afa0ef43654bf182ae07a25f6c3950ab602cc0f482fb051d18c631885b897d303245f2c48102112c062ac8b0097c314b4354444d890211325d3c521174d2f763b283c497ab148c7af4bd18ad607c25e6c3a103e12f261cc80b305212f0e3178432977f18b431f4bb9876a0dfa5dbc2650c012ed6399882897670e5c1934bb18a8a115a5d6c151099d2eae04081e697530ccc6754ba787ee133a5d2c33307912e6e2dc868704560c825cbc37305251a1e33e86870b71130e16c84c297270e5c1e54b7f872a2dfa5c6c48116ed2dfe10b826105192dde046810a96e3189c31585b896cb0e947064b6395b63cba3d1c6ad0f4501f60e6807c96bb0e3476e4b5180123902573c55915cd20fe2af883e898f016c2634b4d876e3d425a5c47f08992d0e2b68f88967b15ac7d041c781e2071a59ac5711df12cce1cb8f1487e70e2c7794027804e0fca376c3df0dd91d3e1ef874e89330f7c24c42d7840a0b5a598c38d1f3d2bee2b88afa964f009c6c24b2187323b62193c5591dd90a0e0198282808b01141934213839a084a0fdc1cf03f52c6e1c981e48073174c01c47ed87c61fb258ac03b1d35089601d8224961f0ea46ca87f3161d2c461d78f8a961f15c457d81ef0cde059427d4b099ce23e7a582c3c51b6a3e7a580c3cb03ce01dc6f24afd82aa07a257dc3a90d752be633e86871f392bde2ba83b70d8d2bce2a9848b0b212bbe1c282cd07812bae36785630b112b9e0ab866909992b6e0538dbe8dd71b6c3754ad381523d9a566c68306452b262af8588958f18b4562c6d3017d1ba637481ee958707c4765810895830e5c0f24a2d8ad605ac0f74a098a1216324abc5770dca1652448c58910871c6c35d483f8a0a36ca41ec57d077a1b1a414c4310a61209e6fe858a8fe305e41da831e8f3b0db41b0861905211cd634086a48e0b156c0f346f781160772379c3bb0c5a1b1233cc4e30ead18de2b786c70d860e7430f8eff03e117e633f86788b9b0ef42be80bf0d8e18a433c4501877a1fc226fc5cd0535131e2f98ddb0af612ce1da81f8888b159c24b879d09d90a162e88285044100e601c84c684eb07440e9827487eb0fdc2164013802a004a143c287112204bc4514287826e04cc4444275840e00cc00e4247972e007c2228247007a043c02d801f048e00f4087844500a609d412a8b21184211cc2348c4d0c6e30ca13ac01f088a091c01e810f00a62f8458a847308d22fd431b8be4848f091c5f6824f174d091e12a8246803f007c562403d806600f2139c6f31cd108060c081be83ff06b4037403d8ba20a1c110401f83fe2d94026801f16d6043c01e873483ff007c5b8823916d5007e19f801f03fe01340258b4d16a208f45ae41ff803e043c01e86f7062e2d2c5a8824916b900f61438704803f07fc1008275040200f4037801f021a1bdc0b281d10a8615240e98209063200741f185010fd609cc12483f484eb013437b42018ba208841438200807b00f40888201821e01342fc403d883a05942a1853b0a9201bc2108417007a012402684f904ea132c26f88270ba20884143820118222d0c61084b31881080610085e3047a2c545798be917c239d459a48278a9214ec265854302ca13e44138829107a12cc5d88237188120f66108237175920a65d582371821209e5a182371661137e2a4853b0996150c0b284f917922f0c5df8b330967137c259819912ad20361bc8367039a074c05b80bb00660a323f6c1d103a6082402d801c8fa7))) (q (q (ReplayFast.packedGroup 6 0x3dc6314631a0261d6a13dc38504f518be31786309c27384c81b5051861600dc184504f856e0acc0298e26a09b15c41d481ee8fa30ea43e8445f8aae117c2a284d0a09714b4216504986662bba823d037005a0c1a822c267013a1fba821c12903d14106287849b207f0fdc6ef503d831238f281dc1530437086c1864bdd97ba1af2105c20b04120aca81cc2291c7a014415a5037860e406c11050358a5a10aa819c2d90cce19845cd46778d6619da818c49b0a1e155c1fb84c8a05f11f4320502d8312060c00e502b8aae366270ac6b11c2940a601880330619317e6358c61046e317a813c3bd1f61409600380e484d701ec13550239b6600a400780b49eeb156c1cb8f74a0430e141e3501f8e5a407600181a68dfb2ecc1cb81cd0ab63a441098b510dfa2e4a305c3b50c15055e334855902ad3b4e2b883a91b2a1fcc7694f47876e3d1a80dc3070baa0c2a80ac3a70192188c2b6848108621d225dcc2d9177139fe73f901514a53fae2b585071fd5055e0ab8d989b4315b46d050198102373a80bc7fd0d7d3bce77986a2a02b0b1c1608a26a0271fcc57d501180be06aa807c6d71ea136662888d98a01b15ec0fe434187621b6c1a04fbb8c3e3f227abc25f1e3f0e9c0648f5693030e946ca874303e20a942ae89808e4b1c943fe4d539f7609e267dc24d1aa5334e669832299130ec46444ce18c521b12257c625095d31962a3853909952fc65f88c6519c2090c67d4d43890231ea698cdb507891ba624b856b0dd131ee06481068e331c640d54c7598ea350c78f8c7a98eb31d4121824f1a613bc62b68ef0a0170e1c804c12f03b5401e024804d056140160be8e3c85e70dcc179828ca0070b3c1628a5298eb31c411b8c74a00304bc7b44fff88063ae47fec0350515183e1ca82150c1d3fee006801b02b90f461d783d09fef022c0ec4f3b8a7e026c03f4ef38cde3cea250c4a10cf619847794feb892e1ba27f4c51909f91eae1d487aa863f0b6418f4fd383f201446cd4e77872a054c05681e09b6700a40374ad19b5a2b441298adc9b5b2b3c5ed825717dd334e2f88053045d322636b83d097e32fc4120823f18d52fc6672825718c10bc6178837e972f012473b4b7f872a08540a9830696d70b6434183209303187c36442a7854e2a8c1a189808f5709841588dc70182187c3d587d0966708ac15943cd875e0f324c0c2a715461b8415383d5154521fe015830c8f57364c7a74741877236b239dc61716fd183e056828a8c1b141c6d9460b8d120634191460182ca07e22ffc55917e10a9e16782a68a930b647e7876f0d621522153c339054e2ea44b0459b9e6e2afa2a6c7b1064110f673881d6885f18342cd860a864f187c74742a7854e0e8c43f8883085e07341cb8149064e28fc1c282cd1fee0d1416c8b33060e199c330820f087a29b41d98b9b0d6616c4669443d84be3fa439d8278864f0b3c1a2842f02923f2c1cb8d15155e0734441887f054e0e8c16c83271fa62ccc1838ab7140219842a48a6d1b5e031421e872f0d9a1c3c0f08081007a041c23e86448a930b643b783b30d662e6a21ec57103960e8c3568daf018a1cbc6ca8733166a1c3c3a2875b0cde0f1c1e4834b0542089c11f8325020604240c0843d0bfe2aea29dc51902f606fa217cb9713722dac51f82cd070e0a9c1d1842f1fd61c7c3ae83c70d9a0ecc16c8345110621fc7fe83030cce19845b88b9b0d6609a41bf85490a76150c2a682470c061eaa217cb9716d628fc166834513720e1c15383a30d5a3fec391871f0e4e1cfc3be875d078e2604366874106ca0ecc16c8345110621fc7fe86670cd2198455b8b71085e2e6a257c60f086510be4dc8a3f011203b421786030c1e09f405d824d192110be4dc81c90d5a10cc300863d155e02ec217847d0ada20a4225852d095612bc6444ffd868a3fd629686aa8e830ecc16c8089110621fc3a0830b060e09743338661041e2dc45cd827d0d66180c7fa854d0c013fee7b78a3e972f26e45b58a3f059a0d1415383a314da097c16c8b971fd336543a18daf14021fc4113862305453726334815106191d0604481c90e8209e4107830705a61d545cbc71d1edd1d063a087251edd2dae5cb82cf16d52e5e1ca834513720e1c441887f054e0e8c53682c705b23f3c7e98a011b5e03143958d950e621c7c3ad87fd1fd61bdc1e38aaf0d9a18640ee8081172e14b40e24b978ae20174561847d08b6107c354863d161b19bc30f86be85530e545cb8306854f0a9c1a28fe901da2afc1dd82d905521a0c4dc832302fa05e450083a11822031c3958ffb0ede37245864ffb947e3fe638f8f6e854f0d1416c8abf14da0edc5a68683058e0e7c55d8323064205e41138a01018a2f443978d950e8a1d6c15082a70696187c1e386cd09893fde040808d03d2156c5574df781821eb2345c619051d173605f86250b990aa616c81cd072e3fa41d9837f0ede052419b83071666175455f88830d160c841548df69feb0c1c1bf820f04ba09e27f9c0c71b6d3fc67d386f69fdf397c37b4fed8112322a7f5c12903b53fa63578abe93030f04577838713013f9e1c386f69fcb187c3378bf49deb15b477a4fe3809201440de4bdd97ba1ffa7f0c17f081a13f27efc75b1fbb36546084fdb87423042769cafb1da607ba7ecc5350a8a117a7ebc52d03813f563ae83c6841b) (ReplayFast.packedGroup 6 0x16e21f7c5c3096211041f751338bc2178c5e251318b8216fc60d512f9cae1022896c6cf1e61385e37083431c2d44ae1c981e0a25313742f38674999b317c12782431999405e2b883a71c0e188c3989016a03b04bc80e900888a70e842b28e00888f031c24190ea80eb281c67c4025888e009403a84529f4f3e9c6bf4f398aa63ce2893c2c9078144068808f309087158c42151258aae1322891c1d922431e6c2c3511f9ce6161a7c4c3af1f1144761f98e5f145941ae83583c88d8b0eec362511b8422335288cc5210845443e1c581da9f8f0e9c4484b6b86722daa009c33900252f562ac8bd496a307345a84ef5870e443a1e8c39307a12f0e09f8fc6894b09a45e14379874e3bd2171c2e309490d9e1bc82470c060d9c14841f3875207ca78dc3991e35445e54e850b129d44361c3910c9e47158c79185889adb0f8c1048d6ca22b0e340ee511383021fa2888c7251afd443e1c68a289b930d146e4510d9a620772751c13d1d45442e2b185650abe27fa884c0c521c542fe2b185651179386e1d08a2c9acb0e8470d4d37818a3f1263fc7b70b1502d60078007016931e62f985b898b329942828a688b9f2a6c2828a9e81fb27f428289f881f3159438e871f1b2a1edc0f880f90b1503ee85f80fd18b203ec643445587521e8a080c4550b9d03d669b80f518b20404651425798fe359463c82571ab9176633382170bb1441e2b18e00a20b0e1c7005103871a076a880d0d70ff9210e421858a9e473c8c3da50ff858228aa509c2c7059a284a87ec36b1b3543ee0a481c4a1f337f41e450f7888e323a0aec12302b93ed61ca828d1f6a0a42715ceb9084d0bb663a82ed17de2b3c6d6c243177533ce1d187a295a32b446d645ff872e17fa16dc49f05b5337e6318cf30486337a16ec2dd1c552ee60e78bb8960b0e345824ad195a2094412a8c029f7f3eac1e542f3872a08547df82f3060d439e1c381dc9dbb439c1678edca1eb40a47194ea389463a8a6b6c5f31f3931fe63f825104a6321263fcc7f04aa35b2879cd97204143c64d38a97011623aa4a4c949128e142454c49498a1614144a450efa1de25642848ab2a1df142c282895c9613233446b82bf11d50bce1ca82f291730e341648b089117222c28588b89123158c44850ed872e08341858309040e3eaa86ec55b08ad404e458889d166222da7cdc08b12c93be62b286ff03d9369e4e08b3112d50296052801c85b70b6c6d34ec98ba23b22751c2db1d4509fe2b2827f03d9319e82980b681eb34dc07a80f918cd3b7645882c921cd38ae3318e2a9d173e6c30e4d85872a36126acc7910971315e0188ef898671c7c5984a4d874a29322e7c5cf186503f607a80f118ad03de1c38385130503be07e80f7191e03bc63340f781e603dc62b4d4d8e5207ba07ecca3190e03f462c4d37993e404c6774c778aca09fc0f742f787423e82176c2f705d931ce35782d91d150c7e18f8c73046e093c63b4c7398e6090c69b431f9a9a321411a8d5880a30144029831e940f43745034dbb872e07346dd8edd06fd435e3bf858a940f435c50382cb119d437616790dc8e0b02a438248b3916626f416388b091670afc16688b2a1d715941d090e98b161ca40f850e793820b2c45a50e58e6e07c2871c3a50b8d43861cf90211395437e29a81269ee315941d08f70a1bb0b0c16488bea1b70e1446550d98abe13aa86bc2c5057a230a6f6c7f31b2a09841d98deca1ab156459050558cbe4152869cb311b6a4082501c3a30742280a868c291006e3c5a867cb15043e391c22d50cd82fa08a419250cb9fbe2bba864ce471daa0782863c14b03d143162ac81e686370c6c1bf50c38ab2132a860c0ad028e078285fcc8b18c603bc64f50258012409285ec009000e038a85dc02d00dd42762b680c9213942e60608f8ea14f156c0a390a69e0f19a478350b782fe01240e14f898af63e2285ac029037534561cc8d14a167031c0834afd8ab20e640568afc9b5f0e9c6d750b187223bea857cda3210939462bd8e50a0cf0ecc83350ad8422333a855c75b204142a6094820f05d1429e05781e2a14b05e40df50a18cf64282851c67b0d0a1842850c6851f390a8e35f866f0545427e12f82c1202935161c98d44979318645e4509d8c464212659c12d19653fbe7f78c1081cb005c00880e4a1031a04840509b8e4642663878d42a0b70e2c096905b07e5425e3478512a12b00c40ad50938e3a36548384bdd8d9a3c4a190c2e1064119561d18bdc894b129432a5091802e002c05b508f9b2a1fcc6f643f58a420fd27f8c3871fe1423638f9060a117001c2015089865e34c41f950878a321a2435442a386b20b4c15150858862120423c508385be0c8a840c5111ca141fe1c883d2a0d741ac3ad507d82d6069a388c711079141ee0638b3ca0f30d8c1915077876a3b021e7c3ab0dae1a0c1e750758db60f5280ed01d0e4141ce3698f5084d70aac13542a38642089c1514cd380ba04123f8cf8f02f2334c3f8507187523042834c5d120d141be11482b0a0db0b8432f8e2aa0d736543e85069805a088a833cd950fe63b4c1b98deca0cb1a240c08e610e063fa27d1c4871f45418e81f85451c1541861c5813703b537b61d48deca0bf00ac0ad505d80763a7282dc7210ea60ba282cc04901c9415e005801100dd415633285b8a0a700cc0188306a027)) (q (ReplayFast.packedGroup 6 0x12408680771c4e01bc6f387e518ae049a17dc46916510bb62338ae0853b37c482e42958e4a0de2139ceb5099906de02e837b06fa0dc4568825505d906d63e98eb8835b119c62740218c0611f400085c30042016e2f58640804300845ce84671705008600085c30bda06d2000c00108fa008402e81ad036e17cc02d8ddb0483145421641b7804206d617d913a804306b41038021036a06dc56f85d118f244e20ffc23d159506de0db8b9907c61acc35882070ba231e42dc85eb17ee08f45eb41b7840e07fc60a85d118f206da0ffc5dd000217042fb87c90ed21f5c027802d07c611f42a5820703fe00f42e88c790ee507fe1b48539160607fc2358b24836b00841f1800108fa152c359837b0d620dc429c8547040e312c6098add007a174457f8c790b722fbc2218bcf0bd603fc62782b3053a234420c840b00da08e46218a5b1266300c28381b509922962010c021172a2dec20c8241009e081c63c85d50be6376c72785410a8e0c5c2e54241800211042de860307c611f42a586b30d6214e42a382070c8217ac2dc85d504822eec5ec8419179613241f784b103721dac2cf87cf0c8a1b8430482c9152509062f1823d17f206e420c8bea837306e41f7402180420f8c00086b30d62081c56e8ae115aa16f42f584410b72175457182411d061f243e387690fbe0fbc56c86070b4a44e42f5805b1bb61354278867515c9090656e85e30bbe2b2c572831915a107fe08680771c5a01bc00e813b079506e63b487c91d050086301861f205e00060008b89004206e41208c22837300840008c23171200845f7805d15a208ec1398bce80432e2414a8020804f012c0ff4021800200845c1841715a100860108417159e09cc0dc4021804216f40008ad7004e1da43e485f70bbe44cc18c8c2c852b00041218b89052a09cc17dc2551b590a5602e8ad0836b1ac42ea8ebd036909ce2a085470be6016c18b83191bb6105427d41ad80022e0a013c001181214e42a383d718522c9c59d81ad08421322010c001004e302461285d117c6308c1398ad7005a088c172825317fa0f5c17d8c2900422cea139cc23048709545f14027840e009c62585d118f22fbc5e7823b0483105c56e4027840e090463c85d1082e009a120cb6f037308f45b341b58d3a06d2010c5c1164e09cc3b485a11cf900060108001052a30dc2e085e117ce094c11e8c01178e0c6461e831717f62d62010c295037211042218021189600f457f402188120a540dc84430482090c01e80208487102414a81b90886090a0dcc409096e06e401e8aff08d2090457441b9896e102400084050eea2fbc57f846916461ec45e7823b04722b740dc8c028eeb102425b8243848211a42f08b250eda2c5c1298b1906320c5c5958b0b1d120112120c001080a1ec43b98241177609541298acb03722ef2120c001080a090c11e8241159e2f6c0dcc049021a06e485d477395ea08f457844b7852a12dc32c8bee896f12dc14a84090002191423484050cb22c8c3d88bcf084608e434f8c02896f0a5423484090ba219645f784b716461ec45e744b7852a00042a585390a8e08ec11c8add18060f5c75a8c5109a22d1425b8aa88edb2c8c58b823d1625102614a84670812314c01e8b07189e19662f08e808813180c0008640852b0a5460941b98372108a14ac001181a119c2348c19163a1ec40db402188d22ba2000c0210a0610140008428836b0bf4632866c804f2b7c12a8bf28003000475e83d7172a06d40138b3904a62cda0dac00107ae2d6a013c021172a178414a4001972a008428185470a7213242f091310002306c013840916be06d418b8bd9047a2fe20dac0010369009e3b98769004e2d1c0d681b5836a30120d6ceb505f606b42e8913f1da9000689885e1004244bc00086590ddf1bbc5de825317751bbe120823d17b5196632c8b4f047a2d4a32cc02d09223a5a0dbcbc1047a2f7a000c0212262178402681b7000210243ba87a90cb212c460e86472251196601686ef1d3100060109131036e01340168659062e2d845ab84b100021bbe0c9849100dd000626e80010ddd1966010850322621a9c0dbc5e100420c6418e81b708122d541298b52836f178472b402180422e540db8b728b93161c3da84ff9baa42720dbc25316dd06d61298bf8804300845d18697080a310c2f08c0f1886170429c8547092210a41eb84c9188e06b427f8b40835b00b417d81b720ae0582010cb91035a2dec34e8b49036a00842548eb7173e12dc597402180422d24210869d0bce172227fc4ff164d172618b85c915c6090c5ec45c98b82191c2fb87c90fb21962010cb49036a108434e8c5115ba172432380210eda1f6c32c84a9096e3adc5a240218b922c9c0108b4509523ada5a4cb950bce17042fb87c70ee201145a44bfb9cae01120d6cc43172206b456c825517d52e465fd8b90a28311b43c54bfb88422b425adcc1317f6094c5ef41ad805a303c2e085e70a72151c1eb84c9188e17dc3e487c70ed21dc4593804516822d6c17d81ac9d6b00dc75a513f86f60da489f454b8a9614e422c803d08ad44fe08882909653119c594513d840e175c63c913b979e08ec5f7513798f22b2c89b8adca2732b2c89bc23d159d31e635986b107c631e2303c7cd0c0d3ade01b8eb6a26b2f1c0238c1e835b06b471b45c38d661ac410383e10bae) (ReplayFast.packedGroup 6 0x148443c882110ea28b472f844295c3221c41c8f4f0fee211c38f91148ee30f941f0877090770f8441d886e906b0e445c3883495870e7c1e3483b9a0643dc68b480f9e463d3c40748358b420ab46e0482d825e3fda407c3a31061201e2b18565107520163da87f310723d3c443480380020dec1b4828c8ee3156c3b847d781c6220a359c0dd1b790fbe70d8d9710810dd61c38452862b4484830427787321f5a0d6c3b10dae3d02071c1ad07de038c1ba86b30ac2200c40788350906031c1d081f11b2a1ed457083a1062a09da359c3ef0d65200e07183ef035a20e4296855f07422b5c4098277018e0c5602e82cf1585038e1f781ad002a006483980e3062a200c4028f37105a03241638c9e900741cc00c801501c61f3c00d819107c6201c0b58803018e1a0c65084e9194d201e1f18cc1193611cc06380d1198e18b44034315862a140c1f790730ac206b43e7880f106a120c25bc0c707422b740f843158f9e41cc70683151072121c58343ef8da63d441f78825099220841f784c90f9e2c5c7fd84b68e3340240978718896f21d409784b6962f148420443ef89920fba1bac51906e92c4e2c38b0b8efa1eea1f7c7cf0da60fbc7a347eb84221faa1f7c57d07de06b2583c86f104211fc0d688790ee7142456e8e1a87df1dcc41c886f0aba0f8c1f0847f160e161c28183ee960f1ed46ca88211c3621e23b6c3bb0ed92c0e164902095ff37f41e24af588fe162a578c49115d301b408d4ae78a16161c3cd900895cb187c23a4ae3877a38220d6c869067a41d4434405b835a016a15ac6db076218b4379876d056a0c641b28c8895c3140c2c346b380321aca56fc5870f360fca56ec7290b0d2b661c98e6295af120c4094ad5876e0cf434190791df52b461d2911c959f1b6c1d88f4889e30cd42784acd9c0e10c4068847f1dfd2b2e0008e9e94b719bc3f6c3b502f23aca3efc6690a4a2eb23edc0a702311f5e0538db88e4b052c29287248d6715f435944f987c60f9c28c857b09f11f4e1cf83c08f2b08441648d3c897b41843ca84bc8f9f1b4c73d47c7857e1ea612f877581a23a6a3b9c3e507c2156c2468771815211623b6c62d056d0f361c7834307991dae2b781cb092e2ed470d47698ab602a40f4472587c20f9c8614609871e182238dc55b1ea91bbe16c83b715991ace56383bd1891197603681c48c8f36d40ed460985b20cd418543138e3e0c4a303c3af1e9117ce43a812f104117a60b2866f09f917863668f04849b09342c543158aba158c2b2855f0629177e1db8b6a8bb701b487d45d5890a162a27bc3e310d213dc43a850b0a0a2084889887889ef0f8c1f083e70cd234ec57384cf0a66209409481511afe208438e85090fe621e41ba84f7110e172e33785c38ac644b22e0c12f224516fe38d858483e710c424081f28b7b1b7c24785968b4b0ebc76044f982f613e22d0c3ad1c39164e2bb85550b25167e1dc8f8a8a9714cc1e545478722398a2a0ce73097513c61c78c8886eb15e41ba44c987c60f84296806d085112de43c88210036005441c819102d632ba25ac12f165a0f8c65a81c9090e110c65b871d08c61e2a221c12f07ca0f8480481d9071a02046e8884688830ee46cd441b88ce34b21afc203040a0d7a20ac38f1c2d09ce1d0827288130f8c1f083ef8922108a1bac3e307ce0dd218ac3e307ce20d41ba883a86271edc17642fb871e0f4a176c5610b110a761d183c484e70ccc1e2424d88fa3832121c727105108e618a831283ff04446d941b787263b9a0dac5770b2506b6124805b049a356a02dcd6b048a3582010c03b00021fb475f4001804206b40008c0117ce094c61b400180b600840d68c2f0002417417285c30bae2c5429c854705fa3ad461d84cd167e3ae425a8c370b7e3a3c2f585ed0bd2307c89a81b5187906b6000905d035a19a40db41ad8002016c0d685d71d6a14e42a384cd036f121c75c41ad80021074568405b80b600845c4405b88360002010c00100b6107c0d680010b8606dc01085f10ddd00860db8021053a00020dbc02100b600042eb85390a8e0f5c1394047867237c2010c001162a175c1f086b30d623ae40108e1f1f6d00860008eb9162a3edc0008eb900b6107c0108b15008e186462240478002016c20985c30bd23ae40d680210bb62c5402383d70ddd011e023861918a9011e2df85f70c321f1c6128bd31a561dc40238e5c836b191c72e8e290cb906b602d80210002175c58a85390a8e107c62581ad07ae3ad426686191d7106b602d800117de105461185d707c21acc3588c0304722f3c70f81ac80b7000402d81b5036e44f461141b7836a016c121800120ba06d410385d718f206da0dac00100b6175c103913715ad016e202847d08562b4423e86b300020f8435885d700b6387c34f864280b7000402d8405004211f458a8c4b0c3206d202dc00120ba06dc89c402188fa00042e1860300420bec02d8ad700420bec56e8acf03fe008417d80010bae0f8435986b11c3e0bb217dc0010b86105417d85ed07de308c5f1823d17890fbe17d8001162a180c1bd836905220fbc2e185ed08d21db217dc001162a180c1bd83690522102417d83ef8002417401d83e106ee151c10383ee881310542048c26882b104c00044098c06000458a837b06d20a44000841320ba00ec1f083770a8e081c2358b1f07df)))) (q (q (q (ReplayFast.packedGroup 6 0x13e612a823d18c10aae83089c481c70cb416483c8801b0aac44180e3001913de0948d7e88ab0de46c98e06849b0cdc756401b8656419a00ac2cf0791003600a852d08aa1ed415588830036221c367800d100e0932264cd7f053a04a47494455802a221c6ca8455099241c440944b589ce11b62388dd888ab003441c43e1859a4082006c015001a0f84441851f0b790f8600d845508da00342bf87d7002a18741f084b5110e20643ef832d10b1115622a882488db1154236882488ab1154006446d88da005427c887888db006c2bf87d7110e1b3c2bf87d70a06006c443855f0c3a13dc42c832d053a38343b1847d21ad0f8e1da8179066e3aca006c0150c3a0f8c155888301c613e435d84b510f221d42828d0d002a038c27c8633001a141424b8d1f171e2e2c2368dd88d7714b400a45c181ba3e3a22ac72500290f9e2b486ad092e16143da87f30f2e1aec35c84eb06aa4502155c03d002b187400a8e390b82220a00ac2ab07ce0054281861d09ed0f9e41080e30036005428183e307ce142442c888710f20e0c197856307460f143ad87f30b8a44b441c866f1c61005630e886908aa005440982cf10422e943b1877f15d5212e3da88318fe60de240ccaeb1bfa0a7232cce870f6d17a606e83b91bc116de1c185b68b8b36543f98d7d0bd244b22dbc32f0789102619c8ed285df188c791424587723b7a0c8cf711c8a0a7c791401b8c3a21a200ac2ab0c3a0f8c1f080e3048a21ac00a8491084e006c31182ef1095006e00683e307c2343c6838d191a4a171432c8c92802b124456b861d1062206400683e3003600540c8886302d6330a122c851048a1454204424581c616dc3da8d951042091441c485181c6221c36783a309222c1c791862310a20bbe06e82ee8b6f038c30e84b50ac2162c2c4847d160d0a761c3829c85df16dc00682ee908f017c084433587560cd230ec61d10771b848584835814e0a2a402c4910c8517562b185d48c3b201433c8f0d0c3a11f44108813104a211c7b7808910171c8c387810a900b124430e47b3871a402219ac3351d6519e61c98efc848b221c43c8233875228b205cc7b30172091412482311aad02e605c823319f518d637086a887a31b841e846338ac6157c43d461d801a1b8432145c5821a16da177c2ef1a3211cc65145b7801a0bbc2338469194916d60608f7a8b5f41e464e444387263272012c5c500490f963708d4486870e9c31180c91de10bbe00683e31a1632842358d0e855f1b7c2ca400d801a0aae71c8882846f000414540b99aa208dc6af40b78ade42bc703403d8a5616f2006c03d055e00342e0861f08aa21bc05b85631632162c591885d0f6a19e483b8dd50182421205bcb19101500363708f05001900668578c10801b038c2db85b50c660f941d782af10de0d0c01e85b70b5e02e4006863520fe1872006c019001a02dc41d40b987ca0ebc0e782af007a006c0068019072635147628635088602e473a912b0a6614e42ac8d9b02c20aac1774443875e073c2d7800d100609841468bff04450f961f2886f08aa158c071861f10090f9643784550ac60d0c22180e307c9203e1c986cd1dcd110e366880f10410abe1a184550ac621bc15784430b821b344108ae1101f20945838adf1dd62162221c86f08aa0d0c30f883508862c8c1dc8b17160e203a591cb190f460ea4418483581c616dc2da8633106a2c7e37081b6900b20142c548358c3e1154437803d16322c7c1a180e30b6e16d400680190f460ea441c86331712037408c811b106a02f258fc03d10de11542b1861f0f46162c1d483a70cf220c44258ae981ba41da407c86f08aa158c01e861f0b0a1ed433c87f30af6203a157c86f08aa187c58c85b50b6e038c3198ae9055e0374060886f08aa0d0c01e861f164a19442d7800d19de2c8c58f4b258ac620c442e87d108623bfa591c231048a0d1c6aa4b1f84463352574c34315d12c7619d8dc096331b3c6794ae18d9a3d0a437c03d08fe21ba56bc5151c191dc66208e1a8b83038c25a445581c6221a1a1c0e3110e170423e861f08aa0d0a33cc6ad0c3e1ed43db87f31baa1af435c83550746217443184310cf211d21a1c5630d5a0d0c01e85c108fa187c67987a30b16217441883550f6a1edc3f98dd50d7210c423c84750eae0304271907710c517ce2b186b88b83038c1a184b488af142c2e0444381c616dc2da86328687124431c803d10263bec43785af001a00641c88393071e02f41108847104a216404882cb0422326201ec487007a1b3422180e3096a191430c800d0b5e088466a88470422016c1a1885887cb1b342db85b5036e18ca01ec44307ca0f8422b855b090e437422c86351ac635dc124803d19a9115e22180e30c3e0f941f088870ac6121c41287a30b160d241d487b710721c7c0ee81db0102116429985571b4a17ca221c3e507c211f4221845721ba116c3b88ad71d4a209456b80810a66038c30f85b70b6a2b84319844181ba110258bc0dd1b352c1e2818e0c8ee3110c2c0c6cd1c09110e221847d15ae1dc441244b5910e1b3c43444438c32110c25a80e30c3e221c423838d0ac611f41f183e10846140c2c48f831e461edc40983a70e3e21440ee80dd0102046225ac58108fa075470685150a5a148443c882110ea3fec24b84b48887038c23e888710720ea470685150a5a) (ReplayFast.packedGroup 6 0x17e2373c20910a1184610486108d0f082441245fb84121a1a2eec2091041175e10488128b730824403454b84121f5a2a2c2090fa9133e10485b8803b082400e44b182a2148c210cb990a8a40fa20ec1e103c60d8420dc53303f1105e31187a887af0ccc45c42af87062f6a156c3a71b3d0a16244811c85070e5c38241b183621ef2140c36f0a861b2212ac32d117108f62938596840f1fcc6ca8571040e07ba11cc57709160aba103cf2715f507fe58a8037099d071e55886f7137506e636788fc8367190c2fd8644809b081c00e82670e2e3aa4117403b823e00fc37340258a9607e2010c025004231b2012c03b1a4d0086693841b004234ac20e8ce71a4e2e845d1802d1d9233dc142828104a608e467e40219a4e00846848cf704aa08f4124825318da339c66d8cfd009a32540e38025194e1ec4696404d87ae34bc0268d27004234245d08ba305060ab469685dd0366344420b84190372346a0d9cd270bba008468484671a3610840ff8d21032606cc2588e991991106e20d8cda883b349c11e8cf6837306e4690441b849233da01dc25519ed008667b8d270042329c01d85d71a22107468d823d19ce1ec420d45d7882600ee6148c6c8043008466d82491a4d00862eb803b174230a46368c2d009a00846138aca985b349c11e8ce6985309546934c279a2217b42398d2c889f19f41708322881f01e4227840e8b6707dc0fa85330b6505be08f819702dd3096367894c97a72f4c1f94c2384c21db260fc28f183b417422d405b80b6335260dc3871bfd306631484c4982715e46094c178cd23fd2352c6d30a4a3f2419f86830c4a18a443c86a4982b0e1c3ad875d1b2a1c7c6be819903b521a619c886897c72b6c78d4b9f89062f8a5ccc557173d2c1e36f8b9886ef1ac41bb4ad58a0a2c1a1f7c38307dd181e1c786068e83073c3a046d78dae2b52609c181212d2d962b28b64804f00ac0134ae18af62b82008c00b00211bbe19c86ee86f70db41bd4869876621a2179c14d05e52be61cb8af88a930ce42a44c0f874e3682606c3451e0d217619f9086879f0cf41e7437b86f621722e6c6d30b9930263da8d9520f530161d083e098070ec436b8e0896a739645a98dbc980309845e447df9b922c543ef4aff95fe16225ffcf5f0f692ff63728d4497f702ac3454835873220d214fc7d1053e3d3a5fcc71f0f6e18ca5fbc387074215941ba83c701e63e825f9c2cd1fd92f660458bd897df0e1c7d34beb890631ea5f3c2c717b12f8e16080c90f592f6e1d18bda97bf0e2c37b4bdb8d9e441a5eccbad018a36da5ebc33f20c92f4e38f87b716911b56369883c8d271a5c349830c8c0318040d3464d8daa19325e7c5751ec52f2e36f8af2978f0afc1e04bc58aca0f14886875b0ec602046ca877f03e2162c060847d022d2f062b186bc977b02240eb4bbb8a1616225dac7630efe18ca14cc7f30eaa0a6435e4bad8aca34da5cfc487182d2e7606e82b08413081c1048e189737125c25e4235999a317c672823519b108c666e8ce9046233e25ccc48f0c852cde2b5816b166d2e561c59088972315e48404b898742432a074c2c101d12e1e046808b13092e0e15b829b05612d5e0848f790b151cde23f88b684170adc1058862801f1cdc0f74007801e001c5ab4b7b85b20cdc1854b73873e0afc8694b7187420b1c7d28d3696df0ee43e24b6b9ebe1c725b3cc1109063fca5b1c16b0a1231da5b0c2c718f52d7e1dc80dd03e92d6e1dc8b38885310c4240870f0efa1bec082844b08ee01741f4840508512d6636a852b16592d5e2bb87e501b207da5aad0710e5218ca0f9c1cb03e52d4e06a800c969f366c7e9885895c3128c0c284fa8023005c0088ae09693142456444638d5a118c23387570fee1ae25a3c6cf0b6d2cbe3678b2e968b0d140df4b418aea1b741d886c68c8f0e1c323829c967f188c3d1483190621d6a59dcd951af91b0e2bc86c2967315dc3e2800d03f12cde1d0901f03dd2cbe1d18890965b15547a644bd826e12f2595c16b1fd52ca6035806500392c9e34481811fd12c9603b8031001920e66cd85b386c2079a2d8c5b106720b642d985ab10712bde58a8ec908b519363418af689831934260866c9647116c1128cd4962f1a0c6fa4b07892e157c276437786ee0da400083070cd913a60b9817d01490be62b28d4d0b0d011602284e905f100360068d9c960300347c44af9801a3efa570c00d21d92b5e0068d84841b00341064887801a36ea441c00d18ad21ee0068faa90f3003482a4875801a40b23f2c00d0fc921be00690a090d700348514869801a40ca317c00d0c5d1bf600686fc90c7003478a485d801a3d2a0fdc00d03f5173600685cc8a9300342a44859801a2c022fcc00d0bf121460068af88537003414d44df801a137a308c00d0c2120e60068b9a904b00345b84687801a1a1a410c00d1f29204e0068de2900f00347ce47d7801a37923eac00d1e591c960068b628e2f003471245b9801a16e200ec00d00391aee2bc86810d85192e19c8dee8c67120c6c040f987420e1c0ee871f01f23f521f7c32f07dd076609781d88c3b00341d9826105b21dbc7e181d306ce414c00e805120dd16f601d8b151d4e3a7213ec21104f9029600680990149147e00680a10fa909d60068275021d13e600587168643192c190423b99be13e4635823b19c9)) (q (ReplayFast.packedGroup 6 0x208c086887709e61e7c1a68837065614ea279c6cf0ac604a40a5887307b20f7c2a08588806b15ec1ec83db0b4a0ebc895807703f221ac01a8d0509e63402640c88303f1300e086888516272c4c5bc4bc387be0f740e585651bb12de643b8c0310cd2c4e43b882b8d0215e471c888107b60f743698f610d7620f4427882b0c3e20dc2b080d108f6368c0f846d58d021b523acc3db07ba158423a444b82f614640a48b448833128c0c281411a91104631486ba86ab0f6c1ee81118ac211da086c82308320d540868e3907b20f7c408886d110212142af81110252052c439911f0975044671c88810abe12141ec83dd0222161c3db877b08960234422839903c1044671c88810abe12141ec83dd1625043620c841102962b046f48f6709aa0cfc2d981bb021a04422d9c17302fa147a088c84510ae044474a87ea88372f0c3c787e503e9104620c83550822106c0a3813b170220da222c78f0b65106e4398e3911020f6420d883710da219c2228081014202543f28b5f1cb6213c4428c610eb111161ed83dd03c6078420e853306c205946cd80c108fe11123acc7670eb20de220dd12b0142025441b87e5083510461aa859d0ad610443da886d0b1f11fc2c344118ad6072c1ef83dd0f160f641ed841086ab106471c855b0b1e2b4c79e80a903ce1c6c853836306c222045bc83548cb7079c1b0878f03ea20e40bb865b0fc92e067c7878f8f4e035400e43558abe04a41ec83df07b620dc4398867117212ec4428c610f1e1ab41aa87970cde13b40b2833f06452de62af812907b20f6c0e588730ff210465bc8b8108222e3a2c7c419190207ac2c78b1b0b3a204443383a118af120c62b4c818b1e2c6c2ce88371022219c0f290a71ece0d8c04e8bc30fca396c641888518c22ca44274781829607948538c848b1f16742af858f106e20441ed83dd1f1e030424187808b1f167443988110396157c640866f0b1e1ab434188849903072c2af8c9306ae320464dcfdd0f69324e2af83d907be0f743c5878f0972195c19f8eec99130b341d08fdf204132167b38363013a2f0c3f2801d06c214947f181f499070ee43eb81f49903120c2c347f987b20f7c1ee8c888833106440f47d98f4e0ed42ac81f51b36060c29f851f16a61dda3d3c0d91f091e7e1ef83dd039637621aac55f07be0f6c86c858f0df20d543fc44198832208a1a6c3df07ba16243ec87b5069e0d343c544198b3a1e7c20c867910ce21cc0b581650f4e20dc72d8c608f4f157c43787a698c31b3c442486f87060cbc3ecc3df07ba2bfc1aa83571bb11e7e2ce879f10461f64366886f1a8a20da5bec6cd1a8921be3ec859d0f3e1b3443386cf106e3d4444247d98b3a0f6c1ef855f09da1be43dc85888f4f2ecc42b479f87b60f7c2af84ed0f3e1ccc0e581ef06ae31823bbc54b0eed196e29f8b528b4f036464d45a387260ebc437459d9c72220220cc7a716fa15a435685a707b20f7c2d1859d07b6324c630878f097612e409981950cb61f643e484190bee3204208841319093206641841f1ae510661ec85a30b3a17dc6b883d907b635bc20c8c8096fb0f641ed8b7597162df42088b7488370ebc20d8d7896270204589844a996b1b3c1e247a78f4e32d2661c3391d651e062c3878108ed330602c8d12996b38e41ef83db1102221441b855f188e16243da879709da059472d4c478d9a3d423d3c3df07ba072c2b5816b188e1e7c37c873303de0d5c3d34ca79e86208a649c3df07ba1ab42b4878a8b1f0f7c1ed8c92897f163c2aa8d791da207343578dfb081e12fa0dac6df036932967a7846b0fa132862aa8f5298c30f7c1ed8c60993703542a5871a9933138457d4c5798ae20da632c6ad07be0f7463248798732362404d83cb015a21e262bc0c718ad20ae1cf83a11055325615f839f18f5324e5d78eba82c7207c43b8163106d322675784ba82c715ac62381631c3531ee1c3832f1ce20fca63cc5550732362444183ca8c170b643054b4d85b20cdc5a64c6d825231ae040906298cb0de42b68ee898c32ebc3cc84ec98bf1b9483f42398aa608e22cac5770aaa165262bc3db07ba15bc6f581f098ab35ec2674c5387b60f74240847698a30b1c7f84c4f80da07022ebc4350bad312e1088258988f0f7c1ed816b09d931162bd8f109887017c61ec331035530ee064839f09061584700863306963cfc3da4c3791d20b1452a4c2f965224c2616c2a711f500ce130836305be0a346dc803300390a7e6ca87f3053d30a62ea8c278f362f7a5eac2c517d12ebe1ee83df0ead2e8e1c1812d174334c40eb487b87ee148c2ab814b17aa2ebc24f809d10f610b25adc48708592d4e28f8e8500fd2d3e09d851e967f15dc59cc82503f12ca61d38483167d2c961638e0096030e145ed415b803a056c0b0809b21892be61cc81e6836b14ac0da46a5821a36ca104c2090d4922e61048b529107082459240078412001a43dc209165113a610484e890f308245ad487584122ce22d8c2090b6121be1048b4e8c3b082430e451f8412147a052c20901490036104800c90d70824580486984122be2431c20911052166104887a90a3082443c4825841221d23f2c2090fc92086104886e902708244354807841221a2317c2090c5d1bf610486fc8faf082443141fb841207ea2e6c2090b99152610485488fab082442c45f98412) (ReplayFast.packedGroup 6 0xd147e541b58aaa06d228ec51d179517c62a9848b12ad16761d1838506f20afc6c6454188fe13263118b18897309841dd862d0de6371c82786530be218446dc43df81a232a21eec3a1057e43cc70343db96620f663cd8af4869b039c65441ff843a3b6c0ff433584c20ecc3b787ab1c2a200c115861083bf1b940db4143828640fa01ac1df006a22120b1c7b515e900d601a8e5b0da6058c41e4035806a20da0b1c16307b6330201ac163006a16742b284c907ba2f0c2c483570f6e31dc38f8165069a219c1ec881f02d60fcc43b88570d1e0cd21ecc59d02c60f745e183d90a4a2e3a1a6c3d9006a16740b183dd17860d3c2b285890f6e1c7c0ed812903ba0d5c63b81650b8e0d346ff832b032e03c440f835510210f662ce816307ba2f0c1a7856506ae18246ff83d9059221121ecc0350b3a058c1ee8bc3069e15942c487b70e3e076c09488730a82215c3c883df07b212e432b9009103e0e545bd4609806a16740b183dd178615942c487b70e3e0d3c439879107be0f6425c86570a82215c0ed81290c12219a1eec3dd09921fe42ce43dd87ba21dc3cf84c887bb0f741a785030b3a15940b18035103a1cac6ca871f0f6a07740ed858b010204a423e9063101120761ee859d0a12207c26a8357099215941ed81ef02ca138419f8683064a39bc61543dd899216741ee850910390f7601a81c907ba0f7c2ce85650a621ccc2648877105635f4417c165172120ae5bc84c890132bd443644c983be22121aac523189d077e1aa819303be13221aac81f0b3a00d41ef83dd02c61ab40e485631bb2142c415872707e6132440483a9105e20cc1aa8855031a1a2419a482f806a20ac393834903b604a4264884f10ad205e33490309013132437083df07ba167401a8f930fee058c2b186bd0c3e1edc2c5847d0c8513262ce856302c600d41ef83dd1f261edc2c586ad0392376441587270992202440b885f16920fcc43088530cd240c423f885a901316742b18163006a0f7c1ee8f930d5a07246ec882b0e4e1d741c383a3078a35fc0d0881e89931324404859d0ac6058c01a83df07ba3e4c3db858b0e561fdc652882e9013167401a83df07ba3e4c395880902ca35f441b480987be0f742ce80351f26058c2b183a310561c9c6bf81290eba0e1c1e2832b0d5a07246ec8503037d132601a859d07be0f740b186ad0392158c6ec850310561c9c7c9875d02f220245af84c902c600d40e48848901316740b1803507be0f747c987b710e218cc40448718b3a158c0b1803507be0f747c987b70b1620ac393875d070e0e8c87383c701fe2042424cc651091077e786881e82c7077c0b18884909f19a4304416382c61b34786882b0e4e00d440f83f31dd6215a415c0350b3a07241ef83dd0d5a158c298416382c6219a0efc6cd07b60f743418f471ea213142ae861f106e1bcc4278e0701a2077a0b1c59d0d9e20ac2ce816318c221cc43b85050a82004c42b46c78bf21b1a2a0c03520c204dc39087930a81058e2ce86cf110a1b342ce86cf02c62072435c345182d058e41588850326167443b85091ea2058a415c82b110919ee342867b099d208e246811890430cf471a481b873e314201ace39006a22023bcc3af0af632042d247598912418a23dc32f1711077e6d1847a82ab077c0aa837111061f5402a8c448cb720940fa41fd8af617740fe453b8cd2301a260c6a9104238121a1c3f716b500d64118035098221ac1a1877886ab0d54285865a86ab206c2848870868721cc2858505103e21dc1aa834307460ea429d434386861b3c4338b1118ad0d0e23e85630d5a0f7c1ee8343109e121c43687590eae072c43d47598f06314c06080c71f1a20da1aac5630d5a120c5c28baf0f061d641aa8623018e213c43dc59f106d1de643585630d5a130401a83df07ba21cc408850b0a0a207c43b807d00da20dc0e58baf0f161cac3c1877910f621b40548489022a03043e8487b87b21d9c23f835501020304248811490bf217c285881690d71304435803490df0274057801c90d722143fcc8730a0a2c4a260c035098222143fc881d8412207a3fcc50916251e7e4158b78898300d42ac8bb310ae1e7c41b83a90982207c3fc81e71b9a0d841b288670d9e16dc22a875b211e213a3fcc081106e0ea40e585630d5a0f641ef83dd18ae2044054886b10d91e7e3cf88770a12207c260cf6701022c6c43386cf0ac60f64260886d15ea2c2c3b3479f8a0601e232dc5051039168e1de88b889e7124408e441b83ca3d9c1b183610142025420d44c1890e21ea1b4c71b0152156c853813b0cb504360a48ea31b7e147c0bf8061037901f60868f8d028e04ec3c740798af62ecc24d8559039a01f46cc83cb0996078c332836106d20ff426081f900f2177203ec57b0936050c0aa837100fa177400e840d18890dc62bd849b0ab207340fb8d9b107217741b88e6c883b0e64787410d82f63e2c7c6841d06d60d8406c83cb21be147a01ac10d10ee208c2798c030b3a158c3568035106e300c2ce86ad17861b34653403587b20f6c2bd80350b4604a44398b750ff113ce2798c030b3a158c3568867103e1b3c3cf886f069a20dc42b832b0c1515061ec83df097513ce2a086cd09e63c14433486b8f161de43b34541821a300c2ce84f30d5a21dc5e1853b906e2c4443344f39806167436785630d5a))) (q (q (ReplayFast.packedGroup 6 0x2f3c55e83a3078e1d7438f857709161b7c28e85951566402c4da43b1870e0e144da8d8b14750d3647c807b016e00645e785f1157a27f4838872b0e3e077c4da86e5082a149c544880b20c22aca05bca6900f623e405b839f076227f41a683d3157a36bc3978d950e8a1d6c80b8f1f0cde0d2c1e0852706561aa21e9c07b1cce00621d8c01900f615dc1a6852715e50d3636f807a816f29a400c8a9f016e27f41a686cd07622af420b854f14750ec654f834d14d223e405b89fd018a006421c807b0afe1ad46fd861f0da2039c40087a90f9a28ec217861919590d3603d80b714d223e44fe80c50dca0d3205bc07b0be2006647c83b1153e0b3c47c83b1153e15443668aad00f60f4c4fe83a1016e29a400c8abd0ae2031c838872f0df6220484240198aea3d7430f80c70ade006205bc3d313fa23e42a88aad00f61c441db8575018a1b34364861f016d0f4e4ae88f907622a7c2a886cd155a01ec1e9840f136a0e1c7f3871f0eba2f3c55e83a318f60f04544832b091e1b8c28dc1b3100d103e1e983b900f615dc4ae88f907622a7c2a886cd155a21e42c9859516de07e451d88110a0611f40608165011a2a24083832f0e1a000c0d381330a362aca1e9c8f907622a7c5568a6907a626d47f3808b21350f4e2a886cd00f6123c2ca43b1955a257403d88f907620f4c4fe840f136a0b145348bcf157a022c24080c700be2182207c8f90762206c45c43d391f20ec42a886cd075e0f4c1c882cb14750ec62a886cd155a01ec47c86dd13fa0ec453483ad081e2af440d89b50116217e24080c710bd206e0ef807a881f103c44389b487630ec4388cabd1b5e1cbc37d909c87630ec4207888513691b76556807b17fa26d447c808b0aa2193405d8c8a8c9b0ebc366907e8aa323e42a88a9f059e154454f86dd13fa01ec3268bcf157a257447c8333018e41aa326c9fd14d2193422a8abc8dbb257447c8551153e01ec0e786dd059a0b1c51d8a69179e21e455e89b507462e542a48a888dbb23e42a88a9f155a01ec36e89b51fe20e8c3268abc8dbb23e403d895d155a154454f86dd14d221e45b78a3b102203040468a8909020cbc38846dd8dba1e1455e46dd903626d41cf8dbd1cb631e451d808d204242643b04551955a154436e8abd00f623e448483ad03be26d40458882921327f422a8a688dbb27f403d88f907621b7420789b5110e2f3c47c88b9858a29a2443c885179e29a2442c08b1a860314384870b13021c7c1a586f68aa3257403d8bfd0aa226d2441c6e518be02ec64b46b18d6237ca440c61f160d21ee1d183a113fd21e62aa887880770de455a4035806a00ea002c03500091bd601a86f48b5300d42d447c3806a1f0a378c0350de117f601a85fc90ef098c412487387420e7c4e9487180be0412371c5270d5515462bb86e30c0e15440af8cbb025a04bc542486d8c321912433c3b9039e18641ca82610e763a9c70a880301621a1c7e1820a90c31f44765810490bf36dc3e8485b884617bc610407b80f62aea429c3f70a422d6a427c52117611b1630c8fa28d170e7c535460f84c20e641dc81cf0e7638543078687056e082c07080df109e3f0a008cf75072e0b6419c8f2b207a004442c80e98fae4112059c0b30d1501ee07488f900f61b1454f895d10a62af46238853157a215c5638a6890af0b1c61d88558c3e2b12429c84514d2120c1dc83a30d9e212451d826118022ab42ea8cf30f82187c3b28dc7056e2d1c02980df1512183c443884f8a7221a2424c2cd160121163678b2880f71b140748a9f136a23e441b8abd158e23e44ae8837157a36f4060884514760ef42be81cf14d20e7c1638c7b15120e54624807b18e5211616684830f5920de1c3882b8906207e1678bda8d8b1b1455d4785a13a1e141bc480b890e0fdc321862b18411b16074900f11f2257407486c510160f944da480b890620ec51d8089082a2a2440583f28d8b2af447c80e914d22ca447c83af0d9a41fc7a1882a81d303a455d4335859a0aee2418b0081d303a43628f3713fa03a447c86c5157a2a7c36782bb1476207c1c08387070626d454481cd0669207e13083a10766423c1678ec285772a7c36783a10aca257416690210eb61d743b087631b2a1fcc38f87390efe41343e885c31e9e3dbc5dd8165018219bc30f89b515660aec5d982271512017c1998c4a8d8b2a7c4fe88f914d203fe06282c71f7903c607c8bf701e203fc87543d593fa2a7c5348abd0d9e1152074c0e915750ace160841681d303a440f83ad0c5a1b6c3628e6307aa0d9418c82b2903f27f447c881f01d120ce16590ac903f2c7c40f86e11e25207e4da8abd147620768498f6e81d323e440e854701d2246449b8929074a0b045b28b9f16ce254480c890881d3207456c80e70a8e23e440f854711f2398c1c7883301d2262c0448483018e321c6518487017520ce4bf8a0d14362eb472f83f2905726d45348b9f1475207e4b889d3173e271a40ec8f90cf225744fe89b514d22af46d7872b0e3e0fcc6c78a888a9f186470244bfa0ce1ed2253c3630fe1103e7718ed10aaa073435785751bf62d0436e8e65165a103c25f84a70a9d20461cb8ecf0aaa2e4c0a987c5876a2cfc03b87c49013184401947f98c4611fc77b47ab87263bba3cfc5b90c891a3e15f84168ca7158c23f84311c0e03443118efe8c13) (ReplayFast.packedGroup 6 0x35fc83083f30252245c82082011229245e100891694f7111c4b942af859e0aba50dc15b1f22266c07889e2941b0cb44204201867e08024ffc49b1f31271e4c08aa69317111c502498196aa27b24bfc4010162116a4b8ca91157241844dd49578ac64402494ca9714f62f7c4d344f593de2a5c52b848509e9246624d85111f3124267f389f2912f02c460f4287850e22a444b812d11b922e61cc801d054a051c0f4488781a23dc2442c47f11e1220e2b290e882b71f3c0ad4879831e061c00e46b58f62186a305c0810ecd182643c88ba8aa30ce4305415b8c1223f43048d8b0aa2056c47483a311e2237c1c186b511030cb41e2487988aa235235ac56310d9056e2b1815b0a2a18246c5887911023f8435a85350a6623c445d8b0f02c522062b1866f0b861ff43bf8af511e121e63048d8b039a22d42a4852a8aa3056c2bd8da482b715440ab8afd0ab214541cc8e2f0796056c2068689031e13f2436cdfd15e9154630486f10aa1218623f8894903b11ac2c546f19132142c47a45518c123e4485f85890f821d9443080c111fa207428a8e770d1215440c781870de1154627e880b081a154457c4861a17e16243da8d9510c223ac7b888bc90c31f4445d481d91d20e8c40dc8990b6e237a35ac39902923a8c35a480b8a6a3aaa400c61f1e451fe610b8f2f0525186e16c83288c27186c30984ce8f9b0e8c5a34785886a152a3b6c2cf058a295a348c0c914ad0c2e348869506150bfe35082ff0d510bc600082f08e230db4149421984320a3a1ffc3ff2249128e2818e50802b0ccc00a44378a6e01fa00bc017094610da126c18104991c36063843108ee101459345a982fe16a235ac1e9054b026c15246098c12111c5538609088e1ad2378c7170aa6007235ac6b50c111b8e2b28c9b0b151ad61d48d8b182236543da85d51529182637186091f2228146c586b51766246c4f983a30baa1f043b285b713c51ad66c5891b0d6a1bc40e686ff8a92278a378cb2913ad1ad61d18563070616dc197876315fe1dfc28586b48dc73e444f646dd865e142c57f46d986da3f4c38b46d18af60ee46cd81f9030a1f5a364c5171fc11ad62ea89f08d17292c2a08a808c13362c2c98f9113da27cc502848513c60e8c2b18383059e38022f8c62d1cf116a60ba801c884b1034212459588fe23ca2c9ce770b2514ae46783a501a214aa2c9c1491d4636fc04d801d02fe14645a24591874e1fe22bac6b5037105561cc85590a222be40aa83ca8aa7026c03f853715f1154604d88688a871e144a241b9837223a2295c8cf11d61fe447145298a320f4c7c6817b1fd22b8472680550a6a007403b8af889ff0e2c7f744f58aca1bfc5d6443d89ea310a1eac32f025a10f21a6c61f0f510c463878b7685770b345b340b59f462e6421080b50bad0a96056801c847b0c440024143893e050a0d8c3391d59006600c8f0d036208f447c41fb877209841cc83d3004a320c3eb87e51e76366a012c171027600920d8c019054a1efc15281fb1476006447c8a9f036227f415d8abd069a20744da434d874228ec7ad8a8920e236543ad832d15dd0aee54f81b1054a006415d89b5069a2ab42948f38836307ec51d82a5003223e40d881b5136a0f5429586df14d2165c5b7847d1bed06c6152801903f628ec47c86d9179e36f473380c1155a12043d681b113690aee00c8b59054b00647868abb03f628ec47c8a9f054a0aec55e42a591f207ec51d8019054a3eb44fe8c890d9a3cd2152c1fb147629a412f839f11f241cc4fe80c5175a1cbc3a28fbb054907ee71c81fa87ab2af42bb852b0dbe2f2c2c98aad136a3f9c27f871c836306c4596434d93fa2a7c1c38bcf14d20e7c7f788f883f700640fd8391069a0f5228ec38b03b90f560fd8abb003223e453483d5157a178459444b9890a2f621eac54703f72aec00c88f9153e0f5413081fb13fa12e455e86cf0a3a17545568c01136a2fdc07c451d8d9e1ed41d9908e89732aec47c8019153e0f540fd89fd0aca0e84130876d018207c43958d950e3e1d6c3da84b9136a0e1c7f383c7155a1b3430c8bbe89730eec35789fd0aca098447c81cd18020e64556837f090a377425c41fb890615845638abd0d9e0e8c28e8aad1fe238044da838303f62a221eacabb11f22a7c00c8a690aa227f41ea8565175a1cac38f8553136a0e1c6bf8b7102521b342a18a8920c2082455945438d5e18241db8f4705b23f246fc85430c522b5a2a9c8f900322aec54f8a690aa227f41ea85531b162ab22a9cbad1b2a1ed43ad872b0e3e15941cf84851fce162c5f38587136a1b34040855315120e0c19683c08aa70e642818149068a18240f48ff50a6e1984354867f0bf218443128bb68aa329a455d88f9108a41cc55e451d9b1626d41c38bdb1f5a2af20d8c575077a396c7d881b0829f053c0df442f990614f409d8d32881f0e8c34543d3873243021e8c34707a10ec61c9834d868e388a0efc6f10b5102de72f8f6e803323e403d8019016e077c11ec2cf153d077e4ae82c514d22f3c55e848b03be1b942f889b513fa41c4395871f082a21b45448a3b025a0e2c5de40b791f201ec00c80b7069a2a7c24583b113fa0f4c366823c87a72f3c55e83a31fbe0f1c8108387147630044da43b180f6006424585530aee0ec436685270b210ec603d895d016e00641a68a9f0762)) (q (ReplayFast.packedGroup 6 0x63e14885d105150576114818f1cc1055600e82a500fd043e131855281e3055407886cd092a0e5425081b908ae1abc2bc84110d02382425785e70c32362c1b5836d06de0c9c10b86671db21c44087815c892b055407886cd092a06e42bc8f6108222b8c25783271b16237c46a88f5117622b427acb6b20c112560aa80f108af1b340dc85791ec22b8c34088f1110a235412488ba88930e2c4d2415581e205540adc6190b01055627a815b152a12140aa8f6d08ae0e542a786ad13da10c40e580c720e2194c395872f1b2a29543bd87570f6a11242c3850309562a6c0ab84290116269222bc15502b613d454a8a7908ae12544f689a5075213fa24acf6d090a24a487889ef0e3a1c8c38f80c71b2a375438787b703da1c3408285870336253a22bc4f502b605547b68a95090a0e642a786ad13da10c40e580c720e2194c395872f1b2a29543bd87570f6a161c281844909562a6c2ac8bab0851112621887671b8a11220aac0f102b62a542428155092a0e542a78563134a022c2ec8c2508ae2a6c288859304c21b4410a8ffd1d41164e04585928bb3056c4d2808b0b3e164e52a909d186e1e1c3898bea8a9f056c27a8aa6892b05540ad84f5152a121453c8aa70d5a158c4d2843103922f7c38e871f0f161edc24a85870a063e620aac4f502b603c4241815502ae183c2c9854f0ac6309454d8a9514aa142c2e4454f89062a744a786910ac2142c2c387bb0e1e11de3b6884682ab0554241857b09ea056c5538563153629e421e8da5129910f6099850b087a161a0adc0f10d9a153c0ad444d81023e8a0adc4f501e21b3c3668ab1090a056c5028565089a2a441ca8fdb018e1cac3978d950e3e1bec3da8fe7210a161c4dd861f0a06055c23b8ab90102142c4b1834502920f7c0f486a90cf614dc4098bb6889b03c436784f502b628141d08ab1070611347f789ba889b03c436784f502b628142b28ab1090a0e647ed872f1b2a1ed42c38503089a2ae42ac8bab08ef031c214444d890a15947ed8d950f6a161c063872f0df611dc20286cf0a162c9c4b14201874208020adc0f109ea1b3c55884850d9a1764250860913763f9c04587230e1e1df45b0844d14e2180c39d815a8c13158424286cf02ae183c2c98ab914e2258c163850b0b0e18243dd45d981e21b3c27a8561156212143668a91070617640e3871f0f6e161c281863713fe2ae23b7c2cf078118de285885d12c517661da85d88c131c3c02f8be88bb303c436784f515621a242b0815501e21b3c27a8a910a52258c197857b090a2ae428581330b0e1ee4001860089eb03c4228c6cd1cf505762ec830f068a0574228432790a20c9a100c2c70401092621880d10c6d08066208bac82b71a1c31f40f182b6080412480f109ea23a22f3c411095e133a27ac15b01e2179c07382fd1951056e369820109ea056c07886090c77271c47446098a22182436844f58402056c27a873b09421a1c7db44f582b60984100873b072a3ffc250851509ea3a9c401880d0edd13d631d8f770c2105460a884f48a5705441ca84f58cd22dea0adcbd702b6080427a80f10da6205c29585511169056e10084f5102e03c427a815b0da614444168f91130120b654b90f10d22158431984290f7513d607888e901e213d424384831f22228227ac48302b61b4c07889150b1a1ed43db8d950e3e3e4441684f505fa1f4248ad1171536142c617490981a2171a450c0e7114120b64f4896b122620b44f348a199460bf606380c9139d0a4e211802f085503c6078829304020926250873b0d0e33e428a8d290c7e204c12486a90d420bf466e410f872a36c2078c29304021cec369815b01e21284343810f0c32219c75390bf01023a3c23e858b0f6e1c7c87388ac821f0a4c100873b09421a1c1ca815b0a920b6419c903903a6319c087460987fa3a821efc6670d550a4e07882931f22182447e429381e208040ad86d50da60a4c07388a107be2272257c265095d17be2f7842a87ff19ac1ff43278a221a0436986a081e324542f38327040203c430c89671d4d03c607886330f6e1c7c484496781022fe487349158bce0c9c0788387176a245c4eb429389420e1c1ca86810da63824361841106d60db41ce8625099e085c33382931f9e0c3c040832b02522e822f3c55104010c9e100815b122a179c193861904c23a9c39d84a10d0e0ecc82743278c66111c19389668bcf2454100815b10ce1b542f3491582b6111c4b982010942056c31987b70ef60e5436a85e704c20ee439d8687056e1b447da82150c061f740408b4b1355179e4dd8b29131d0c9e3da8d95175a25ca100c5e711d2179c19389151436143c54287b70e3e35fc1f9812904022262542c56115ea162c23e850f11e2186481883f70aae199432f8f7718a911de2b0843108fe11da50dc15b0bce22b2193c91502b6179c1938383117622b447a90610e3e1d74506432782b6179c48a88ad0daa23f419387b70e3e418447a43278746158457a858b08fa23d483088f10e3a1fcc19386bc92330344875491591be179e0ad89150bce286c48c89a50c661edc38f8bdf221e0fcc094904113ce25145aa8c13152d246648c8a1b922a179c50d86330f6e1c7c53dd0611535286e0ad89151349179e48a8a78808b179c0224917858e2b0a48ac51502b6286c7c88a7b01e218cc3db871f1fce) (q (ReplayFast.packedGroup 6 0x1f843a78a2910ca077a13bc3851485065e1d981cd0732098405382770d62063c5c1402180f2065c36682b912520084168c9ed0d9e2812010c0790d9a0ae416880210d9e26ec15c83a107ae290a010c9a500f21b3415c8aa705a21ab42b281cb14522cc438e87271b2a3754826868900421adc54243678da22692168c56500f21b3415c82d107421b3c4dd836709921c746ca8dd51afa07c40b280c10766378430f843108fe11d42c384050a061fa2264c6cf0d9a0ae41f98a9109421cec34384c886cf1ed43db8d950e3e35f41f9816506ce2a42168c07904da03b414b84d5134a209c53c8ac30d120084339847f0fc61d2c168849119dd2b0e2b283f30e3a36546ea872703961ab43e8904d01820ecc3448de10042187c542c43108fe11d429880458c920112413c6cd09421cec343880486cf1a240d8419780f224a41b3819713da203437fc5f10f6e1f0438f8765104e25cc0cec3330539065e2b28af50be21ed43e08d950eca1bfc6be80f71082067419581968dff1ed43db871f0be2081c8338339150a269230ec3390c390fb61c38ac3182a210438e819d16750d9e03c89290be20fb440687b713da25cc38f83f321ce02041b386fe87db159434483ed15e92b0e6bf8387182a068442043ed87661ed43db87c11b2a37b438f8765154e0e846be85b702ca0fb4661899c950b1f043b287b70e3e1ed46ca86d107da35f253ec38512c9081e10389a6832f15942c487b50f6e3654833871f13763bd40ed8b31032e35f45154a6188fe0be2523c3f3166226fa0b1d08f02c502f608c811b005202f250dcb31148526066eb836d1b1e26024ffc2bd215927ee40289ef8c3e271a4f4c47f2241273e23f8ade938f1594566407980f224a628a892893030e4c053883521a244aa4b3cb5d0c0617d2494c6891251255e1d382ee92530cf431a491d81923dea48ccb9f137524464888c96922b0de447e4911811a3e6a1ecc56107b1234628589fa91430de450248478c2e3132416c5ed1f5d086e33581590435209e4e68b3112e920665c388af0122233240ac93b1c0e2472406c56115e920261c28a308cb3065c32c41558e2e05523e4c3a319691f0e1978ba2864f0b343d6427588fe09d2180c411064d0bc618082f08f0f141456447738da621aa352c6cf103111261c184488ca703c400c44118da6104231bc0490d4916c61d985b0848f03b412344638ada118a007c3a1001d0f9e28283e68b8b158c2e2420b8772082a30ec3950c3911462b5877282df03041564085873e0e8c46b407982de114403c86cf010901e60b7807914be1154042c7cf156101e603c816f13e501e60b784510ca605bc03c8451010a03c436a863680f305bc22880790ca71b343678ae3156101e636a86530a2a15844a987c3083201e45588787065e0e0c57f86550a16188c52c47c38ca626ac5ca85511501165624185948c6f120c46886370b291e1e53e8a471506142c1774653873e0e8c5304621870e2bfa302c32f07062bfa228c08507d711fc54a416f88fe021604286cd02de0fac3678e7b14e10fae52a816f810a3e440b786cf08a22ac450289630aca1b3c3668e0701a21cac3978d950e3e1bec3da82750b0e187c2858ab9099226ec0ab8a91065e0e0c10083ea89931b347f383eb900a06e2124c32f07062f1a11ec5610b0d05be7c8816f13da2a543298aa682df3e44042816f0d9a15e434086bb13da159470382491b2a1ed42c3850b082218941938a92840f2cc4515416f922625140b78653129d05be2bc89130d9a1a0412440859f2213543e783eb0992021449c89d70aca0e842c587c10eca16dc5388a4b14be055c4ab8b19074215942c587b51b2a07bc0b390eb007e1edc26a884d14ca0b6419c820702de28440efc5e50d5a1dec0e58431019a18843ab86490cea077c3f08f250c0a1f0a0b7c15714ca21342f286ad0aca072c7e78b7f080610c4066862108e61d5c324870303be0ccc6b44085810a275c2b283a10b161ed43db87c11b2a1c7c3b281ef07da263a042c93b010a244208fc32f07061952042c3a10aca24cc40a89010b1643ac3da87b70f82365438f876503de35fc873829d023e00fc0b78023010a08f2264ca5507d70fac26483eb0f9e3e4448c8a0487db0e1c6bf819710810fae3e787871f223db45ff858a83bf0fb41f581de8f0f3e443e78f6d0b161ed43f9837913dd1db63e087650d091c5630489ca8e271c54002471192d60fcc4ed470d904e0f12368cb3107e6285234ac2c307811a462a88a908d0b0b0c5d246378b3a2ca44624609873e0afc81045fd811a0b046a145f5892219122eec5dd03f1179e015811486e315642bd8371014220e221bc02b022510662bd8419086e028404a878f0bba07da21bc57b0832054c22285dd0f1e10da2dfc5bf06f1054e1cb815303c1176687f8a56886f366c1b684371071174616382cd142116862508667099d164e07b84491c95160677a81dc89fb1a5434f84fc8aa7392457f436f8bfa1f22138c26104e103c6078836f2161093e1278d4685c3102c34285f484eb1584784427184520b8413a837e848f091c138860310190b86170822b1011153e11485a089ff14cc72a44cb97e21c0c215449586e6049c38b402f805e00ac26544578c8a06cc40988510d410dbe37080f0854b09841c88f191b950a2e2b28add1759) (ReplayFast.packedGroup 6 0xddc2848aeb0f821d941d1881b04e200841bb85090746158c34583330aa51a2e138802106ee142457587c10eca1f343f480370d151fa62848aeb0f821d943e683f193360df619986a486ef11fc1bb427b87060b24108827b06b20ba21bbc5630b161f043b287cd151109c64108aa710420ddc13885d50f761c3c2428b7714510dde1be882111d10d9e4618b3111490ae628485890f6e1c7c1b3427180420df44108aa106ee00841f88399039a0ed4138803384c200cc35886170c221a1c599427194aa008415c8018806709841da8399039a36e41468803013609c41bf82b101c200ca1bbc02106fa208400c8aa107e214242c488e90f72000c3f481a5876a0ce416c8fcf072a073c7e885fb1d66060c0c481651bde017c0d281291e560c1c3348377042a01345dc42b98a120ae23f4ca79185226921f8c7e100310d3e25d834f07e110fe3c8871f0a12125c09781d91f2610fc25d47e3804200623a7c50920f9138e271847482270ed46cd811303e90eb623f85be86fb00841be83ad0e9e1f8c3d7c0dd08822d7c089c5330f4e1f640c1851f0f5e044c01581e28fc72c7c5538b1f0fc314444f6474f963e2a7a1d6c37d004219e41d6400d876a366c0fc80d5001a133e01584f286fb0084267837d0dff20844d244e389c61e2a1bec82115420df437f8b490f6e1d2e38f8b3114511bfe1ed8a2486fb0df406e83b9039e09846f08a9f16921edc38f83f30dfe29e21bec37d153e2d243da87b71b2a1c7c6d38233040d0df654f8b490f6a1edc1be8ded154d1bfe39d83950da3385434346b78a12255a288c3a916c5133e0108821075b2a9c1d68b490f6a1fcc410837914a90eb64108a9e86fb1c7c4f686e110763bac52342b99096162203cc3a516c50086010807912a5061e2a4837d0c3901e601080790da201e42f8818700421adc26780f100f20ae40ae83ad1562158c1d18333078a2bfc3b1850b0efe18cc476418780421adc26780f100f20ae40ae83ad093614447cc81870dfe27d422388f28dff1bfc19788db088e277237fc561078a19543ad87631b2a1dfc2c5848308d61f4445b44cf80f217c403c82b902ba1bfa0c3c3a3074227d20aec689076607341cb83390b620b6425081b102ba19dc2678187100e406c81d801d0612099c17846ff80421bfc35b880900f22ac4574856315020cbc3e686550eb61d8c6ca877f13e620743e846ff80f200dc15c43ad870a0e0c50b42b9804201e435b86ff075a1b3436782b913590eb635b83ad00421bfc45380f112f632247c8896c8dff00841d680f10d6e02ec03c86ff0d9a1b3c15c88f317e628ca37fc3ad00421adc1f68f9101e222dc7c089c2875b008403c83ad0da31b3415c86b70cb31b3c55843ed870e15941d083ed0b122bfc32c8c76875b01e457483ac8d6f008433ac82115290eb641080790be2008434483ad13ea2a5c4d683a107da2e5463b8a830ce705940d843ad952a26ac1d185630d122e5433983ad15d519ce3e0876503390eb65dd850307da27c402389dc8623249444a8f7f120d0aee33a8a42808b161c18887ba80433e4401080451235059e612894e808b01e42f8802102ce0eb444d80f1125e023402282bb129d011622b8044875b059c078802111321b4449641678042258c022802102ce30943668079075a24b46eb8967121509f64968b311215059e41d8c24808b01140108963004211fc1d480790aca162c42187b50f8219bc3b28d95209a05946f681b120ce2534724816682c70b2c13e40458042258c03c83ad0dc2375c2b28045125a11fc2c587b71866242a022c3ad0aca09840b14021808a1b3403c82b90042011449482d08043011436680790572008449486730d6e011215dc3a105751ade35b86ff090a2ddc3878761154e0e8482446ff8d6e1b4604682cb10bd1ade0788a4301e219d63678a288ce7011401089290371115e3668ed6808b01142f88078808b0084022867308ae3602339c045004203c43dd870f117612145bb89ca808b159457a8045004203c403c87b50f8236543b28b1f0ce641c45218c05154d19ce47e88e921b6006c3e44457890a1cda0b3c32b0f9103e61d98e20808b008402280f91b02121445d40f9808a008407880bb00f21edc37f871f13da404c3708910808b159457a8079004203c441087b50f821d94022881911fa2a9c07c89ba808b3654078804501ee006c4204045a0e223a2010c07902ce1b3415c804502ce008449482d100f21b342b286730d9e163c281850b08ae2ae2339c0790aca163c36685030a162a6c22bc5590936124440286730c56115a339c4910bea06cc74545e5892209ce3158642808b059c010892905a21f043b28079008a0e84367803714860e1419991268447017408b404588fe1ed46ca8565039637543f987b708622a9c35683a9209a1d5c111861f08ea011435f42238d9a20120b3c80d04e61f043b28167004201e411183850be22814264c3330f91088e4e58037839a0e6413080a70a9220d40c781e1006e088a139c167125227b20b4c0d701b600720b3c021125201e40b385650d1205a457a41df800209c20b4c3a10aca1ed43e08d950eca35f40f885b702ca03040d881971c9609ca0b3c56515ea17c455387b509aa37b43da87f31e9e2bec2f28d95209a059c0b487d10d5a15943db81cb086211fc3c586490cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c13a443f887e26920d2c7b90006069221fc5090b1e140453c87b7087e2a6c2f6c66906130e540e783b506720b64795905106123f447e782f10bf61fa2280c509139d13c628485008693008400686cd0afe0d24278850910760b44553850182d60ea453044f180f6260454f43498042003436684f1107626941688aa704660ea4395911d087e0d2453c44f98f6a163a278c83b153d0d2654d830b8cd2148419c86aa857319a4758405794761824534400d801a41cc02b800d00420ae479b868514d2157c28485890f6a365470d89d68573158443641d9873e16da02bc00d20e6015c0ec80ed0fc61424242855f0b0e1ed46ca907b13d9085e17e80e71f99076607680210032003436d8f350a1212142af85870f761c3c0ec89d7041b017c5ea41d98a1212142af8c090b0d03e61a486f680af03e40068021042e076402b8a9f0a120ae41cb8a9f0abe16243da8dd50afa0ef44748dbd1fa610c423f80c101aa11e442c861f03c22fd405f80a1041a0c2a1e7c3d91661015e0ec821701f2003401083cf072e0b6419c86ef0bbe13e402b8e3b206d0f3e54f82b98abe14242c487b70e9626920ecc1d9042f003401082b9079e13c454f855f0a1216243da8dd51b7a030410b44f189e20ae41e7800d1f9218b42a344f185720f3c0108a9e879f2b64006430f8d2e348a15cc0f900420c3c54f855f05710c3e116800c846f0f3c3418fc90dae17b43798fae845b1b6c76b421790aa09d20ecc4f10019051631685e881f3003407c81450d5e18720a2c0f9001a008411b814503b21d0400683b70d5e0e5416c81cd06fe098c10b83390dde177c1838faf045a216210bc0a7076e1abc1ca82d9039a0dfc1318fd1042e17e419c8eb31bde3ebc11685ed10b23ea436541d991f2294405383770bfe27ac4a48538828b08dc07c8021153e23a400685090abe16243db87910f6a0b641ca854706721ad41848307028a195c09481d91ed2267a0ecc7910e3e076454d41458d5e0e545dc8263076e0b640e78fd1028a0c3c331866b15ae17e43148bf4828b05640a288250f1e140235ac6af072a2ee413183b705b2073c7e88217042a17e44128bf50d6a14022a3ca55069f01e44f6423781f20e54567800c81f3003411b80f9069e151c2af85090b121ee4001803711b22b1c1cc88b506621d3c0948133079615644724547804200dc47c434f8732398a07cc237001a00842a380f90abe14242c487b70e3e0d3c284855f0b121edc38f87b51b2a308c06080dd167a1c4207cc3d901f1151e2a3800c846f00340108237107641cc35e876d119e01e445a476d8d061b4c6688b208d7b151c528868b20e627aa11bc00d046e20ec839855f0a1216243db871f0e221af403c83f3130d08de0068021046d1d06467807920e622d235ec9db00f22912345c56517fe2bd229cc0d121c50d3e45283f311b107660e4849720120764097834e84e31b4c7a34237901a1edc38f854701f326841f98a74809b099c07c400d84e2003401080ed003212142a98a08808f0e141c18a1e801b013402382710042003411b85390d16157c28485890f6a365470d88fd0d7a2812345c8f9147a158435e868b0ec61dfc5d98bbb15691af606e84410f4e2d7c299853f03062d4c434468b90f62c0a29cc00d157a157c28485890f821d945388609148508de0108271008e01340068abd0abe14242c487b50f8236543b28e1b046e2384264c0e3119908de11b87af140908de538839f0c1216dc50f4197939a18244ec400d832e157c28485890f6a1f046ca87651c36003411b88bd0d0a183c46b4237839a0ddc2a4823686ef029c1cc8e7715f207843d3853902821c5c5dc42378d0a2762006c00d006e23f2006c1970abe14242c487b51b2a386c3e08765001a238404285b6801b00342db839f14e10036053839913ca2be40f085330019065e47c80a70ac2065c11b8a8b0bfe2ad45dd87c10eca1a1401b8a6a832f103c43d80dd032d08de43685b6809b011c4dd804704e200840268abd0abe14242c487b70e3e011c50d419d8abe14240ce404d809a2af44dd83870abe14242c487b70e3e077404087b51b2a386c0ce82d9140a29c41ca8261046e1d020cec76d0b11013602689bb0abe14242c487b70e3e0fcc548404d951626dc1ec83f2808f09c4345837704e2011c35e84c9033a142457587c10eca0e8c58182d9072e07342848b2f0cde14444588339076a130c6f781830312150445f8677100e0c247959051009a0bc20cec50915d61f043b283a31606142457587c10eca067444f44c984e21af42848aeb0f821d941d18b0304e2011c35e84c90a2215044e587af142113262848aeb0f821d9407b84c88d7b011c1bb827100421af440c87630efe2bac5d990ee90330e8c5818a3a8d7b158c199886d0d791fa643b84c2808f0ddc1388021008e142428887e915d61f043b2868511762354404c1cf0a911fa616c80470a122cbc33785110fd200dc19c8b7f0a82275c26181830f1e044a3f4caeb0f821d941d18f230c3e1504199829d131e17a44b94047808e23e235ec29d1369011e1d185630a820ccc3f4875b0ec61fcc3bf85c30d7a2bac5dd866f0c3e140c02380a7006e17fc53140479012011c4d7480987da27f42f48a688fd30a744da803714d10dde13883770d1717542a9c7c10eca00521bbc2710042) (ReplayFast.packedGroup 6 0xefc725847683cb02140f283450b9a1b4c3a3c6671fe9154e71f844b8e8e1dfc11e43079d2243d46df420f81ee37fa0f2c085068a0b1c1df884504ee154c15d825f10ae2ac4242808d116e05242258397003207946d5855f157214cc28285870f6e1eec39e870f04f2041c10780c121fa0c1a45bc3bf12320aea42bce911231154e4228277058e0e7c2a9885708960e5c00c81e50abe38046ff84850a0a2aaa42bc0f7122e1d7438f81c68aa73a4407b8477976a245a177c6692055021604282ef0d9e41cc4b142ef913224e442b8b2912c5021623b83bf20e606e483980850afe235446f88fd0aa201ec28482ee88ef41cc1df857f0aa61b3c538869100f622543dd870f0906032423b4553a0e6154c21b8a4a8aa715fc2a8807b0aa62d2244ac509047920f6285823d890608f23b8c483141110de5948a90877b12340558619183a2fea018ce43006210da135c3a10ee102fe0e786af077a02fc41e8dbd04d6396a444c48d0152046243dc62d0c8521de248904a90db124481a4869891a433a10fccd5043e2c8a432c1290cb9218e0b990828b4f149419f81c086e3169c1b8485f876a2ce218dc363024d09ae135831a833732e4657819b18b5018e03480630039125629f81f88523028c6054215851e0a4410a836d04c61f940fc81f50a7a036409e84948a6b3e34751878e86d71f9429a853303f207dc1b580d90f1e218c0934855a08e06ea41ac33f0fe120b619687948c630b7c09f8f20853b18c414e481d891a0ed43d381f5103a0462413c3a71eb1196e1da865a903b060c052481b9e8a38fa2efc5df1c0d20661308be282df36947c7855d02dd1116053878f088a05dc0aa47e9828e078a3f1c17b0a32070a365c3870d951f6e2928f67029616cc0df47d9865a33aa389c061003908166df85b30ddd04f609e814d003904e638981388407080c102875485af085400e400585ae00123eac25f057e3e1a3d8c5671ec917762bd85dc8eef0cb4481474ba11a25623a4c6170c891d061d1871d0e3e0a7c7ea424384864182388cb310e3a0e8c00d8b0482830e5c5c981410def147c0f346d79c722582365d061065a39c2152c599209e42f415246bd8122354c59846b596d62cc234ac905128e04dc49e46758cea023404588fe8ceb2224048888c8cd70b0c1e344c580420034278866b155a1b341be8f511e8e004c26289f30a7a14cc540862d0c52189433a872d00061a543a7812902662aa4428852109991a561978a948cc719ac00689ab06fa41cc27886cd06fa00340108aad0026131431689f30cea1cac38f83f31501054e72d87a71b7a060c28f81530f1d13c633184f08d0b0b3487c46759c36293451644f1801a00843358aad16921ed46ca84f08cd708b41be4663a0e60df2278c9f31c362a5215ac0c105690df60068ab109e21b3c366837d001a3d0c54a44f1801a2ac4331837d001a0084278866b155a2d243e087650cea0054478467586ee1ebc518860914bd19ae0068021155a14444f944f1801a13c45a487c10eca1f34540466386fa003433c8a9486fb198c006802113562ab4558850906f9198e006867489e300840068aac841b0cbc1c183c0808b0afc63d400d801a0834623820d008a008423f84f08bbf365c2c7c385073e2f1a2bac2bf1f761ea2278c57508a23cdc4eb839f0abe14242c387c10eca114400989e3065e0e0c34a420d88fe003402283bf004213c43678abd0bbe281410682bb0a12157c2c387bb0e1e163c53883bf0f5e2ddc0dc458f808a00341df802109e21b3c55e85df140a083415d83850a12157c2c387c10eca0e7c15f834986660f02106c6cf041a00cc538420d8d9e2af4284855f0b0e1eec38783bf069208340dc434986ee0d22278c00d008a1b3401084f11ea213c42ba858f12e6177e23f84508b1f11fc284855f08a22b7c00989e28aeb27f400c84911e6e29a44f78e4089e31b3c1df8abd1376157c28484f10aea138c15d45758d9e26ec284855f0aea2ae44f4900a8aeb11fc284855f0d9e2b7c2f68a9089e31b3c55e83bf13761b3416883a11c3644743958a910e3e402c1858ab889c727a45984275898a177c41686ee808b003436680451ea20084006804509e22b6413a8f370d9a1a0c7e4861f0c4a18a44f685090abe05ac23f89c709c6161c3da87970c1a293c27cc85109f1138e0e5855f086211fc2c382f90f6a0d5c6ea84e289f3148435044f1808a0034010801309e109d636686831f921bcc30f827489e31b3411b85610d063f24379861f04ea14242c787b50f6e365438f8711145a0e944c383f3148909d64f589c714a108de3668236808b0084006827509f213c42ba8a9f0a122a8415d8663008a06e2331c4f909e215d455384f909e21ebc13a8575001a11fc21882bb00422a8452a83a704be188c15e87490c9b0304089461d8f4e1f6406a87d50eee152c1b180a10a3e2094790457596fa0032280c3a9154d13c6010800d09f219e454f82d109e22a9a27cc275001a00844108aa109f10116242804489f30aec4d28a9f166214244f4443f890a44821a4c0a70d9a12442fa88050fb604743d8906919c509d613a800d069219345534275804200341a4864d153e2a8421f82750aea142424285870f6a3754019909d14a900ce1da8399039e00ca13ac509014e2be4299844114aa13e46ea81130182)) (q (ReplayFast.packedGroup 6 0x1440b38001007601444d28aa706fa06e42958019074e1b343118bb3090614242b1855b072e2a6c2c387b50f6e1fcc3c883390d7e19bc2618189030615fc43790428a5706e4078815705762a6c225c25f0582142c2258f1e80a30f340288905129e224c2a188931b162d0c4914051879a14ac29d84f10dfa0ed419c80508a772ca4452453589062472028c0511f0901ee2ad8d790ef2079a01dc00100f600ec366860702ce1584366860706fa12340908ef50a6a0e9c311853b153604bc804871d0e421fcc3c986bf0cde15fc2a88a9e8aff3da432b83390d4514ee33488170a420fdc42d86a08077000401d84f1079a2a9c1d386231e4614de28585091536205c54f41a58f66290a03dc00100f606941e681b8834b01ec01d8b9f0d9a181c51486530a12069411e45358d9a181c553407b80f60df429b8b2904ed01ee2b0853511fa0de43fe877f00f614de1e6889280f715fc5a48bbb00f60f3440b88e48a6b2ca4295c3cd154d12c65cc8fa30a7e3ec201dc3cd12990006000803b14950426054871b0b4600ac08e400182123eb4000445b8da606861de816f873602fa000c03b03ca0684084803b0002116c548856106f2188c3fd86fb02de1114258899482df0de43fd86fb0c4615840b78a17096311fc2188475080a1244258416f857e097c0b74445883a2c841e9813b0a6e111222dc03b03420b0c2b08387073e0f1c882875b08fe1fcc1bc8a82834300ec0f2803b00020ef4548859d1439042601d810902a72a0400689428213054c084800082a700ec0a9837d1285054e01d81e502a600ec0008a910ac616741bc87fd0efe116c5dd81a10c3a266a22dc9031b1624820d0c9971b1628620a9c03b03ca00ec5488387073e188c0d08942807700ec000845b060e14ac29a81530cc6240229ac37d127114ae0ea86631271116e183845a896301b481a44778a561f7a22dc0010076116c141898e88b700ec000855102120eb423b845b05da1edc38f8d7f14ca04bc49c4477875a19a425882ed08ee1eda22dc45b0a12142c53144b192721424534445b926a141449b441988ca2f021d6c6cf14e10d2615f8e3e860f0ed416c83370fe10b6e2ce8982807741cc01d421592a62dcc496412583060b6a084c48d0b9a1b4c30a86448077000401d81090d9a1b3c090830704ed048630c848d0c89042601d8001024204241b589bb073e0b0c2584109824a0dac0848541135504261c3839f02120de2092c0ab072a186410a4121807600040908125069213141bb890c8693362c4dd4277898a258a092c1210076258c09285ed15710496805871f0f6e1a445a48abc824300ec0008121098a15044a94121872a0e7c0558619091a3c0413b845b1e520a4408e836d0db207e40908125083e40fc87788011d1d09de1ca86191e020a441b682630bb905362b1890b08320e5c5d9870521de0eb44a9403b80020efc01d86cf057609dc15f8349029a2af43ef8ab90a6a157c2828ab108fe161c3db871f16620dac4dd45358a5a14d4678414d8a32053229ac503029a2af4282853b15710d26367800112c613141a4828313750d263678963057e0e7c29a8ab920161c7c3ae83488a6b1b3c4b184c50cd20ccc2c7875d08ef1c7c6bf8129174d00ee000803b08ee0dae6d58dbf014202541b544778cd6290c000803b0cd61b544c1414d8a6a053423b46d5873e0d141bc86230fee3c8c38f850310ca35fa335c00100760e7c15f859d137612c65f78129068a158460d85030cb911de29a817b00ce06f201dc00100760e5c38284c508ee13142ce8962807700ec21fc9830b3a26ea01dc0f70076131421f8477924a1504497443f96e616744aa403b807624b401d8a43073e188c0d0403b8c1200ec41889628077167430487630efe2d241cf82bf17de04bc3ad87f3025200ec1778ab8807700ec21bc669174d06862b18f230caa2f040d091108553231c2ce88f6841f306c6ff8385113d07de8128e32815b44847f340859376290c7b788fc800302140008a4b041e02b436781f714e102b646a820f068a02b432981f705510c1e1ca8345039e0ed416c87ed1f9e3f442fd42a9931e29c416783a3070e157c7f88dff17de297c2818505025218642108a64841f0d1410786cf14e2235450885cd059a199c2418dbd01820c1c3d6898e841f2354508820f20e629c2107c2cd074640843ae87630e3e1dfc7b785d5131e3a4452f40018002083c46f423f8cfa41b2107d073086e07963678a908003000404281e5068a02b40fb83bf03720e7c47e88ad070e296c2e181098ffe1d943354001810a079410786cf068a02b41ca86530abe07dc4dd838702a22ae42828001156210fc0e34001870e0b1c1ca8345073e186424180c9047a1ed43db87bb0f821d0c38f870f0eca439c6bf81090782020409482a9000208fc150825d1771083e04281e5068a02b4329820f03ef15f41a285cd0cce409c3fc40ad829236fc5c980ad013614cc3f281f720b206ea107c2c7073e083c59489bb1fe22ac2107c2c70abe0e7c30c8b291376306c28284b1157107960f288df03ca02141a283bf041e1b340dc87470b99083e042820f02922e4c2998da4841f02141a2839f077e11dc2e686d50da600641ef855f0a06281c107447788ee0afc4654477873e436c1e3875b0fe624520f2c1e508ee1b3c8398a9088ef) (ReplayFast.packedGroup 6 0xbbe241886085db0fe434342e184ce1fba10ac85903c1076e2418898833b363c0ce81db042a1b3c0098962842b076c0ce805708da0b8417680130cd2258c19c8bb312160e1c3a08d7f02522e9c795839504290bb626a90ef110d0b860ce82658002246a0edc94d033b015c2368001033a1b340ed839f0d9e0b845d9866905da0e541328a2d0e561c7c19c82751e5613dc4dd42ed800211b402b819d03b60e7c1328a2d1b2a1d6c00982bb0666163a170c6cf073e0994516872b0e3e0b8400989bb20162ae2170c39f04ca1b3c26286cd08c204a4150801315710a86516872d00061cac3c882a08523119c3d4426580260b420edc4c513da09940ed86190a120e940b582f908fa19a442741db898a2ecc1d28a2d0e561c7c51489a5071a076c094843684cb27b41d2819d05222a6c516872d00061cac3c88b2b134a19bc366812f04c90a464f684c505220672150cb2b053f19bc1324291872e1b341d28a2d0e5a000c395879115362cac33783cd11d21da409482658e9e3da419586570d4506760ce834e84c702ac3624227898a25720d2cab9034a26ea0abc8bb02ae272a02bcd8f00ad083e1d38623098507a62dc8d7a82af3e044b9405788da00040ab8a9f00ae27f434586cd0d9e09d455e41978a06176a02bc057155a055e02b8bd7004104861d285650b12083c3da829f1611015e236819702422a7c02b86cf00262af202bc019153e123422a8e07157a3654369875b00ae18640558263108e12bc79486c680b314b403690350d5201640e04121832e11b40f481570d9a0484113415782ae1b3409089a51c0e3bd4395871f03b604a41778a9b20122f5c4a64157860a055c113c4a10d9a0e943e782bb04be0afc0688e070f521cbc30f87450542089c24382e10b7218f20abc1570d9a2a6c13285030a1625341a284c084cb1b343e78e071b2a1ed41cb823d03721da455390170a2a19bc17f41e9852212840cb846d05da07a475182650a06104422a83dd148507a61768503082207a4148846d032e00042bf843f07da11ca176c291032e221c23641e99eea156c0ab83970522065c23682ed110e140c2758ea3068a07a2275c469110e142c239c45512c50c16182865288d3115455c42ed8822140c443429188da065c176851908220bca132c3950ca6186478080ab0522211c38b848d04ca05fc33d846885e7115455342ed85e60db440b83a509d60bb21b6c455129d0bce20885030a710486090865285db115454e41978002065c4fe86cd1cf60b42131c36d06c23c043294197800227f440b800108da27b41768473032e140c20882631d460d142d082f30e2916863ad87f31141098e246800104c611b400085a10c121d6c6ca87f306f216ca179c3950c323c04055884705e61c5c132867b0d91065e4f682ed08e612342d185610b121ed43e087f30eca065c131c3951e0202ac13145a38a2a1042239c0f11166168c87085030eb610443f9837908e516ce46888148b43243c28589c488231b4c34084110d7618942d086a085db0a0c176430581520e5c3b486191e02211c147826517da1454182867b0d4d065e1bc819685db3dd42ad839713da03c445990e10ec61dfc1768ea3068a14640f4c14903d2027443785a900ca0702176c2ed0c66222a2d1c39f01e222cc4b98561183515fe1ca86531e0202ac246826384c60464781811c8aa737fc60d8a7c89d7142c4844473917a25d46c389cc88db04e4525428580da0a1209cc5531e1a04e2234c5191ee6202c7f4845d0816184a102c2d9072e05246df85b310a9054636986ef0d060594354850318ed04e61028a5509d6154c00089d7072a04e40a88a710d5a0e842b281cb08da299209cc5530002275c1a287730da611cc2348138840b154c3ef8a55040a13ae00983ac88d30d1420884690d7618942d042058002154c10289d714aa0e844c78a65142215940e584eb14e21ab4236cbd714d2316424b8f7108da3c8a275c3a10aca154c1a286d308e612de1648c1a88d3146439a420588d2154c52a84b7040a0eb225bc4690aa6043462c800113ae29541d08149072e0d1463b816505b22152086c519021904e609c8a6888d3154c1a2800108d2149433489d70d561b3452a844711a911a600089d70aa60d1446a8a55088e1b341d68473090611a2239c50318b21a0435444698aca12da0e2c13d038904e61d0884d0aca072c2a981930b123dc463b87b50f6e059401f816d1b2a1e5c38f82d9066e0edc1918fdb019a2354234849714ca2b044c78d7f21ce008c09c44698cde13ac234847308de1d5c2488c3f0d8230e22a9c55314950f3628483cd20f5154e6c78553002615f61d68a548aa724e4000855313ae29541f6898e8aa72ecc2a984f11b16275c2b2858914aa1f043b283a1160628422a9c50b14c90f36394823c85fb0bf4467403b8f363dba000c03b00020f3452540018076000452a45438afa123437586290db6380c3cf4109891a0422253c4a7193902e605c8e9517e100ee000803b14f20cf401d80011c6a29e2029c0531f0914ee3db87868a5703040fe44c3858203242a9403ba0e60c1c01d446388de2b520c4c1c9092e14141f3846309d5059e2828f82829b427c54a40519ab21e6201dc001007601441e68167129e30940b3814d129d059e1be82831349014601d800100a21b3430380010076))) (q (q (ReplayFast.packedGroup 6 0x3e3c29e80df027a06fc0dd8127190600b4349409986060bd2009c207152d00461b388e28017002c17281870339002e009801100161314172824503390046009800b04ee002c04c8bb30022131448d833905b20b940ce83b301f73b4c38e827d12a50266009800b098a258c005802121de0b940ce800b0042004488584c50b121ed43f9891b075231dc1498afa80170b940ce80fb082a0264281800b0d9a04941dd85f11bf23d84379853d0cfe16e425285f907fe43ba005c099001619a4110850305ca067419c85b100e1088640b800a836316e41bd84328017026400590ee80e3121c353867d0dce0bb4320400b81f60264172819d082a004448d894d088e1bc403f807100161a2443c81b081330b940ce841501f60264366822102490266172819d01321b4c11041a5839616243da8d9507523c8c44887d1096a413204cc0fb05ca067400885610b121ed448d809912c505660ac8a9a81f703ec366801105ca067420a81a517661184094822105a2057412986cf07422ae415082dc84a70b940ce8011082a2ecc23081290d9a0884168815d15362a7c28082a0834b03ec366830b04a603ec36682e5033a0a5c14f86cf05ba114470d847d0e561c7c43d81a485bb006455e82b7891a21ea14fc2e5033a03ec1298297082a0adc009816b0aca1b3411382bb153604bc3d9871d0e421e5c0018793053e183215bc2e5033a105454f42978d9a0ce402086890d45094e00882e5033a105407d86cd05a208861dd862d0de637e433f85b90c7d03ee172819d01f614242858221176605745594221844203ec285850904a60fb44d888171369094e2858509002227e440b89fc8443088429b80fb81f60a5c1f682e5033a094c15b846107da0adc1d08f7118ee03040b2904510b20b6419c8e3c856f3cdc4dd425385ca067407d8297056e11841d08b2f1ee231dc33780c102ca41141298858856f0e8407b83b305b20ce476983330fcd0a5e110829700262a9a14bc0fb07520b940ce889118ee0a4e337867284d316243db871f1f06445447480811045094e1d982290c3503ee00880fb0026281207dc563002208844f689cb07460e141648dfe81eb1b4c246864281330ecc16c840880ff099c06b8435013201fa038c48900c6046c08e80db0149016e2448e0a80230b940ce801100b6105456388670435016e19c801100e20b940ce8ac701ea1054092837d01ba19a41dc805a81eb0044172819d01ea131407d4245882a049207ac01100e20b940ce8ac7082a06e409282bb102e158424180190a1200ec5d98226807700ec2c3407180220b940ce841500e203d210dc4c5024901c6172819d00221b34038848d0672146c35186e70c8901c600886cd05ca0674038821a81f703ec563812480e30b940ce807101c21bf40088071018208848398125057606e42b08483044e3bd43d68ae7059a2a6a113c9bb0d9e2692110c2e5082a067210dc60701e905663678ab8824b30944b140fb80221b34172819d07720bea038c0110d9a0b940ce83b905f601c407ac4c5184a2b1c13b40718672004436682e5033a0ee417d8dbd03720b6481e804107f2121c07a40418b62199c330880706f616e4343843280230b940ce88090672010400884f105ca0674334807101ba43d42b082ef0bfe0c4433a8c911916094c646407185ca067407d8b5f05b20b940ce903d0082049433483b900e2007413382b1063a14846f840718436104415882b7063a01c207dc041002213c4172819d082a2b1c33482d9176640f405d892d07f2253407d82ef01ee0b245ed889a80e30b74343405b80b601c2069c3f70912108a038c0dd05b2049481e82e10039016e2ab840102b2086c208805b09a212745c1405b88020564814845e80830b940ce8269060a0914008861f0ac22b1c038805b0672010433781b080e30084877858880b71ed43f985f304ed010600882e5033a0c1413483b9048a18ac149861f01ba0ac42788561082a2b1c18e86a70a0616243da87f3008211fc4aa894507462f02020c01109e2073c172819d077209a418282450c560bfc010856105260374158831d0d4e140c2c487b50f2e1a8c31c8415044e060c0b28e6f0c3e03b40f58297061a016c034841f00c60bc411080710b760104297843109de24944a282c9069d01062c487b51baa11e423a8041080e034c38387cb0bee30d46ba8c311d1909a6172819d060a03741dc826903ea110429981410096124408d426986720c14172819d05fe09a41b283730822384c5af426985ca067406e8268844f00841134305802213c41778304861b38ac02d430580220b940ce8415158e13c40e783050a9224b2182c4f104ee2264424894c84d30b940ce83b90cce198434382b704d2201a171ce6f17e10a4e333866106f61a1c122425185c609ca008c2e5033a0044125c0dd1039004619c82e5033a004412582e5033a219c1dc8cff19f209446379023090e09cc57b844f0cc2009c186424b85ca06742a882d9067240f42d88ddb10ce121c149824b162a109a149c06f05261a6418244378a2a3e5a008c2d90772073c1cb8011049f19dc40341fd9ace093c63e418b81ba0ee4806818b030a07f4170c0a505c110461b9836520a10fe6182806e869f33d46768fb319610c1685d887e85ff0ee40e782610e760e5436885e884e7121c13985b91c09) (ReplayFast.packedGroup 6 0x429c0bb8a71073e23f40028047142637fa0bbcda502f210ba0b6c03f027236943d383b5067e14cc3f8836305be1bda09cc44116be0374299853f02ee05c428f8b530fd20072065cac7000100fe7d6803e811f0aa4472403f82722c44065808f007e06240b68563037500fe01f808f11e904e6065808f02723e0451b416d9f02288a09cc16d011e00fc09c416d807e05b400c42079652282a0b6c55f0196023c0b6818903770e8c10341899f0228e20b6c55f01960e1c0e4808f007e001446388f711ba1ab41d180e3065a0b243ad87630c42195488287f308ca170c26c8788819726c4047c03f011e05b406590610e3e1edc3c380191622059e31988e88197032c2b18001077208840b38179037619bc00c85630f0e374c0c44221800a2c4446c8f811429059e002801911b2059c50a40cb800a032c38f87b704422c4431988ea84430014065871f0f6e1e1c00c416d811e00fc0b68221026e0cb432342218746158c10383a30ac6001446082210592081488242218746158c25b416d800a032c0b6871f0eba1edc31984c8840f120c1679104840b0e8c2b186ad070e07245f783c7095a1d6c3c587f3083105b600288e11f02287a065d06111c23dbc50f408f811e00fc4dd816d1305023e01f859f0032167c01f80cb011e26942cf85610772032c2c48179092e1ed43cb87f3137606ec33786b921b2119c1f341bb867616ba047c03f000a023c1c181bb113e20ac4c241bb800a00fc04785610b12065e3e081218eca038a047c977114626740908848807f3eb42e083b5007e0cec2534067876a023a01fc1bb0b82065c1028a9b1b4a1574000838b00ce282c01f83db14b1019e6d2855d0c460cb432a403f867e123403382df007d019e6d2853f0a6605e43d38b81014a019c7298458840b36942ae81bb0b82065c5338a39153a0afc1cf8c1b17de140c094833f0cb906ee0cb85c1131226cc4be859d1e1a267a0cbc5c1032e3c347c8800120c21c7c3db87870eba0e2c54f840f1101065e78685c1134a26ec16d898e82db22b45a1898e82a3141423f84310b0a1ed46ea879708f23f9441f4149800a2a4209ccf0d11c9048624188a28197141400c408f82f2070c3f8806705be2e0201fc3b510690016172803f000200140dd808f0016015c09c80cb0f0e1f7c4fc40cb8f821d9430489ec811f0014172803f0002272a002c15103760b940058005068a00fc02b813902922ecc0cb850509aa23d45e88d950eb618242e7400585ca00fc005805702a2001404781490a0a048406587731361032e172803f00ae04e400583450abe13543b98503074a032c2e7412185ca00fc02b81490a0a023c00281510abe04e400581210ee6267c45480f716e1048600580b70ee623d2047c00b068200160a882e5007e04e402b81bb0242001404782e5007e04e44dd82db1349023e172803f00ae140c09c83a500160d142af808f01970afc3048bef0eb604a46ca81ef02ca313a047c2e5007e0bcc09c40058abe16243e087650c1226942af85890f821d9430487b70e3e097c77a8581011e2a9c1d28c7702da171c06586ad000a3f1a090c1bb02a20b9401f81390016015c09087df0a0a0e9447a8bd1016e0b046ca90ab133d0486884812111d10546172803f02720e94005834502a20b9401f800b00ae081428287df146d081610282e5007e04e44438a28840b0b64172800b068a00fc02b838f181a08143c38a36840b0eac16c87b51da6290a0ddcf0d00150526172803f0a7204e2002c671000902de05b8bd0807f002c3ef803e81eb1b4c7b0403f807e002c04cc149072e073416c83b3049e2dea038c337040900fe0dd803f139600fc0058983146e19445148ef500e2290c04c8505049a28ea04cc3a10aca162400dcaff00361ed2038c03f0016194451483a1146e002c1a280710a0614141038a3a80e331dc020c1650ddd00fe0dd803f12e600fc02082210376002c45d865113da026450282c900e1026631685610b121edc38f8b3101ea27ca038c5630746154a01fc04100e2002c32889a5070a01fa002c5650b121edc3da81cb18ee171c1af8755007e0012038c041071a01fc00586510aca16243db871f16621ed46ca8a9b152a01c455380990fa101c62f8807081330304134407f85923912038c00b0ca215942c487b50f2e072c54f84970dde05942768c7704fe0d5c2378dd8808301040dd800b13f2141412689fc8083002c02089b10a0a09344da40418a0602640388ab9082a2a6c0058345049a1c440208aa880e3088404c85650a061414140807f00160d1414f824d00821c4455640418b620104038429f849a2af203fc41500162a7c751806d10da103403f83db15290a06005824d11f109f63ad8b0280ff01fc7cb801c8133140c110800b0d5e0eec31683450da617c46fc86f307be0a0433f837b1fea026402c88f50a0a23e202cc49100b10886110827d082a111c514429796aa2612149cb55145509f679b8f8104421054129c44716aa269a110c221082a03b40dd82531f0225d419a896a849b1a2412642538442094c005834503763e04281896f0a0a0064103c4a10d02081c73c4253837625cc11082458ac23e0a110c1bb1395081e7e0862e83a7120c37141c5890622ea09ec2d9200a04f4026c1d30099038606f80e1038906ee00582d902f20f8c19b90051b4a)) (q (ReplayFast.packedGroup 6 0xcb446040d781b609bc2b2817b01820e840f88d950eb6035a06dc03f02ae011e137817b01b6011a06bc38701ad036e2b280c1074207c46ca875b1aca036c19682da81b70e841c38565018207c46ca875b01af0b241e3404783ee00fc137804701ae275c5b989f281af00fc06b89c3101a1f043b28f3701b5035e01f80d701c61d7438f8b3113e5035e002831b0f360c72023c26f01ae09f402381f7807e272a023c047007e08240fb875d0f6e1824170878713a1011e2368561008e01d4102427d81ae09bc01f827d139a00fc4de8005137e0de43fb871f00ea0aaa13ec03f04de035c18880e30eba1c7c8308075140a16744e840d784de05ec129803f000a035c4df80db0eba1c7c6bf90e720c204a4040830b1389036e01f89cd000a26fc1c3827c81af036c06b82a1007e158407187630efe1624281875d0e3e439c0408d7f0252123400281f70aae34e41128401003a127c1648211065a1e54266869b1a8d05ce0b9863084df05ec06082a90aca0e840f88d950eb609bc07b83c705020afc4c1426f8aca03041d081f11b2a1d6c002826f12ee26141c1827d865a1f22137c565074207c46ca827c84a71b4c15b424f890a093a0bdc03f15e2094c0bd835f068609bc474435f914a09bc4b5417b84a62bc40bd84470da632a406882ad9e6e23520bdc17b04a600fc578834f04120d7c156863286bf00147c089be869f00fc45d417b84a62bc40bd88ad04df031c7e6417b807e2bc444e800512d218cc3e0876502f5094e01f8af104de094c1a1829391d23e0414942978e3a1c7c1038c7e84a72294129896a84df00fc5788297070e09bc1a7844711950d3e4e688b109063b745ed426f852e0d3c57880050aca0d741af826f04410d7e22388fc86bb111c46f42218392162c3db87c10e3e1d946bf822121cd0d3e14b8f81007e2bc445d4297807e2bc41a7889f052e25921a7caf1069e322457888ac869f00fc44e833512e90d0e4e08f8111690d0654a868b14a9004e00983d9152d0c7e4e083cf13cd0c7640689dc863726fc59889dc862300144df846d0b3a2792186c33f02fa070214ec387001e138414e430b8a461d62182c80d14e50c0e01f89ec85f71c0c18f42f59b2a1fcc64c904c85e701740e142f18f821d9450642ed832e2032170c7cf13a5081601f800513be26fc4b48505070a2784164820513ca17c45eb4205840a2f6a150c03f05410b7616e8a2320c2285216ecb3122062a4c09b8a7285b7001450e42ad8f6e065c38f82aa855300fc4b942a1800a278a14fce0708d90a063698f35131d09be10382698eb6038a103cd950fe632920fbc71f20c227e20dfc211043d05ee071896482930cfc86683b310c6007201fc011041200fa074cfd91bbd004601f801101d200642bd817b0d12144a008c03f0022052c2928148802306fc00881f7090603a423f88c483ef07dc7c08f0d040e07dc00881bf08fe03a400288db11c60e342af832d01c61a9432a875b0eba11943f98f9309b2170a103c01101d206fc2ca41f78022120c07481bf002211fc45340119e1a081c00881bf0abe03a413480e9000a28741c588cb103e07da134c005119a28cc50f824f984e162a103c011130a03a444f8f0d000a25dc157897880233c342af82071efe07240df80e9000a093c2c587b70f821c7c3b280111662440c88a822111e5093e7bf88db11b202447be90e6840f3c3410389a5109226ea103c0e9040e22ba0dfc1bf09063c340df824f000a290c50e82af1451093e78681bf090606fc127803f0abe3dfc07489a507460f843ad876302f20ed419f87f30efe113c2e1858d0cde13742708325090e02d46b68cca849f157c7bf89ba837f06fc07488ca84430e2435683a3160209bc3e44207800a03a42af858b0f821d9410380e31149081e46c81fd85922c020dfcf0d01d223a407488fd007e155c074852502f2369419f859d0a7a06fc46a40b58a4602d20fbc005144230a450a41bf838600bc0b6cc83027e06fa023c39f008d03a601f852500cf170419f806680eb14940368342808f0afc60d403f9f5a05b403a803f03fa011c1e880e909062124103416d808e2ae2074ca4f1686288a03ac16d11ea011e0b6803f008e03a40fe807503133e4400c407580ea120c28285630b0a1ed43f98da502f20ed47c7833f0a6607dc7348dcd06c606242e5832280eb1414442807483fb00fc0bbcda502f20cfc0bb8533028e42d40f14149867e4292074c16d007e00142ad802501d23e347c580e506c2079c437804900aa3e2c1b0817b16221f8c27e8a07219207f2074c03f008e05b400c80e902920f4400c8505004a120c0c4c5630b7e29520a4c3d111d203a628280250ac600141d18e4901d217446ff40e9804a158c46a88cb057e097c31190b9055901d62b185bf11a90096853802502e203a43f240258772320c0fc813b004a14f418d4047808e01d45888aa680eb01d40b680190a0a157c2ca85850f6a1edc39e814911fa290c5588389011a10c4165821104f20d6c1ae87b0808f01d40b68005008e062400c8f8d1f16167c060839d11fa284c1e387610e1e16540838a43011a2ac20c4c07502da14142ca88fd14862ac47c782cd011a16d203ac16d007e156c0c48b111f1a05ec7c5859f0a3203941b081e710de42dc02a84fd00e906260c483d1154d062600c85050ac2) (ReplayFast.packedGroup 6 0x6f6140895282a3008c010828112ba008c14089531cb605946de80c100460a042b0815112b105a601181690c9a008c1408561037a24cc4aa89450faa24920dec023050206f20b4c023033a10740538b210a6605a20dec9390b22258a0b4c02301b30ed40fc84cf1c6d028e1408938809703646a5804b0235024e23f893280b311fc48340239e1a004c01a830300da00d401180591e6e124443b8aa7152a0fa41d481bc806b00d4009807389120c2a01ac02306820162011c1691e6e0a84051805902d2074421c80130622159487583750b161ed43db8d950e3e35f48738d7f004601cc0498701006a381c42641d19e6e074423e830500731b4c01c41d18aca028c2c582e70f6a365470387b70e3e35fc236813714c905a6009829f0606004c14f826102d201b443b829900da016405183a103a20cac2b283070b160cb423f8a80860f1ed43db8d950e3e35f46bf816502520c1a14fc169053e0162188c47d061701b4055861910da045c32080551c22135402b83bc853f0a7c23e830500da14b4265429f814615942c587b50f6e365438f8d7f053e04dc2348a64860f01b47eb4169860e0164173847d02d2004a183c0590a4a01b4173847d060a132a171c06d05c621b2182c3a101460e1c2b2832b21ca3dac88642e78aca028c2c587b50f6e1f046ca871f0eca35f46bf8d6502ca04a41958354843312ac3b34059802608642e0830313da08642e08f3700da21dc24883e900b10a661ca873b1ffd01662b08167140a27cc2c58b190f6e187c3bd86410c063c9201ccff500da21dc01c805884330cfc0f8c06d0a5a1244265417185ce05c20b4c3b304c201b40b98169022e0ac4114854482d301b4291817302d20ff421640cf892201b4578811d018202040f88e5f0a39033623880cf019a1e2c37a84e70c921262051c01301461c9405384f2837b11fc40688830f6e03043bd860b022d05c61d386ad053104061c182c30785028e00980a30da601b443b8af10a5a124421588050bea06cc08e80550c523844080881309f104fe2e68dbd1cb6036406a861702e21f942a282188147004c182806d10ee2bc4296849110da047402a80ab0146025c2a280eb02e206f409f8403020216b2182c9bb002615847868303060a26ac22489a508fe0e8c196870c860b266c0c38012860718645fd82e101563a9a09ec33702790bc61d083c085df0e3435e42ed94261762170c3bd10d10b762e087ae85b70bbc36b40e38742038a038cadb00e101ee1c9807a856f170418342ab83261312154c46d14910a8613680128527064c005419d85ca067202bc2e500ad0a160c9837c8503064c278400d8872003213ec1930cc507461c38bc4802f074400b427b8aca0a5c47e426f890a3df20e1c50519e1004e786801282f726c428289b481b709ec544407780da145c2488af1023a01dc05085a9037a2d3c206842a807f1ec43da4013802628a40bd80db002600fc4f688e90aca12142c587bb0e1e023416590b282f7036c009800514f201b42488877044a11fc88d40d780da035a06dc01301b62a52009c01301b628c4406801302f6070c0028e4905e2001422388c083870014724817b0aca004c16d806d0a5a0cfc13e81c282f700fc4e58013802609bc0bd427d82ca0cb4007426f870a11fc164845282f7004c01f800505da278a090c56302f5004e00987cf01b600fc4f98205156101fe1cf89d68027004c1048121002609bc03f801904fa1a2c534427d8da618b4402407f9e6e01fc3458a6484f71414543426f8242036c55680db155201fe1c2807e83ef39bc213412181b600fc4f989fd007e001423f855f0b161f0409089e282af0cb413d4013802600fc06d8c89140a0e8c1f087630efe17544f94013802600641a7800511fa0cfc1c288df04de0bd4134401382ae065c00941578026036c0ab419187420e14304819105ea1d6a0cbc33f0fb5059e23f89f282af01b4248886d10ee13cc05084030b5639ac08d411580da12444368e6b022903d610889e281b703d40ab80db02cd03d60cb815701b600fc3da8d9503ee27b447485651a6e15e407a8a5483ef036c00c87b51b2a07dc0ab819711d2157c69b8f3714a907de0ab8302832f055c01f80db0c75055e0ab80051c9207dc1d08a1d032e1d6c44041979b2a065c0ab803f1fb6272a0cbc15701b6232a0abc1571912055c06d819704fa006434086d30be21b0c46a861f0f8d09f6104838511ea01fe282807e84df0e840c88aeb097e23520cbc157032e081616483a1070a408422982070eb5065e06d88fc82f70e8c57f415781b60d3c2418005007e278c2b081970b15036e00980a90509011e3f787130229004e00982090409004e01f804701b6055c18f8205095215840e4817b0182064c00280130d5a0ea43e88b351106171c3958d950e621ccc38f87b50ffa0c147a7910f08ca04ac29884d90c921bb43d0850c840b055c023856101b6001416e871f0f6e0fac2c54157807e05ec0ab80e71e6e055c02380db052608120abc075040a011c2b080db02f60304002826f14f2055c54d426f808e036c0bd80c104de094c553426f800a1f44395871f14f629e2102c0470605055e830871d14aa36547e240e387520e9452b40db808e269206bc52d067e095a023c0d704de036c2b2817b01820e840f88d950eb635942238047000a)))) (q (q (q (ReplayFast.packedGroup 6 0x195c19f8ff4826f02ac3668a95026e0d1443581590a0a01b42968256826f02ac02382270d9a29e406b813702b205f6248806d100a1d2481a81b30bd617ec27c41378392157c282849720c204dc38e87210e3e1e4c3db8aa70976161c356843a81af02ac15d80d70b061244036904b044a446a05fc48d05c2446a055c0ab008e02fc005817d07423cdc0d0848d077a164c0d38e1b0e56365438f875b035244748048581150e020407141a9931e266c1248982834f3eec07d41a1815602fc36680471e6e09f40d4417d801606dc12989a5129a29e45688a54817f05f405580470d9a069c0ce8167034207f41de839b017e246c4eb8c95139507f63668047015609f47a8891a8343242c4b981a104f902fe1de80be836f09f44a641a78d9a36a412982ab123505f683989ec82cf00044f140ab815612343668253067e0edc10482710d063064299853f0d46059c0be84e908ba16e4117832082cf3acc227866d0b72174c27f407384a601ca055cf37041213543668167015503f607e86a282cf1244036852d10da201421687492116384207ec325089e0c8c26f836306e6193c14640ab8156011c26a80d70a0a05ec62c8a370d6a2aa2055cf37041202aa075c06d100a21b457886291cd502ae36680470156157c26a897301fa27e40b385870f6e1c7c83089e3068a00e2055c001027e0b940b74047808e02ac075819d036e02a479e855b091a0ef409282bb0a1207f40f28e49075a0cbc15f858f04d61d743af82d10f22000c30e87050e3605641b08129092e12ec0d383e902ca125422c41fd81d6011c0db80ab1e7a067453c83bd05760b844ff8a54836f011c14280eb0d9a3d0c09240eb9e1a011c0758ad3032f056428280d681d7011c055849100da14b48259035032e3c340ac8eb90a0a0bea023c1b7021202ac02380ea81f724e43e3892c81d707f424680a916a2046407d80ea83fb1234054885307ee148470580d3009e1e1469c4047836e123405490a70e0a1c6c1b1836106ca04ec0fe8046843719fc67041fd867e3f24341854c836f02ac366810120e60aac48d81a9927227ec4a941018d9a14b458b403f8abe14142c38b8f007d02ae79b86cd036e1354055812500da124481a85e51cd62bc2055c101015605ae36681b702730a4c53c40ab82020a1428480ab0d9a06dc1688aa702d608cc396800306621d3c0d4813300ba214c54d41018526079405586cd036e0cbc1c18293050a0b4413583bd05920aea055c6cd036e04e435981d1043501e60fe80ab01ea0404149809313c601e44cd8ad914f2386c6ca875b04a60ef42368609143901e60b582930a120fb403c827f14f20ad423641fd815603d4080829313c61444548419193360fb44f1410181ea0004359809301ea0004181800503a202ac410850914f20fc454840f58156024c07a810115b2042412985470a12157c197838307de092c4eb410181ea02ac0808bd312e60fbc11689a4820303d404985430156142407a8bd30abe2694224832f0d66092c4c740f58156024c0c88f3d044207440808093032208840e88f3d01561f840558093032208840e88c0105ca14241f789cb05c203d416481fc8443024c0c88f3d015614242af8705070208845538a71065e092e1cf8afe844306440498f3d01561424110895714a90886049870507020cbc090419181562f4c37f80ab17a614241978383024226ea080caa707de2812055c8210046002c4a1802301562532071c6d31f9209c43418c190c4a3ca44288d4f0b7102ae071809304a602ac011800b077a246c49c83dd1259038e011894d0156038c04981911802008c4b1891b020224b20fec82d1a6a3502080c383020209a20c8c023123611cc49c40e38156024c24680e300460e0c2af809312c6246c48581010e3a1ed4830851d221e16244ac80810252140c83140e3804602ac0718963123624e40c8892c81c7008c00583bd012502ae049848d0156042407181d181ba2222055c0930496024c05580230016116a055c02312c602ac0b4c023129902ae05581690b3a060e011893882d3008c49640ab8046002c049848d0156186444b81191e521e743c7818303f103ee054848d1112012408e40e38126157c0118d8b0e3602a44b1892d129a24e43ea861d01822d442f3865a8127038c02cc0930cf20a040118963012601641408023075620ec77e833d06c603ea049c09301c73cdc011828101c6254a0a8c0d121c9038e02c802301471a2c05140938126008c14089628127008c140894d0126008c005805900420a04071893f12a20e0c080875b1419038e01182810042038c4ae410185ea419c195812081c7016423f83a90d5a15940e581d08127008c02c82810202008c140805902d2008c140805902a201640718455004601641408021126e1ab42b281cb012607462c5884308621ed43c58d9509ce35f20b4c36d1261054622a893282032554345893a80b32084080805905ba01640b4861d02a105a602c861d02d1016602c8100828b008c48d41018046074202cc023001604040a986b3028a008c140894d00420a044ae855f00b20a641408277044224b202cc28111fe243402c81fc828b008c14085e9028a187c4a6828105320a0458c89628203008c010828104ca25742af894d127204042c5829988fe254a080c7c10eca04020e8c2811235) (ReplayFast.packedGroup 6 0x14940ad8a9517be022c391877d169610a430180c1018e18fc16886270c560ee442884f90562058e18c8ff480e72f74028406180a203ac00686cd08ae06e411382bb1ede1c7c3db8061024a0a1408a807300310456075800d112a06e2030c0eb08ae089c00681b905763dbc391871d1b2a0224028852500c200642b08115152a2a9c83882d10772383c0608428822b115c075800d044e06e415d8f6f0e461cfc04480b480c303ac22b8227001a06e415d8f6f0e461cfc38e8dd50e4e02240e486cd0abe02d454a848500762d742188061154d02d605a860302c501ce139865f2061018635686030a6218fc26b8ae480a303ac22b857d00c203ac22b8051024a0a146c580eb001a0184329845702d60434113405182d60144163800d00c2194c22b80eb00e637a40d4815880e705ac02882c7073e115c075822702ea0454039417581d6089c16386cf02fe2ac208ac06102d6186424180c90229014600680610ca6157c078845702d601440d38de90b9e362c54a84850b91014622b80eb02d6089c0288a9517be1c746ea909d154d014622b80eb044e003403086530abe1b340d383a702ea056483080510e3a195c3f9852d1f722c34350417580c2186429288531732108403285d6822b113408a406188ae03ac030857c826f157c09b406188ae03ac15d817500c206cc1cf86cf02d60b0422b80eb024a09dc10687630efe053441e8158836701840b5817508ae03ac09281a7035e112c0ac41af850a0536243885307ee14840a18423009e21bc705878520c501860a686cf02d603ac0308ab1058217f4387876101550186075845702ea0184168878102b205ac160800d17ae00640d4c52d038501860a6816b071201820a6c45702d6069c0a681a702d605d422b80eb03520b443c0820f17ae173a0d4c1a7056605aa0d3c45701d62a9a0bfc4850116032408a417582d603ac22b82bb173e089a0b5c0eb001a06e433c80eb02fe05d400681b902d622b40d4800d01d615840d38adf08fa0fcc38e87f3050a06e436684d5067a06bc0be8b9b11fa195c1d38ef2835f14841fb885b0c69069e142850b034e155c0be41a9925200620d3c00d0a06142c284817d0032121c0d0d03107ee3ddc0cbc65f03d221420bfc0eb001a17840dc417d801a23d20bac00d113105ae00688d482cf034446a415f8ab2431a086c483021904de282803a825f2eb406283a5103504566c1851c821b14242af8ade81d708dc839800d01d623a4075800d02021f3c00c89ed079a2532075c00d020203ac44c88bb05560ab419785df1c0e232c3958d8b0e3e0fcc45640eb801a3cdc07380eb059e327a075c0c9018e275a06bc383065a1dba05fc483110902ae1c1832d0fa501861968200808f391c76a81e2808b0ebc763400d88ae003201cc38d01220774391877d0e4e0724030401785920954108835305dd00360068047002e0114010803900160ef415d8075017e0b8416482110b0614546a04045808e003403b8016807300e40068075008a002a03bc6cd10b901862718219105100e60068039044e011409283f30e421d4c0238a9f00421b3417283bd057604b4224833104220bac32b86890a2a1a82022c6cd008e217454f4039807200340238a9f008a05ac03a810d024901160068047153e011401082e5077a0aec17080bf0422160c28a8cd6808b011c03b8a9e8073003405586cf14e20034023805700ea035c055804700ae00e40308021077a00341cf81250576011411340d781560e7c006804700ae00e40308021077a079409282bb065e0afc106875b0ebe365400180d71c0e0b4206bc57b06e21c6c382815902520d84285860081572954006804700ae00e40308021077a0aec15e8f9105a2105c5534073844e1b2c0ac406197ae00e6023800d002f2a7c3678abc801b3cdc00b804700ae1b34006846d02ce2a2401086bb077a187c53c87c7143900363e78017008e015c4ae800d153e0cbc5348aad077a28ec2c7875b0eba365438f8e0707e627f408489b4802f011c02b801708da1b340b38a89074a1aec30f8a7901a2381c4e3872f15021d1403983491439005e3e7801720e6011c4fe8a6900c22ab4039803880c33eec4e34017802e41cc02386cd153e1aec312830113da269452a84f51535005e02386cd002e02a438283611c12086c08a401780ae1abc00b80ea807315d451d40178a3215e434086bb1c1200e4405862506c23fa4590801703ce1c0c864851f00c208d201cce0906c205d40bf851f03c206bc01c40518a0a2e6a023c82101560144005804700eb079453c404780ea02ac023822700a2049413e8509025a0fcc390800310a6017461e40758156011c028812504fa089c00583bd0576164c246850909aa0564097849720121c843c984bb07d201d4199871900ba0b8421382c91cde31d203ac0ab008e089c028812502b204bc2848497001609f41de859320121c843c984bb07d21c746ca815f0576123426a8a79154e08cc17082d1066208441da901d0e32416c65f8cbd02ca0174169869703ee0ca2028c05108ee01d2028c6cd00ea05f405580510d9e035c54840758156065a028c07508ee02ac03a8345026e12343668159092e1414036852d1fea40d4354904b0cae101433783e900a2436203ac1370156068403a8158834302ac3668a79008e089c2828497097a)) (q (ReplayFast.packedGroup 6 0xd601a80cb001a00fc03c80350f9e2a2201fc035007e00d41168a78807f00fc4f1404d872a0cdc026813d05b2364480282d680e70d8c05a4063801a06444a1403f801a0d7201ac6d3001a00d41408073065e00fc12985f10de6006467f8509061d00fe839807300ea003401a803f0b6e1d7438f83f300c61f3c4da40739e6e01cc3e7807e80e71b4c006822d20e601ca031c00d07de25ca01ad073006a00340318023012603d412986d305ca0ef405140638da6003479b80e71952018c042409d89061cda042c8bb0192275a031c00d0da63cdc0738ca9018e059a01ac22d001a3cdc0318035129901d6056800d010a024c12980f502121234054807501c61f3c04e40ad801a021404986d305ca0ef412980f50212008c03a80a3923603ec4ae861f0d7502761978383001a158443985b715fe1d6c2858d9513ee381c5314085a0e6021204cc77f0ee102160428075001a02740098099123605341404099801a004c2b28099125a322444c409d810a01d41c1800d1b163cdc329803f0abe027445d89f313ae1214592409d801a0a042238209113102661c1832f07de003c4178018810b0b9400680850af21a0407880210026156c3698e0906c2084c1e58e3702c2048c28a84fa810b1b4c00c8075001a02140098099001a121c68e81db07de071204cc00d00260a040de891b1e6e028a042c0750032362c2af8f370706003405f803f0b1638043da87c11b2a1d941e2832b010a22ec16389d6810b1b4c0f783b70d063f240b280fc80eb1f3c03a407f801a08b407a8a9e80eb08b403a800d00f22a7a03ad07300c501ce0738ca905fa03444f640639e6e08b4474800d042d016e0068d8b0025015e38f853a80a30204057809d0a56041a020c05b086a0102010c00d004203c40094041a082143c1fb814300c610942a5403f874201fa01dcf81143900e600680131f0224b2012c2610549005e0068f3d0125003602b84570d9a005c03a800d001600944358159037201cc2428039068a010416880010ac200ec15d86530c1e02ec05682268077003422b81b9090a005c03a800b00820b4400083b90a5a00fc1138327026e030470780188073015c22b802500e6005c03a800d00160d1402082d100020ee40e781b90d9a00e41ca865304c21cec30780bb1c2a089c343808b010a18fa01cc45700ae1584366801700ea0034005802510d60564039804105a2000415d852d007e089c0288038804b115c00b805700ea0034005834500820b4400083b90372219c01282bb044e15847b7808909061c8c01d870f0a0602ec00c8e0f0182334c07040858c06021202bcf37002e010407589e30d9a09d2020c041090602da020c04108ae005c00680750016015c04c824d0031026602b804108ae005c03a80990189015e0208457002e01d405b800b068a11b402b80bb051503160c382ba8133115c00b804100ea002c1a280990177115c00b80750d9a141415c8158813302dc22b8017008201d400585650076026411340b78082115c00681b880833cdc0208483016e0104005801708da1b3405d828a816f010400b800d0d9a02dc00c86530be21aec236861f024a287205bc0410906005c08a80b709aa010400b810d018a0b1c5f38153150212e4040899b05160e640af80da821b005c0868be7143a0234540410d88ae005c5398b65142902de26a8041002e3cdc23680b701b60a2a05bc041002e02dc79b846d0c3203142268be6818b115c00b8a78816f005c08a8041002e0a2c2828a870082031400b80b7058e28743d6814d133502de0208457002e285405b814d1325010600b800d0d9a043409780f11e6e0064236819d00820e943b9834502fa1414374866f17c104be00b8115025e003422b810d00162d3400c877302fa01042b283a503de1cb437c8ad511d2232c15f8290825f0034086800b169a00643b9817d092e141402085650396161c17c87b506ae36543cb878b08c607b2092c2c1025d045679b846c821b005c00688de81d7005c3668da9000102ee2818b16816b21bc0f3403981762a5c4d38a9d0ac243c45768038810b2d2c585823c80c3157c2b1895e80a31ab401c401781d6005c22b815900a2049400681b90906158421e405181d6115c296801702b2014405a8227007e0184168403f801a06e424183b9004a3e2c0398019086214145c5803e80c300343668085001a03ac0dc850500c102d62b0800d01d606e424186cd20c21c7c3db85870a0a021642e801880c308f43da8d951fb641c4553401780c203ac0428125035e005a042c0eb00c2005c028800d0a4a0214078865303f60e64600910b05a2057c0398081001a06e424281cb018e10c4214872f0f7630440f6858706ae136c3c6408581d6018415d8525001a06e417281ff106501ce32c8a9480c30144407801780a203ac0068061077e0e0c0dc8227002e194c086800d0ca6157c13083bf044e06e436786cd0a4a056c55881c701161c743918d950efa10a47ed8b4b01820b4430183b90c7e0ac4313862b10a2058c27c401781d601841df800d03720e0c36782bb010a0b3438f875d0f6e005c092832f05e204540c482d0802f018436780eb001a0efc0dc82bb010a1c8c39f8227011202d400b8ab080c303ac00680610ca601cc0dc822702d60436086812482d703ac00681b90ca6157c02882610d9a) (ReplayFast.packedGroup 6 0xd5c77c87b5008a10c42218a96808b37542af878b09ca0442008c0010022003401180450126074448d4045801a00440118093008a01340008c01040a24b2026c00d0022005c0b44045801a0044010c0230195004644c8001001a004c0fd88bb002202ec0068035000207340098b1d00421524356855f001a237428281a4804323a401a802100230034009839902be026c292814b0ab200041308010804302ec1c1800d00f623d2008c3b302e622e4803830c800320840528011009a0004010804500fe1f343ae871f07e6263a022c021014a064c008804d0002002c00680b714d626441f985610e3e1edc0c68bbb0b121a242518a6680430134022807f011e008430e804500fe023c010800b014a0a14026870506c20e8c2b18099032600440718b510bba01a6034843681330294008804d0002003403c80b300fe1f343b1809911a902ce0068079001602941428011009a000452b88d707060cbc2418a090f6e1f043a887650b6e0f241a882ed016642a468a40a58022029449c80bb801a004c0118652814b00440068079014a02ec7868901111e3e0441d891e817701341f280a5808a003403c807f0042023e026800109060aba03fc01114a901ee282804b865a0482022c01100fd008646a8011801a00845948010805f1edc3e0871f0eca0fcc3e689a48023002c00882850042158c0268001001a023c03d80e100f2123402580eb0aae02ec1bc87f70e3e0fcc2c48503136a011424d85a5030a1e3c052802f023902ee05d802081d7158c00680bb17760de43fb871f07e626c2070c00d01ea22b203dc011011e013400582850042003403d8f3d0d6e23e2047c0110042158c0268001001a023c070800d06f21fdc38f83f31349023e026808f0c3a0044010804d000200341bc87ff0eca1f34474408f8016004414281930042158c0268001001a023c03c87050e362d441b080bb1776041c3ff87650f9a2a642ee802b086d023e1d3856300160034030865301762eec04740bb801a212a030c509001a1814474401180420034594804d0022226400680791f22257202cc109121500467868021001a2ca402680010042004407d806100b20034075810d04c602ea086c04d0002008400880fb00c22262075c04d0002008400880fb00c203ac010804d0002041c3a587f6821341844ac4107801a0de2075c011121501860268001004203ac00680230026186403083b509610186030865281d700340118563020e03ac05f858a820f150445340fb874e0b9400680fb11262414311837901261e8c79187f708fa140c38f910f0a3a04a4635869481fb05e43fa40598016003402c889881f7003401188e881d707241c183a70f6a1edc3e0871f0eca443c1e381710789018645688f500af003402b401180420034594804d07ca0084026800d00c2004401180931b16253405dc59d12590046329801080c3003403c806100b62262030c06100410046005800d002222342ce889280c323a42a088f08043002c010804d0002003405d80ed00c203ac4dd8bd301b7194c06d40eb81da002c142800d00f6362c6e780190102142452182c10a69036e7c08a4280c3008402680010016003406d8061001606bc01040bb801600840268001001a02ec5e98f91157902ee06880bb001600841428f3d11f902ee0058021009a000400680bb01b702d40ec875d0e3e0fcc4dd40bb80c2013430e803480c3008402680010ac2002c5538ab9073e0212010c0bb001600844b1804d0002002c00680130046194c2af80db073e0e0c0308035122e0b1c3ae871f137644145f7851d0a4611f463640618706194c172800b001a018448b875d0e3e25c206dc00d0046004c329855f009a036c05a80eb058a05e419d8f8f0182120c29282f316ad03ae00680230069036e00680230026194c2af804d0002002c01a89bb15721414241831480c3002c00688f7115e015e02b90608043013400080bb01b600340058059004224344aa889b00c2093a06dc00d0016016402680010026194c2af85950b161edc38f803513760e2c0e340bb809a02ec005800d1b1600444b140bb809a0004005800d00b2008400c855f0b2a162c3e0876501760e0c48b88fc817701341f280b580162a9a026c0b513ae02d4006804d004606744f180eb01b602ec05a800d12e603d614a83f281d701340068023033a02d44f180db0176158c05a800d009a038400b89ec81c3188c08f40db816a013400681448177031405ac0db017611b42b2800d01c202d405d898f009a02ec06d80e101d6003404980f5008229a207ac00d00f103ae4c783a914ca159400b846d010a2952071c46d14c6021452840e1817600340c1804c81b701fc05dc00d08aa02ec006804d00460674005896315222dac1f940bb801a115405d80d1801626ea05dc00d08aa02ea042c383010902ee0268017074a15940068023033a002c553896301762a42065c00b12c501060548489008102ee1c1832f02a1013602689d7001a02ec594804d018b002c50240a38016028a05dc04d117502de236800b001a26445e9893a816b0a5c1f940ad875201d2051cd8b050901fe0058a70809b00340268b5500fd021600686dc80ff002c53883a500eb00340e9404d806a23540068454806b23f4005c00d006a001400586af00ea0eec7e1804c80eb00d401fc6d304e9))) (q (q (ReplayFast.packedGroup 6 0x3c00b801100360034010802f0ca600e45fc83f2805f008428184d50a1243bc1fb8853090e108c02780391c223eda010c5030016003444c85090a160fcc00c88f5093609ec7cc88ba8037004400b800f0a060024000890b0a12142c00c89b107ee40c4332865f090e1a1c7bb81b110a1004600d801700220034140895318522262008c00d0502004200dc017001e0114005800d11fa258c28480da802f0034009801b068e005a00dc00f0036008401a8041001a004c07880bb0abe00340dd800d0026140c01785ce808302ec2828503001a004c078802f11e900d6007801b004200340098001163a003401a8c29152a02fc15740358176141401a838b0abe0004006801304c223a40b9832d053a191c32a88bb0252187c0bc85a700d6082a01ac00d11ea30a455440218042003c05d8505001a004c0788503001600bc55c402180360e2c05d855f0012002c0068ab111fa09bc0e3401b801e140c010801b001a004c078802f87ee214c24380651d1e38442114021801e008405d80450012140c000800d135622b42ea87b505ea25cc19f80348043003c00dc00d002603c4004817a80230024485400f801a003c01085630022162400680010ac607241c587b50f6e1c7c830910f026a04ac00d83f30046246c03c8ae912b9006e3f98d950d5a0ea43e8904d1e9e2bec10180cc802320840108563001a003c011801b00221622010c00d001e0114017800d004100be18983f2801f208400740179b820002007c017001e00bc0208563001a16243db871f07e62532017c00f002e006c00489a4801f005c00680bb005e2b243e087650096003c1d180d6801f003c0068013005e02ec56487b70a4a005c0258c290e3e443c094851d01022a5430c828f20ba03a2025c8e900830cb4352402f801e00bc19f852500820cb41678d5c8083003c00b8525067e00040068563001216243da906712d600d60bc814f02d900be00b80090892003402588a4802f002c0068045006a00bc02086530032005c7c8898a8083002c0068bd312c500be005800d113623ac0178bd3031100d6007804500121124000800b001a004c05d8ac90f6e1c7c28e910f010204a401a8525038e186414785bd01d100be005800d11360fb445e4011801200bc482400f8012003400885630b121edc38f804107e60164006801100820e2c007804b001a00442b185890f6e1c7c53d80418012004402089b0803b073c1d982610722372c1bf80b1013e0b7c3eb854f003901060208009001a158c2c487b900061edc38f8059115a04cc6214041801a01041c1804a80830034009800900022c744d240118016011402880450022158402040518176015c55c404580120342020c6530176002400685890f6e1c7c1f9910f20c20a1c7c1892680370e0c004800d02420cbc3bb4011801600345e98010802f0024005800d134e23ac1228a2a8023015c4ad400f801a000458e80128013002c0048285002e00440068079001e0a4c0208a88802f00240228293001e004400b805b1c960004005828503a201d42b189e300362a1a022c011002e0142008c0750022002c0048285000230040078293008a0cd450e401180220f94028401180120a4c007801113c501d60078009052601860058a90802300441d0807500890046004800f0526278c00880ad00890146007813900110116004800f0526237a00dc3a900020034285801b1775003e007800b035e0022007c00b00120a14000800f03a2018400c800d008a300403f85630f9a1d8c3bf808517761d8438783b9052628dc1668483090e01440df4085801a01fc2b187cd0ec61dfc5dd88f480c30114004800100160a14600800f03a201fc3e687630efe0e8c2b183bf001a1dc4030407f865e00d42b0800b001a2ae452186851775003e0078045001203142b183a3010a27e2007c00b00120a140a68001001600241428c01001a1594022832f070621043b1877f17760e8487280c107de0a4c03f80a9091a045c04780990766003a04cc48d146a0b843f5408f801600240068565008a0cbc1c188410ec61dfc5dd8ab880ff002c022800d00121594197838310821d8c3bf8bbb00020a14600875b00fe081c2c5407f947211ec47b400f801a01142b28009065e0e0c00582850742439406080a910821d6c3f98f310cde1d8c3bf875f0006003c0b2855b0002423c1b28769025201fc28185c51ee6122408b841308b101fe006858d035611f411140458cf2011202dc0a3001101160058009050a053400480110ac6003454d850b02662eec3da87b90006011462188e8808b1fcc6ca8001001600241428c0114520044149800d015212340e889ed0fa23d3c23581be802319e405a4009801201fc02d83a3008a0044076800d125a0f843b1877f03b6016c00685630b1501fe02286791299002600083b300b6158c022801101da00341308c0100660b6c2c587b5211e002441d891280b7032c022c011008a01fc02d808f0002003400981fb00130e8c0008261073203b40e6800d076602743d1861f1b8e01348278229045600243ee818f1595023e0068013000207ec22189ec80ff0114000800d002607ec062404580b600440068b55008901ee13083b30d621a1c0264045801a111c022404d84c20ecc3588dc70456077c308828c808b072c05d800d0016074c24180c70c66) (ReplayFast.packedGroup 6 0x2cc1d183d6810f026c07080a28063208406e8f8f1dc2033c01882ff017a032c199808719d5032e770800c80633b842e080dd019e026c5af82dd006202f40588cb3002502f61dc80dd16be0b7440e8317173a098413384910179030e848909481370ccc198809a817f0efc03c81eb077e03b400e80e7018e02fc0758c9e817f0e8405f83bf019502fe7ef820c815b3c7400d406f8ace20a2027c06f009e108a041c6d3162d01fe096808280d30b14034407580fe026c1c3807480ff0e0c1c5807e81233fe402d408d818e032405b406381da03a403180848087010c01c4089802a02ca043c2c90071020e63180d3196100b610e8e47005a047200ac05f059e00543b0870f17c90056167801d002602ac00a4081819202d2021c01d002611ec02080830ec21c3c5c680b300860202041c01d00260cbc2c78015802a02d2021c01d00260844136805f059e064c076847d219e010c05a80c918e22e5c6554043803a004c23d80410422017c167832f070600543ae87610ebe1cf43a8870f0e72000c12d82590106040c13c80c306a60d6406b82e9016204c4021408380be00740098211065e0b3c23d8041002a1d8439c825904b61d7c001875d0ea21cf40418089010e02c4021c5e304220cbc1c180bf029a02a409982e90346055c16a804306de3a0a00ac2cf003a00540094081803a004c108826d02160204243821e802b005410686cd074636a402a4079801a3cdc02a83a3003a00840094073803a004c006833f059e1f62032c01d0025018e03180ad012201ca031c08d011201e2030c06100ca0e9c031406187460e7c03040eb85520b1c04d40e9811602344c140e38d5a0152070c32d0139036e0cd80db032a067c66240db98d2066462e40d7870e0f52003c0070aee15545a781470f1e20e2069d05720bd03461cb8768800300047cf40cf80021b5a066c0011405032e0009002818b000449540bf800221f205dc001141d02de00089d4816b000453640b380022aba058c001137102b600088ee8153000455b40a580022aea051c0011295027e0008a7e813b00044a0409b800229da04cc001151d024e0008960811f00044e44085800228ba03fc001134501e600089a880eb00044cc4073800222aa035c00114b901a6000898c80cb0004529406380022a92030c00114dd016e0008a4080b3000471c8aa280af0e1c738900a80ab000455f4051801a012e0008f0b00962a344dc8051140200041048f37156e13d453640518da604fc0b7404b80023c2c028800100963c2c54689b9157e000455d8ab7092e1ab40e48569048501465468aaf077a28fc170833f1059012e02585251e16019c0008a03151a2aec5008abf0ad2033a025c0011e1626e2022c0551c2100f600088fb0047002400c85190046000401e8aa28023002400c8f8d00223e2a01ec00900321464011803d0da6002400c8e7b007b002400c8f910036002400c8001140200045018077000200f2020c001140100f67ed8d950eb60f8451f403b8ade2f3201cc001147d00d60008a27042229da017c02f000239fa017c00111ce232415f88d28037002400c801b07a614641cc868903020524405809b03cd006e00480190d12006a011c5731941006e00480190a52039c004801907a6043c2d4851910163dcc1cc83cb0d92051c09d8154801300247ad8016801300f40008a8d00120ec400080090036003447d8001074605dc50080219fb636543ad80d6803700042cd800980363d6c0048a4b00361efc00d81b50042006c7ad800913c603fc53c402180363d6c00488de803b0004153401b8012004c00bc0011859004e0008a8c80230d847344009801206d40008a6d001206d400080110012004c1638017157e006c51f825f003a156c0648c0f0cde0ed40bc833f01fa0c8c431805300e5007600080110012004c00b82c7157e006c51f909f155d006e00085690d5a362c6f48aaf156e125c84e901508621e0c1ad8756802f3eb4004401380020f445514011801206d4005c00111f5002671c800114da38e40008009070623ec50082c70ad62dc45e8872f0e8a1bec0808abf0016105c51f400b800242744138aaf04ba2f22004cf0d0012002c6c5800d091628a479986cd14aa2d0c474400d80022a8a005c00913da23a452a81f315290026000800b0726002455f86e51d9900263d58008801700045518b59154d002600081ad157d00161b081f8800300340048005030e0002004c82100220004004800b15d2003403c8a888013002c0068011004600240318013001604e2009c00d0022002c011894280230044009800b001a00ec00d4013802e002c01080010ca6004c006894302a6144430c89e310060072009c001001a004c58e8021802e0044005801b106e29e200dc00b11bd005e00580608023002c004899a801f195c800400b802e0044007850300360fcc38f875d0042002c00680930aae12340d0400b801a01e4049800b157a1f3454f82e101a61b8473782308043142c00680230002002c8778ab90ac60a5c57489f88037003404980790046257400d8021221e04a48204021801a008c00589630ac6000414b8ae91235006e00680230002024c03c895d0016258c2b1800900b20a5c48d80690315005e008800f001a024c01180091216142428589b51362155c818848907ee065c20591188023)) (q (ReplayFast.packedGroup 6 0x3c00680050c2e007c04b828900f5002600380930026000c0208009001600fc7b587c2802f0cfc003800b00b201540ea80110096060428b806d038204a4009832d00ee191a008c05900aa000c020801100721a3c05a8017000e002c19b824d05c5005e02c809306720b245d440118022024c1ca8059070e000c0208339030e02d4703872b0e3e4024054866909ee3caa008c00700160cdc0c381f0801f3c5c322400d802a1912003c821001a001c00e800300260084020400780120e841cf8f37000d002600180cc800f000c05b400580720b2406e8cce800741cc41080090006033c0078005014602c2001c00d001e002400180310049000e00780390006002c030800d0012005c0038aef0eb61d0c3ae802f0022024400280b080233d5c05a400780260cbc0494003801a000c30e800f01ee018405e80110d9a001c074875b05c21fcc667805b06f202d2008c00f001a02f4001861d01ee02c4030800900220cac19c801307820b843ae8ccf0e3e0fcc00d40118006003c11f83b5091a190c32286e70c2a0a6c32580b8801f0024001800f0016187401885ed019e00340588061002604b46bf871f0eba0042007c009001e00540768619000625fc290885307ee013a007c00501da010c0584009800614940338008800f02f41e340038006002c0038821001e3e4415b844500a1003e001800b10420034054800700ca024c058900b0e421e4c00c85510612003c05240198006002c00380650162024c000805510420034054900b0e3e1d7401880b5074e004c008c05f0419000e07688210005001e005803910420014058838d015200c405a825f00020154071800d057e003405881c9006202d41d383b51f2215b431180070126402c02b871d06560382003c2b700a1000e00b8013001a002404980a9000e002c1978133002202c48308f910e4200640018507202100460028006801303c40054007802e002c00380410152004c058800100aa418438e8d951b5e01e405a4007801a002c0118041001602fc0494001800e002400883bf0eda0002004c01100161f3c83983bf00020064004804d0125001e0038011845a0032003d073008200e41648f371f920d3405a4005800a001c0088283002d004600380050022362c039401b813a08440624011802a0044003806a80230014003801100360ed4013855b07ea2d440158d3f079602bc1b1882510be036c29e8697024e0ca4029886e80570014003801100360ed401383f5001600ac0fa80ef015e38da015c005000e004400d83b5004e0fd45a88f9100560fec3d2882505be0394019842b01f2131c19440338d3e1a5c34e825080570014003801100360ed40138f91085a1a7c0224027800e002c00280751a7e009c02484d2803700142ad8d8b008e0f94003800b01f600446758ccf0136032c01a401187ca0da401e400784720016015801b015a15dc2aa8011000e1ef41e580a1012a1f94002401b80560f9400d8023006601fc005403380560f94011800b006201a420d836b00fa2da45b680b3002602a405a80a5092e02ac3b2806e8057033c0158033002e0194034807f175200ac01980170f4e050429980810476034c06a863701ad020618b84b280672044015ce39019e0f9404d803301f633ac015803301da0ed403a83e501f6370c06740758c6e00a474b81f4806700ac01980a700ea01ca03fc031017a01a203ac0a10f8900ce71c800a805738e401540279b3607d429981e3004e03ba015c3e5019e00ac00580fb1916005467780f3006500ae015806500e701cc034402b8aee155476787bd10720d8406a88750056124a039c031017a01cc6678015005901ce06e803880b7016c108809880d70f940058023019d01a61f2800c8037006c032d0d5083a2c8405384450a660ddc06c40458c8601142134063870609aa01fc0550026024c2b8832f007d017e16180b480030004296808280033cdc000403f85ee3592000c03f010e41cc006803f002602c401f80cf000201d405a804100be4474052405f9cf61b343a64043802a02cc00b800b011603c40678065025a120465b80c3191d00ce044800c802b2084248848f00c600340058023019e005402180330016013605f80408087123c248800b00c600340118025819e010c0054015891e12440058025009a121c0318491091e002c00b8023019e0094006847d002a01ac034805f01921a3200ac48f0922018c0058023019e00340408015001501a604f80ab00d5018e248848f00c601cc0054063891e124401280b1019e002c02f801700fe0192026c0e7011a327a012c0ff090e1244247800b01fa03ec23e83ab0016005c026806301ea0094034406381e2033c41d82cb00be023c0638084809b002c07880cf048e0194026883b025a0e2c03180bb03ae1c8c3878efd06ca3b940608870809b03d403483910b32037c02640fd8cf203f207fc0fd0c723b5a07ec491091e002c07dc2cf00b103e62f78e6b085502ee16282cb017503d6165898281e33c3403940eb86961dd2074c0f7007e01841e3875b0fe602d41bc805481c31fcc3a182a30ea9031e04580c709020414384870b1b2a1c7c07c8c1081bb084400940d7872e0852003c13b000d012e1df804a81570b0c05540d39f1e044a011c0ed0045032e04e882d018902f616482c30175028e02a800d0072) (q (ReplayFast.packedGroup 3 0x142cb8000800b149c00040038dbe0006000882100120014058800700aa002c02c80e300e2024c1998007176602a400580710126000c020800d014a057405a86231c0e36543ad805f01d60bc2006c003000e010400585070ed62cdc059812901a1002600980030082016400480b51c0e36543ad80aa8013001c00980050162002c02c80090126206401c8015067e00b44164009800a02c400380130016016419780030082005401b8039059208440318ccf014a417474a8240800b00440098017012604b402c800300820054004800d1c0e00ec05a80c100090036743872a800b1b34003800b002a046c08c805d0052) (ReplayFast.packedGroup 0 0x3002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30524 : (runProg 6 (evenMask 217) (s30524,get4 s30524 0) p30524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h88 h91 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3888,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5305 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6504,Z1756,Z1756⟩,Z2731⟩,⟨⟨Z247,(R (R Z4703 u62 62) u126 126),Z247,Z247⟩,⟨Z1128,(R (R Z5623 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u39 Z2034 39),(R Z6842 u116 116),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z372,Z4907,Z372,Z372⟩,⟨Z1350,Z6082,Z1350,Z1350⟩,⟨Z2241,(R (R Z7444 u16 16) u80 80),Z2241,Z2241⟩,Z3372⟩,⟨⟨(R u91 Z548 91),Z5097,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,(R (R Z6315 u16 16) u80 80),Z1500,Z1500⟩,Z2443,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4116 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z5455,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1862 100),(R Z6578 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u39 Z2801 39)⟩,⟨⟨Z284,Z4754,Z284,Z284⟩,⟨Z1169,Z5742,Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R u65 Z434 65),Z4953,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1408 91),(R Z6146 u116 116),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z7472 u16 16) u80 80),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3454⟩,⟨⟨Z581,Z5142,Z581,Z581⟩,⟨(R u29 Z1556 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2496 49),Z3725⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z998 20),Z5502,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1936,(R Z6630 u116 116),Z1936,Z1936⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z300,Z4800,Z300,Z300⟩,⟨Z1204,Z5875,Z1204,Z1204⟩,⟨Z2170,(R (R Z7298 u16 16) u80 80),Z2170,Z2170⟩,Z3242⟩,⟨⟨Z491,Z4986,Z491,Z491⟩,⟨Z1451,Z6208,Z1451,Z1451⟩,⟨(R u109 Z2320 109),(R Z7505 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3533⟩,⟨⟨Z615,Z5211,Z615,Z615⟩,⟨(R Z1627 u16 16),Z6412,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2525 49),Z3764⟩⟩,⟨⟨⟨Z172,Z4531,Z172,Z172⟩,⟨(R u93 Z1070 93),Z5558,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R (R Z6780 u16 16) u80 80),Z1976,Z1976⟩,(R u124 Z2976 124)⟩,⟨⟨Z343,Z4837,Z343,Z343⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6016,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2199,(R (R Z7412 u16 16) u80 80),Z2199,Z2199⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z509,(R (R Z5049 u62 62) u126 126),Z509,Z509⟩,⟨(R u93 Z1484 93),Z6288,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7661 u88 88) u116 116),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3617⟩,⟨⟨(R Z718 u80 80),Z5241,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6458 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2578 49),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4007,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1789 u36 36),Z6536,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2757 u56 56)⟩,⟨⟨Z261,Z4733,Z261,Z261⟩,⟨Z1141,(R (R Z5641 u62 62) u126 126),Z1141,Z1141⟩,⟨(R u100 Z2069 100),Z6910,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u124 (R u91 Z3035 91) 124)⟩,⟨⟨(R Z378 u16 16),Z4915,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1355,Z6102,Z1355,Z1355⟩,⟨Z2249,(R (R Z7451 u16 16) u80 80),Z2249,Z2249⟩,Z3392⟩,⟨⟨(R u91 Z555 91),Z5108,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1505 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2458 u16 16) u46 46),Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),(R (R Z5462 u62 62) u126 126),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6592,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u120 Z2818 120)⟩,⟨⟨Z288,Z4761,Z288,Z288⟩,⟨Z1187,(R (R Z5800 u62 62) u126 126),Z1187,Z1187⟩,⟨Z2136,(R (R Z7081 u16 16) u80 80),Z2136,Z2136⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨(R u91 Z1412 91),Z6156,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u100 Z2286 100),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3460⟩,⟨⟨(R Z590 u16 16),Z5160,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1569 29),Z6358,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2505 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4379,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),Z5516,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1945 u46 46),(R Z6654 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u39 Z310 39),Z4808,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1212 20),Z5978,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2183,(R (R Z7305 u16 16) u80 80),Z2183,Z2183⟩,Z3261⟩,⟨⟨Z497,Z5006,Z497,Z497⟩,⟨(R u29 Z1468 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z7516 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3543⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5217,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1631 u16 16),Z6422,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2530 49),Z3794⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4548 u62 62) u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u93 Z1083 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1984 39),(R (R Z6786 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z4857 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1328,Z6032,Z1328,Z1328⟩,⟨Z2209,(R (R Z7422 u16 16) u80 80),Z2209,Z2209⟩,Z3319⟩,⟨⟨Z517,Z5060,Z517,Z517⟩,⟨(R u93 Z1488 93),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z7688,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3633⟩,⟨⟨Z722,Z5261,Z722,Z722⟩,⟨Z1712,(R Z6466 u88 88),Z1712,Z1712⟩,(R u113 Z2612 113),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4043 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z894 20),(R (R Z5429 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1846 100),(R Z6546 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u120 Z2764 120)⟩,⟨⟨Z267,Z4738,Z267,Z267⟩,⟨(R Z1145 u88 88),(R (R Z5652 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u124 Z3079 124)⟩,⟨⟨Z392,Z4923,Z392,Z392⟩,⟨Z1359,Z6118,Z1359,Z1359⟩,⟨(R u124 Z2271 124),(R (R Z7459 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3397⟩,⟨⟨Z560,Z5114,Z560,Z560⟩,⟨(R u93 Z1528 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2482,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z990 20),(R (R Z5479 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6605 u116 116),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2831⟩,⟨⟨Z292,Z4769,Z292,Z292⟩,⟨(R Z1195 u88 88),(R (R Z5816 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2150,Z2150⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z473,Z4968,Z473,Z473⟩,⟨(R u20 Z1427 20),Z6178,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7489 u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3465⟩,⟨⟨Z595,(R (R Z5176 u62 62) u126 126),Z595,Z595⟩,⟨(R u93 Z1583 93),Z6374,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2511 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4416 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),Z5536,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1957,(R Z6664 u116 116),Z1957,Z1957⟩,(R u113 Z2933 113)⟩,⟨⟨(R u39 Z320 39),Z4817,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1225 u56 56),Z5988,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2187,(R (R Z7400 u16 16) u80 80),Z2187,Z2187⟩,(R (R Z3288 u56 56) u62 62)⟩,⟨⟨Z501,Z5023,Z501,Z501⟩,⟨(R u29 Z1473 29),(R Z6246 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z7567 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5228,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1655 u80 80),Z6430,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2555 113),Z3816⟩⟩,⟨⟨⟨Z194,Z4651,Z194,Z194⟩,⟨Z1107,(R (R Z5586 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u39 Z1993 39),(R Z6794 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3011⟩,⟨⟨Z356,(R (R Z4874 u62 62) u126 126),Z356,Z356⟩,⟨Z1341,Z6052,Z1341,Z1341⟩,⟨Z2223,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2223,Z2223⟩,Z3325⟩,⟨⟨Z539,Z5067,Z539,Z539⟩,⟨(R u93 Z1492 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R Z7748 u116 116),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3642⟩,⟨⟨(R Z748 u16 16),Z5278,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1735 u36 36),(R Z6474 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2616 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z5436,Z928,Z928⟩,⟨(R u100 Z1853 100),Z6556,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u120 Z2776 120)⟩,⟨⟨Z277,(R (R Z4749 u62 62) u126 126),Z277,Z277⟩,⟨Z1152,Z5732,Z1152,Z1152⟩,⟨Z2107,(R Z6947 u88 88),Z2107,Z2107⟩,(R u124 Z3090 124)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4931,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1395 91),Z6128,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u124 Z2278 124),(R (R Z7464 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3433⟩,⟨⟨Z569,Z5122,Z569,Z569⟩,⟨(R u93 Z1534 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2487 u80 80),Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4248 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z5493,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1924,Z6615,Z1924,Z1924⟩,(R u120 Z2874 120)⟩,⟨⟨Z296,Z4777,Z296,Z296⟩,⟨(R Z1199 u88 88),(R (R Z5852 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2157 u46 46),(R (R Z7195 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3232⟩,⟨⟨Z483,(R (R Z4977 u62 62) u126 126),Z483,Z483⟩,⟨(R u124 (R u91 Z1443 91) 124),Z6192,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2316 109),(R Z7495 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3512⟩,⟨⟨Z611,(R (R Z5185 u62 62) u126 126),Z611,Z611⟩,⟨(R u93 Z1593 93),(R Z6402 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2521 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4464 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1010 20),Z5552,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1972,(R (R Z6733 u16 16) u80 80),Z1972,Z1972⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z331,Z4827,Z331,Z331⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6004,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2192,(R (R (R Z7405 u16 16) u80 80) u116 116),Z2192,Z2192⟩,(R u120 Z3298 120)⟩,⟨⟨Z505,(R (R Z5040 u62 62) u126 126),Z505,Z505⟩,⟨(R u29 Z1477 29),Z6264,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R Z7612 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3613⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5234,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6440,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2574 u116 116),Z3843⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4688 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,(R (R Z5606 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u39 Z2001 39),(R Z6822 u88 88),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z363,(R (R Z4892 u62 62) u126 126),Z363,Z363⟩,⟨Z1345,Z6066,Z1345,Z1345⟩,⟨Z2237,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2237,Z2237⟩,Z3333⟩,⟨⟨(R u91 Z544 91),Z5091,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1496 93),(R (R Z6311 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2420 109),Z3671⟩,⟨⟨(R Z773 u80 80),(R (R Z5296 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1750 100),(R Z6484 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u49 Z2682 49),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3976,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5306,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R Z6512 u116 116),Z1763,Z1763⟩,Z2734⟩,⟨⟨Z250,(R (R Z4704 u62 62) u126 126),Z250,Z250⟩,⟨Z1138,Z5624,Z1138,Z1138⟩,⟨(R u39 Z2039 39),(R Z6850 u116 116),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 (R u91 Z3032 91) 124)⟩,⟨⟨(R Z374 u16 16),Z4908,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1352,Z6084,Z1352,Z1352⟩,⟨Z2242,(R (R Z7445 u16 16) u80 80),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u91 Z550 91),(R (R Z5100 u62 62) u126 126),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1501 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2452,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4183 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z5457,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6580 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u39 Z2807 39)⟩,⟨⟨Z285,Z4755,Z285,Z285⟩,⟨Z1170,(R (R Z5745 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u109 Z2122 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u65 Z441 65),Z4955,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1409 91),(R Z6148 u116 116),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u100 Z2283 100),(R (R Z7473 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3455⟩,⟨⟨(R Z586 u16 16),Z5143,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2497 49),Z3726⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4336,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z999 20),(R (R Z5508 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1937,(R Z6632 u116 116),Z1937,Z1937⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩,⟨⟨(R u39 Z304 39),Z4802,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u20 Z1206 20),Z5954,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2175,(R (R Z7299 u16 16) u80 80),Z2175,Z2175⟩,Z3258⟩,⟨⟨Z492,(R (R Z4989 u62 62) u126 126),Z492,Z492⟩,⟨(R u124 Z1452 124),(R Z6210 u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),(R (R Z7506 u88 88) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3536⟩,⟨⟨(R Z616 u80 80),Z5213,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1628,Z6414,Z1628,Z1628⟩,(R u49 Z2527 49),Z3767⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4532,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u93 Z1076 93),Z5566,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1978 39),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2982⟩,⟨⟨(R Z348 u103 103),Z4850,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),Z6020,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,(R (R Z7415 u16 16) u80 80),Z2203,Z2203⟩,(R u124 Z3309 124)⟩,⟨⟨Z511,(R (R Z5056 u62 62) u126 126),Z511,Z511⟩,⟨(R u93 Z1485 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z7666 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3618⟩,⟨⟨(R Z719 u80 80),(R (R Z5245 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6460 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2579 49),Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5424,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1799 100),Z6538,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z262,Z4734,Z262,Z262⟩,⟨(R Z1142 u88 88),Z5642,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2070 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u91 Z3038 91)⟩,⟨⟨(R Z379 u16 16),(R (R Z4919 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1356,Z6108,Z1356,Z1356⟩,⟨Z2255,(R (R Z7453 u16 16) u80 80),Z2255,Z2255⟩,Z3393⟩,⟨⟨Z556,Z5109,Z556,Z556⟩,⟨(R u29 Z1506 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2459 u16 16) u46 46),Z3699⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4199,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z5463,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6595,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u120 Z2820 120)⟩,⟨⟨Z289,Z4763,Z289,Z289⟩,⟨Z1190,Z5801,Z1190,Z1190⟩,⟨Z2138,(R Z7083 u88 88),Z2138,Z2138⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z465,Z4961,Z465,Z465⟩,⟨Z1413,Z6164,Z1413,Z1413⟩,⟨(R u124 Z2287 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3462⟩,⟨⟨(R Z591 u16 16),(R (R Z5163 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6362,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u113 Z2506 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1003 20),(R (R Z5519 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1946 u46 46),(R Z6656 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u113 Z2921 113)⟩,⟨⟨Z314,(R (R Z4811 u62 62) u126 126),Z314,Z314⟩,⟨(R u20 Z1213 20),Z5980,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2184,Z7362,Z2184,Z2184⟩,Z3263⟩,⟨⟨Z498,Z5007,Z498,Z498⟩,⟨(R u29 Z1470 29),Z6238,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z7533 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3547⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5220 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1632 u16 16),Z6424,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2532 49),Z3799⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4552,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1091,Z5576,Z1091,Z1091⟩,⟨(R u39 Z1987 39),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2992⟩,⟨⟨(R Z352 u103 103),Z4858,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,(R (R Z6042 u16 16) u80 80),Z1333,Z1333⟩,⟨Z2210,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2210,Z2210⟩,Z3320⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R Z7706 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3635⟩,⟨⟨Z724,Z5262,Z724,Z724⟩,⟨Z1729,(R Z6468 u88 88),Z1729,Z1729⟩,(R u113 Z2613 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5430,Z908,Z908⟩,⟨(R u100 Z1848 100),(R Z6548 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2770⟩,⟨⟨Z270,Z4740,Z270,Z270⟩,⟨Z1146,Z5718,Z1146,Z1146⟩,⟨(R u120 Z2076 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z3081 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4926,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1388 91),Z6120,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2272,(R (R Z7460 u16 16) u80 80),Z2272,Z2272⟩,Z3399⟩,⟨⟨Z565,Z5116,Z565,Z565⟩,⟨(R u93 Z1529 93),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2484 u80 80),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z5480,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z1905 109),(R Z6606 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2839 u103 103)⟩,⟨⟨Z293,Z4770,Z293,Z293⟩,⟨(R Z1196 u88 88),(R (R Z5841 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,(R (R Z7191 u16 16) u80 80),Z2151,Z2151⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z475,Z4970,Z475,Z475⟩,⟨(R u20 Z1430 20),Z6182,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),Z7490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨Z599,Z5177,Z599,Z599⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6378 u116 116),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2512 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4427,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1007 20),Z5537,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1968,Z6676,Z1968,Z1968⟩,(R u113 Z2934 113)⟩,⟨⟨Z321,Z4821,Z321,Z321⟩,⟨Z1254,Z5990,Z1254,Z1254⟩,⟨Z2188,(R (R Z7402 u16 16) u80 80),Z2188,Z2188⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z502,(R (R Z5027 u62 62) u126 126),Z502,Z502⟩,⟨(R u29 Z1474 29),(R Z6248 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R (R Z7572 u88 88) u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5229,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6432,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2556 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4667 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z5599,Z1108,Z1108⟩,⟨(R u39 Z1996 39),Z6799,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z3022 u27 27) u60 60)⟩,⟨⟨Z357,Z4875,Z357,Z357⟩,⟨Z1342,(R Z6054 u88 88),Z1342,Z1342⟩,⟨Z2224,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z2224,Z2224⟩,Z3326⟩,⟨⟨(R u91 Z541 91),(R (R Z5071 u62 62) u126 126),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1493 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z7776 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨Z750,(R (R Z5283 u62 62) u126 126),Z750,Z750⟩,⟨(R Z1736 u36 36),(R Z6476 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2617 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4095,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z5437,Z929,Z929⟩,⟨(R u100 Z1855 100),Z6560,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2779⟩,⟨⟨Z281,Z4750,Z281,Z281⟩,⟨Z1154,(R (R Z5736 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u109 Z2110 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4935 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1402 91),Z6130,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u100 Z2279 100),(R (R Z7466 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3434⟩,⟨⟨Z574,(R (R Z5125 u62 62) u126 126),Z574,Z574⟩,⟨(R Z1552 u126 126),(R (R Z6334 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2491 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),(R (R Z5497 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1925,Z6620,Z1925,Z1925⟩,(R u120 Z2880 120)⟩,⟨⟨Z297,(R (R Z4782 u62 62) u126 126),Z297,Z297⟩,⟨Z1200,(R (R Z5855 u62 62) u126 126),Z1200,Z1200⟩,⟨(R Z2158 u46 46),(R (R Z7201 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3234⟩,⟨⟨Z486,Z4978,Z486,Z486⟩,⟨(R u91 Z1445 91),Z6200,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2317 109),Z7497,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3527⟩,⟨⟨(R Z612 u80 80),(R (R Z5192 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1594 93),(R Z6404 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2522,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1015 20),Z5553,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1973,(R (R Z6749 u16 16) u80 80),Z1973,Z1973⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z332,Z4829,Z332,Z332⟩,⟨(R u93 Z1286 93),(R Z6006 u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2193,(R (R Z7409 u16 16) u80 80),Z2193,Z2193⟩,(R u120 Z3299 120)⟩,⟨⟨Z506,Z5041,Z506,Z506⟩,⟨(R u29 Z1480 29),Z6268,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2364 109),(R Z7635 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3614⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5236,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6452 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2575,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4692,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,Z5607,Z1117,Z1117⟩,⟨(R u39 Z2003 39),(R (R Z6823 u88 88) u116 116),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z365,(R (R Z4896 u62 62) u126 126),Z365,Z365⟩,⟨Z1347,Z6070,Z1347,Z1347⟩,⟨Z2238,(R (R (R Z7438 u16 16) u80 80) u116 116),Z2238,Z2238⟩,Z3335⟩,⟨⟨Z545,Z5093,Z545,Z545⟩,⟨(R u93 Z1497 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2421 109),Z3672⟩,⟨⟨(R Z774 u80 80),Z5297,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1751 100),Z6496,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u113 Z2708 113),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3984,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5312 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6524,Z1765,Z1765⟩,Z2753⟩,⟨⟨Z256,(R (R Z4731 u62 62) u126 126),Z256,Z256⟩,⟨Z1139,Z5632,Z1139,Z1139⟩,⟨Z2045,(R Z6863 u116 116),Z2045,Z2045⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z375 u16 16),Z4910,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1353,Z6086,Z1353,Z1353⟩,⟨Z2243,(R (R Z7446 u16 16) u80 80),Z2243,Z2243⟩,Z3378⟩,⟨⟨Z551,Z5101,Z551,Z551⟩,⟨(R u29 Z1502 29),(R (R Z6317 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2456 u46 46),Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4184 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z5458,Z934,Z934⟩,⟨(R u100 Z1866 100),Z6584,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u120 Z2815 120)⟩,⟨⟨Z286,Z4757,Z286,Z286⟩,⟨Z1172,Z5746,Z1172,Z1172⟩,⟨(R u109 Z2128 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z447 65),Z4957,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1410 91),Z6152,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u124 Z2284 124),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3456⟩,⟨⟨(R Z587 u16 16),(R (R Z5146 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1567 29),Z6350,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2499 49),Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4363 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),Z5510,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1940,Z6636,Z1940,Z1940⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩,⟨⟨Z308,Z4804,Z308,Z308⟩,⟨(R u20 Z1207 20),(R (R Z5970 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2179,(R (R Z7300 u16 16) u80 80),Z2179,Z2179⟩,Z3259⟩,⟨⟨Z495,Z5003,Z495,Z495⟩,⟨(R u124 Z1455 124),(R Z6212 u116 116),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),(R Z7508 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨(R Z617 u80 80),Z5215,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1629 u16 16),Z6416,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2528 49),Z3773⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4545 u62 62) u126 126),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1077 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1980 39),(R (R Z6782 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z349 u103 103),Z4852,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,⟨Z2204,(R (R (R Z7417 u16 16) u80 80) u116 116),Z2204,Z2204⟩,(R u120 Z3310 120)⟩,⟨⟨Z512,Z5058,Z512,Z512⟩,⟨(R u93 Z1486 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R Z7667 u88 88) u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3619⟩,⟨⟨(R Z720 u80 80),Z5246,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6462 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2586 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5425,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1800 100),Z6540,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z263,Z4736,Z263,Z263⟩,⟨(R Z1143 u88 88),(R (R Z5645 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2072 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u91 Z3043 91)⟩,⟨⟨Z380,Z4920,Z380,Z380⟩,⟨Z1357,(R (R Z6110 u16 16) u80 80),Z1357,Z1357⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z7454 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3394⟩,⟨⟨(R u91 Z557 91),Z5110,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1508 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2461 u16 16) u46 46),Z3706⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),Z5474,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6596,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u120 Z2822 120)⟩,⟨⟨Z290,(R (R Z4766 u62 62) u126 126),Z290,Z290⟩,⟨Z1192,(R (R Z5805 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2140,(R Z7113 u88 88),Z2140,Z2140⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z471,(R (R Z4964 u62 62) u126 126),Z471,Z471⟩,⟨(R u20 Z1424 20),(R (R Z6175 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z7484 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3463⟩,⟨⟨Z593,Z5164,Z593,Z593⟩,⟨(R u93 Z1581 93),Z6366,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2507 113),Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4413 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1004 20),Z5533,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1948 u46 46),(R Z6658 u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u39 Z315 39),Z4812,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1215,(R Z5982 u88 88),Z1215,Z1215⟩,⟨Z2185,(R (R Z7398 u16 16) u80 80),Z2185,Z2185⟩,Z3264⟩,⟨⟨Z499,(R (R Z5010 u62 62) u126 126),Z499,Z499⟩,⟨(R u29 Z1471 29),Z6242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z7546 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3551⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5221,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6426 u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2553 113),Z3811⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4615 u62 62) u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1095,(R (R Z5579 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u39 Z1989 39),(R (R Z6791 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z353,Z4869,Z353,Z353⟩,⟨Z1335,(R (R Z6043 u16 16) u80 80),Z1335,Z1335⟩,⟨Z2211,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2211,Z2211⟩,Z3323⟩,⟨⟨Z525,Z5064,Z525,Z525⟩,⟨(R u93 Z1490 93),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7712 u116 116),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3637⟩,⟨⟨(R Z746 u16 16),(R (R Z5266 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1730,(R (R Z6470 u88 88) u116 116),Z1730,Z1730⟩,(R u113 Z2614 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5432,Z926,Z926⟩,⟨(R u100 Z1849 100),Z6552,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u120 Z2772 120)⟩,⟨⟨Z275,Z4742,Z275,Z275⟩,⟨(R Z1147 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R (R Z6944 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z401 u80 80),Z4928,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u91 Z1391 91),(R Z6122 u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3417⟩,⟨⟨Z567,Z5118,Z567,Z567⟩,⟨(R u93 Z1531 93),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2485 u80 80),Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4232,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),Z5488,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1906 109),(R Z6607 u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2868 120)⟩,⟨⟨Z294,Z4773,Z294,Z294⟩,⟨(R Z1197 u88 88),Z5842,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,(R (R Z7193 u16 16) u80 80),Z2152,Z2152⟩,Z3211⟩,⟨⟨Z476,Z4972,Z476,Z476⟩,⟨(R u91 Z1440 91),(R Z6186 u88 88),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2314 109),Z7492,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨Z601,(R (R Z5181 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6382,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2513 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1008 20),(R (R Z5540 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,Z2942⟩,⟨⟨Z328,(R (R Z4824 u62 62) u126 126),Z328,Z328⟩,⟨(R u29 Z1260 29),Z5992,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,(R (R Z7403 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3296 124)⟩,⟨⟨Z503,Z5028,Z503,Z503⟩,⟨(R u29 Z1475 29),Z6252,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z7580,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3589⟩,⟨⟨Z671,Z5230,Z671,Z671⟩,⟨(R (R Z1657 u80 80) u88 88),Z6434,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2557 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4668 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,Z5602,Z1111,Z1111⟩,⟨(R u39 Z1998 39),(R Z6806 u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z359,(R (R Z4887 u62 62) u126 126),Z359,Z359⟩,⟨Z1343,(R Z6056 u88 88),Z1343,Z1343⟩,⟨Z2235,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2235,Z2235⟩,Z3327⟩,⟨⟨Z542,Z5072,Z542,Z542⟩,⟨(R u93 Z1494 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z7806 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3647⟩,⟨⟨(R Z771 u80 80),Z5284,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1737,(R Z6478 u88 88),Z1737,Z1737⟩,(R Z2626 u116 116),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4099,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R (R Z5441 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1857 100),Z6564,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2785 u126 126)⟩,⟨⟨Z282,Z4751,Z282,Z282⟩,⟨Z1155,Z5737,Z1155,Z1155⟩,⟨(R u109 Z2115 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4936,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1406 91),Z6132,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u124 Z2280 124),(R (R Z7467 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3451⟩,⟨⟨Z575,Z5126,Z575,Z575⟩,⟨Z1553,(R (R Z6336 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2493 49),Z3721⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨(R u20 Z996 20),Z5498,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1928,Z6624,Z1928,Z1928⟩,(R u120 (R Z2887 u116 116) 120)⟩,⟨⟨Z298,Z4783,Z298,Z298⟩,⟨(R u20 Z1202 20),(R (R Z5862 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2159 u46 46),Z7204,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3235⟩,⟨⟨Z488,Z4980,Z488,Z488⟩,⟨(R u124 (R u91 Z1446 91) 124),Z6202,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2318 109),(R Z7501 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3528⟩,⟨⟨(R Z613 u80 80),Z5208,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1595 93),Z6408,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2523 49),Z3762⟩⟩,⟨⟨⟨Z141,Z4520,Z141,Z141⟩,⟨Z1042,Z5554,Z1042,Z1042⟩,⟨Z1974,(R (R Z6764 u16 16) u80 80),Z1974,Z1974⟩,(R Z2970 u60 60)⟩,⟨⟨Z334,Z4831,Z334,Z334⟩,⟨(R u93 Z1287 93),(R Z6008 u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R (R Z7410 u16 16) u80 80),Z2197,Z2197⟩,Z3300⟩,⟨⟨Z507,(R (R Z5045 u62 62) u126 126),Z507,Z507⟩,⟨(R u29 Z1481 29),(R Z6270 u116 116),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2382,(R Z7636 u88 88),Z2382,Z2382⟩,Z3615⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5238,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6454 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2576 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4701 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1118,Z5618,Z1118,Z1118⟩,⟨Z2030,(R Z6828 u88 88),Z2030,Z2030⟩,(R u124 (R u91 Z3029 91) 124)⟩,⟨⟨Z366,(R (R Z4903 u62 62) u126 126),Z366,Z366⟩,⟨Z1348,(R Z6078 u116 116),Z1348,Z1348⟩,⟨Z2239,(R (R Z7442 u16 16) u80 80),Z2239,Z2239⟩,Z3337⟩,⟨⟨(R u91 Z546 91),Z5095,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1498 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2424 109),Z3675⟩,⟨⟨Z776,(R (R Z5301 u62 62) u126 126),Z776,Z776⟩,⟨(R u100 Z1753 100),Z6500,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2719 113),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5420,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1782 39),Z6534,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z259,(R (R Z4732 u62 62) u126 126),Z259,Z259⟩,⟨Z1140,(R (R Z5636 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z6886 u16 16) u80 80),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u124 (R u91 Z3034 91) 124)⟩,⟨⟨(R Z377 u16 16),Z4912,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1354,Z6088,Z1354,Z1354⟩,⟨Z2246,(R (R Z7449 u16 16) u80 80),Z2246,Z2246⟩,Z3388⟩,⟨⟨(R u91 Z554 91),Z5104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1503 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2457 u16 16) u46 46),Z3688⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z5459,Z936,Z936⟩,⟨(R (R u100 Z1867 100) u116 116),Z6588,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u120 Z2817 120)⟩,⟨⟨Z287,Z4759,Z287,Z287⟩,⟨Z1173,(R (R Z5752 u62 62) u126 126),Z1173,Z1173⟩,⟨Z2133,(R (R Z7080 u16 16) u80 80),Z2133,Z2133⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z455,Z4959,Z455,Z455⟩,⟨(R u91 Z1411 91),Z6154,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3458⟩,⟨⟨(R Z588 u16 16),Z5147,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1568 29),(R Z6354 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2502 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4364 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),Z5512,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1943,Z6644,Z1943,Z1943⟩,(R u49 Z2895 49)⟩,⟨⟨(R u39 Z309 39),Z4806,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1209,Z5974,Z1209,Z1209⟩,⟨Z2182,(R (R Z7303 u16 16) u80 80),Z2182,Z2182⟩,Z3260⟩,⟨⟨Z496,Z5005,Z496,Z496⟩,⟨(R u124 Z1458 124),Z6224,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),(R Z7511 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3542⟩,⟨⟨Z618,Z5216,Z618,Z618⟩,⟨(R Z1630 u16 16),Z6420,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2529 49),Z3793⟩⟩,⟨⟨⟨Z178,(R (R Z4547 u62 62) u126 126),Z178,Z178⟩,⟨(R u93 Z1082 93),Z5571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1983 39),(R (R Z6785 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z350 u103 103),Z4854,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1310,Z6030,Z1310,Z1310⟩,⟨Z2205,(R (R Z7421 u16 16) u80 80),Z2205,Z2205⟩,Z3317⟩,⟨⟨Z513,Z5059,Z513,Z513⟩,⟨(R u93 Z1487 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7677 u88 88) u116 116),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3620⟩,⟨⟨(R Z721 u80 80),Z5259,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6464 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2589 49),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5426,Z883,Z883⟩,⟨(R Z1817 u103 103),Z6544,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2763 120)⟩,⟨⟨Z264,Z4737,Z264,Z264⟩,⟨(R Z1144 u88 88),Z5646,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R (R Z6938 u16 16) u80 80),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u91 Z3044 91)⟩,⟨⟨Z386,Z4922,Z386,Z386⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨(R u100 Z2270 100),(R (R Z7457 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3395⟩,⟨⟨(R u91 Z558 91),(R (R Z5113 u62 62) u126 126),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1527 93),(R (R Z6323 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2466,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z985 u84 84),Z5476,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1871,Z6604,Z1871,Z1871⟩,Z2828⟩,⟨⟨Z291,Z4767,Z291,Z291⟩,⟨Z1193,(R (R Z5809 u62 62) u126 126),Z1193,Z1193⟩,⟨Z2145,(R (R Z7173 u16 16) u80 80),Z2145,Z2145⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z472,Z4965,Z472,Z472⟩,⟨Z1425,(R (R Z6176 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3464⟩,⟨⟨Z594,Z5172,Z594,Z594⟩,⟨(R u93 Z1582 93),Z6368,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2509 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4415 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1005 20),Z5535,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1954,(R Z6660 u116 116),Z1954,Z1954⟩,(R u113 Z2928 113)⟩,⟨⟨(R u39 Z318 39),Z4815,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u20 Z1218 20),(R Z5984 u88 88),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2186,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2186,Z2186⟩,Z3274⟩,⟨⟨Z500,Z5011,Z500,Z500⟩,⟨(R u29 Z1472 29),Z6244,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),(R Z7553 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5224,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u88 88),(R Z6428 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2554 113),Z3813⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4616 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1098,Z5580,Z1098,Z1098⟩,⟨(R u39 Z1990 39),(R (R Z6792 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2999⟩,⟨⟨Z354,Z4871,Z354,Z354⟩,⟨Z1336,Z6046,Z1336,Z1336⟩,⟨Z2212,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2212,Z2212⟩,Z3324⟩,⟨⟨(R Z536 u27 27),Z5066,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1491 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7735 u116 116),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3639⟩,⟨⟨(R Z747 u16 16),Z5267,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u36 36),(R (R Z6472 u88 88) u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2615 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z5434,Z927,Z927⟩,⟨(R u100 Z1851 100),Z6554,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u120 Z2773 120)⟩,⟨⟨Z276,Z4744,Z276,Z276⟩,⟨Z1148,Z5724,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z402 u88 88),Z4930,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1394 91),(R Z6124 u88 88),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u100 Z2277 100),(R (R Z7463 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3427⟩,⟨⟨Z568,Z5120,Z568,Z568⟩,⟨(R u93 Z1532 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2486 u80 80),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4247 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),(R (R Z5492 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1920 u103 103),(R Z6608 u116 116),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2869 120)⟩,⟨⟨Z295,Z4775,Z295,Z295⟩,⟨(R Z1198 u88 88),(R (R Z5845 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,(R (R Z7194 u16 16) u80 80),Z2156,Z2156⟩,Z3216⟩,⟨⟨Z478,Z4973,Z478,Z478⟩,⟨(R u91 Z1442 91),(R Z6188 u88 88),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2315 109),Z7494,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩,⟨⟨Z605,Z5182,Z605,Z605⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6386,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R u113 Z2516 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4463 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),Z5541,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1971,(R (R Z6716 u16 16) u80 80),Z1971,Z1971⟩,Z2946⟩,⟨⟨Z329,Z4825,Z329,Z329⟩,⟨(R Z1278 u27 27),Z5996,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2191,(R (R Z7404 u16 16) u80 80),Z2191,Z2191⟩,(R u124 Z3297 124)⟩,⟨⟨Z504,Z5036,Z504,Z504⟩,⟨(R u29 Z1476 29),Z6256,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),(R Z7582 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩,⟨⟨(R Z692 u16 16),(R (R Z5233 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6436,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2558 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4687 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z5603,Z1114,Z1114⟩,⟨(R u39 Z1999 39),Z6811,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R Z3024 u27 27) u60 60)⟩,⟨⟨Z360,Z4888,Z360,Z360⟩,⟨Z1344,Z6062,Z1344,Z1344⟩,⟨Z2236,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2236,Z2236⟩,Z3328⟩,⟨⟨Z543,Z5089,Z543,Z543⟩,⟨(R u93 Z1495 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z7807 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨(R Z772 u80 80),Z5292,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1749 100),(R Z6480 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3882⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4115 u62 62) u126 126),Z35,Z35⟩,⟨(R Z931 u84 84),Z5442,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1859 100),Z6572,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2787⟩,⟨⟨Z283,Z4753,Z283,Z283⟩,⟨Z1158,(R (R Z5741 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u109 Z2116 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u1 Z408 1),Z4952,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1407 91),Z6136,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2281,(R (R Z7470 u16 16) u80 80),Z2281,Z2281⟩,Z3452⟩,⟨⟨Z580,Z5141,Z580,Z580⟩,⟨(R u29 Z1555 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2495 49),Z3724⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4316,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z997 20),(R (R Z5501 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1931,Z6627,Z1931,Z1931⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,⟨⟨Z299,Z4799,Z299,Z299⟩,⟨Z1203,(R (R Z5868 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2166,Z7208,Z2166,Z2166⟩,Z3237⟩,⟨⟨Z489,Z4982,Z489,Z489⟩,⟨(R u124 (R u91 Z1449 91) 124),Z6204,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2319 109),(R Z7503 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3531⟩,⟨⟨(R Z614 u80 80),Z5209,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,Z6410,Z1606,Z1606⟩,(R u49 Z2524 49),Z3763⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4527,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u29 Z1044 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z6779 u16 16) u80 80),Z1975,Z1975⟩,(R u124 Z2975 124)⟩,⟨⟨Z340,(R (R Z4836 u62 62) u126 126),Z340,Z340⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6012,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2198,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2198,Z2198⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z508,Z5046,Z508,Z508⟩,⟨(R u29 Z1483 29),Z6284,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R (R Z7637 u88 88) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3616⟩,⟨⟨Z714,Z5240,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6456 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2577 49),Z3850⟩⟩,⟨⟨⟨Z244,(R (R Z4702 u62 62) u126 126),Z244,Z244⟩,⟨Z1121,Z5620,Z1121,Z1121⟩,⟨(R u39 Z2032 39),Z6832,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z369,Z4906,Z369,Z369⟩,⟨Z1349,(R Z6080 u116 116),Z1349,Z1349⟩,⟨Z2240,(R (R Z7443 u16 16) u80 80),Z2240,Z2240⟩,Z3339⟩,⟨⟨Z547,Z5096,Z547,Z547⟩,⟨(R u93 Z1499 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2435,Z3677⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6502,Z1755,Z1755⟩,(R u113 Z2720 113),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30524 ok30524)
