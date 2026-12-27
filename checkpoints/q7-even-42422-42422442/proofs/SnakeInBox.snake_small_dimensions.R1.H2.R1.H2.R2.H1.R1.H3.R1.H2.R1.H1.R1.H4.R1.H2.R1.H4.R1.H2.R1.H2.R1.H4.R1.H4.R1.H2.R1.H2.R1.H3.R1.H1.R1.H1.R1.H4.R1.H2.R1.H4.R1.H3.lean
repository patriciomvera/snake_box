import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s44473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130805) (lf 8781541981979301953572) (lf 57349)) (node (lf 1351717) (lf 15033172003) (lf 1351717) (lf 1351717)) (node (lf 15369609417) (lf 14227767374) (lf 15369609417) (lf 15369609417)) (node (lf 16980353229) (lf 1098963530357309448) (lf 16980353229) (lf 16980353229))) (node (node (lf 110512261111943) (lf 3195139) (lf 8781713147352444665944) (lf 110512261111943)) (node (lf 3020201997) (lf 100065222246416) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 9371900838335818137628) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1130504672546062372) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 3309881) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 9371765723749927010320) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 9150404808059149271080) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 1130537660848177232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830836371463) (lf 3342697) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 112161460944936) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 9371954894725486215220) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641074869) (lf 6789041407241773760524) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1204359) (lf 9187586568371679461560) (lf 7674737348549831868472) (lf 1204359)) (node (lf 125905692565637) (lf 918821190502998046) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848834) (lf 138553498501216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 17114603743) (lf 1130522263121756172) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3227913) (lf 13624254603) (lf 13624254603)) (node (lf 1400975) (lf 7822122127965194256400) (lf 1400975) (lf 1400975)) (node (lf 14027432077) (lf 9371702681051725103134) (lf 14027432077) (lf 14027432077)) (node (lf 15638257863) (lf 1107975678689460260) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3260743) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570728498) (lf 963849490866487312) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443416787) (lf 7896161319033439420456) (lf 16443416787) (lf 16443416787)) (node (lf 7449927759) (lf 1130533264412213352) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870386419851410) (lf 3424633) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 136903762026697) (lf 963880277192065096) (lf 136903762026697) (lf 136903762026697)) (node (lf 66528440279095) (lf 8707836057283482812428) (lf 66528440279095) (lf 66528440279095)))) (node (node (node (lf 1155205) (lf 16980484317) (lf 9076861034940148318264) (lf 1155205)) (node (lf 1384489) (lf 105558351306816) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 7379454319987958022172) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101272273) (lf 1044920335231418382) (lf 15101272273) (lf 15101272273))) (node (node (lf 80999653353768227677749252) (lf 3162391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532497) (lf 7379454313390888255504) (lf 532497) (lf 532497)) (node (lf 100949364644900102929432590) (lf 9371765731446508404766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915977) (lf 1107986673805738040) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570207763) (lf 3539285) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 94568469331996) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003799) (lf 7896026213243641315372) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896979) (lf 5239505895649074839560) (lf 7986896979) (lf 7986896979))) (node (node (lf 14832345229) (lf 3441023) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 109963377180726) (lf 12684992669) (lf 12684992669)) (node (lf 1810643) (lf 1008923970718318670) (lf 1810643) (lf 1810643)) (node (lf 136905775440087) (lf 8560027921910960783380) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1171591) (lf 17114833089) (lf 8707836094666878156880) (lf 1171591)) (node (lf 15637749897) (lf 117653516173379) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906183) (lf 9371765730346996776988) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925349) (lf 1062934734143586324) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3522847) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 9371720687753653223440) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 9372062969021915398174) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726091) (lf 1098987171132375110) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184565) (lf 100066161770526) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653068487) (lf 9371954890327439704108) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867061) (lf 7969822176946659196936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15100797085) (lf 10603749406) (lf 15100797085) (lf 15100797085)) (node (lf 17114325175) (lf 138551351017536) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 1130484879457419272) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 7969930271034297679894) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 90119) (lf 16712130777) (lf 8560226089090658467876) (lf 90119)) (node (lf 88253503491431971867082756) (lf 16912449571) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674957) (lf 16912449614) (lf 15369674957) (lf 15369674957)) (node (lf 1826911) (lf 698136016963354636) (lf 1826911) (lf 1826911))) (node (node (lf 110512261177481) (lf 3285391) (lf 9076861061328427384936) (lf 110512261177481)) (node (lf 59926403915789) (lf 9664315408) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9371954881531346681884) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 936838892849070116) (lf 2007269) (lf 2007269))) (node (node (lf 10671497359) (lf 3506491) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 9298023783451228373008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 900812289685913640) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 1044953869060997208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777031044682629126) (lf 3457393) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 123156577386536) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 9150485880549023481910) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134705544077493) (lf 6789140486433576091660) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 872488965) (lf 1007723) (lf 8560226100085774745656) (lf 872488965)) (node (lf 1026915284316102788) (lf 1134993975838007326) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 139654889193596) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587295) (lf 1130533258238197772) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3178765) (lf 1155085) (lf 1155085)) (node (lf 1958079) (lf 9371648630159615164432) (lf 1958079) (lf 1958079)) (node (lf 15906480269) (lf 8264916051025648255006) (lf 15906480269) (lf 15906480269)) (node (lf 1958119) (lf 936849887965347896) (lf 1958119) (lf 1958119))) (node (node (lf 79724190736521) (lf 3424585) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639127) (lf 1143993478645661712) (lf 12416639127) (lf 12416639127)) (node (lf 14564368533) (lf 9150548923247225389096) (lf 14564368533) (lf 14564368533)) (node (lf 17114718439) (lf 1130537662458789992) (lf 17114718439) (lf 17114718439))) (node (node (lf 237595) (lf 3187075) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 100067638165556) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454570696) (lf 9150548940839411433544) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113039213253971786519593046) (lf 6789140487533087719438) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 1105927) (lf 14093884496544902529118) (lf 8707800060372300988486) (lf 1105927)) (node (lf 31338833158153) (lf 1116998268757762112) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 8264898035527627112476) (lf 48933703852041) (lf 48933703852041)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3326231) (lf 95117487743115) (lf 95117487743115)) (node (lf 7717969971) (lf 8264898028930557345808) (lf 7717969971) (lf 7717969971)) (node (lf 44535523155985) (lf 9298077834343338311710) (lf 44535523155985) (lf 44535523155985)) (node (lf 136904835899561) (lf 1130517868967493702) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 109961632350236) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 7822284272944942678060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 6789041405042750504968) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 9664225296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 1135043453861691470) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 9076861015148939018260) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1630343) (lf 16980582625) (lf 8707908152260916215888) (lf 1630343)) (node (lf 1044936279962452104) (lf 1008922871206674499) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638077641) (lf 8265006121918684200988) (lf 15638077641) (lf 15638077641)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 3309861) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 810727102998806544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 7379472340983537303592) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941613) (lf 1107994368239648838) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116998273120780468) (lf 10603839518) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8191327264458147414166) (lf 7896026217641687826484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12953297041) (lf 11543273516) (lf 12953297041) (lf 12953297041)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1130504670667014152) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295513) (lf 9002983967960930648086) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 548875) (lf 16712114393) (lf 9076734923155465437220) (lf 548875)) (node (lf 88255274414894044026257412) (lf 711654507528044572) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 116561924391044) (lf 136353669906516) (lf 116561924391044) (lf 116561924391044)) (node (lf 6510338079) (lf 738675560435449868) (lf 6510338079) (lf 6510338079))) (node (node (lf 900812293645844612) (lf 3416479) (lf 9076870070726705397868) (lf 900812293645844612)) (node (lf 130304812884133) (lf 136349106503696) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 6346436652957855711262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944167) (lf 1130522264732368932) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 9150485859658302554128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076821) (lf 9298059825442386935848) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135037413930598572) (lf 1071975468972752984) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532435) (lf 3195253) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 98967589650476) (lf 1466539) (lf 1466539)) (node (lf 123709622509781) (lf 900825483825446976) (lf 123709622509781) (lf 123709622509781)) (node (lf 9150688575524852891828) (lf 8560027917512914272268) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483134469) (lf 2056427) (lf 9076734934150581715000) (lf 2483134469)) (node (lf 1384583) (lf 819747494782369827) (lf 1384583) (lf 1384583)) (node (lf 117661167575174) (lf 6715326497336932417564) (lf 117661167575174) (lf 117661167575174)) (node (lf 12986944728738600517712) (lf 1107970729880502284) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559941) (lf 3211535) (lf 15944059559941) (lf 15944059559941)) (node (lf 3020234769) (lf 7379409277394614468624) (lf 3020234769) (lf 3020234769)) (node (lf 61028331806735) (lf 8264952079822667284510) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 1044936279022436408) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3457357) (lf 14026940559) (lf 14026940559)) (node (lf 16577388723) (lf 9298122862643030704144) (lf 16577388723) (lf 16577388723)) (node (lf 16443416725) (lf 9298167911833444024360) (lf 16443416725) (lf 16443416725)) (node (lf 7449944145) (lf 1099008061853302892) (lf 7449944145) (lf 7449944145))) (node (node (lf 1269907) (lf 3416479) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 12080234548) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 9150539935839179931724) (lf 761931) (lf 761931)) (node (lf 113039213253971785714155574) (lf 7674674275065304383502) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1543626759) (lf 17114783983) (lf 8560262136579375169606) (lf 1543626759)) (node (lf 7046897705) (lf 1135017065582231619) (lf 7046897705) (lf 7046897705)) (node (lf 12101532535098593320968) (lf 7379472334386467536924) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 942183) (lf 1130493676355878932) (lf 942183) (lf 942183))) (node (node (lf 112711552835723) (lf 3473693) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 6715389541134645952528) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 1134993975838097438) (lf 6510223439) (lf 6510223439)) (node (lf 1117020816129425576) (lf 1044943975603830854) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1220629) (lf 3293529) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750364200) (lf 117658213859356) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804653084887) (lf 7896161321232462676012) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056519836713138) (lf 7969669054559328321544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 900799095143424016) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 139650191573046) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 9298167936022699835476) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 8560027923010472411158) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 9740061023700435124228) (lf 139654890193120) (lf 8781713142954398154832) (lf 9740061023700435124228)) (node (lf 1417387) (lf 1135030259721961539) (lf 1417387) (lf 1417387)) (node (lf 15638012041) (lf 9150503880653881835548) (lf 15638012041) (lf 15638012041)) (node (lf 7852597349) (lf 936833944711200790) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980976582788) (lf 3391797) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973740181) (lf 9371756716550672252944) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229187940496) (lf 9150359772062875484200) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68726792478797) (lf 1130522267685158992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087519248530) (lf 3195235) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516157) (lf 136350046027806) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 9150485879449511854132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 8781587002582412951560) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 105563720745104) (lf 12214362166) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953559225) (lf 139651399532616) (lf 12953559225) (lf 12953559225)) (node (lf 8389369885) (lf 1130517864806744072) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077753) (lf 7305739405685070168100) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1106053) (lf 16712016089) (lf 8781695104366632828964) (lf 1106053)) (node (lf 99517145063557) (lf 1134992876326379548) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 891797947766325260) (lf 8523604047) (lf 8523604047))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 6641530507245635469328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980237) (lf 7895963155152276619294) (lf 13758980237) (lf 13758980237)) (node (lf 7449927751) (lf 1130533259848810532) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140973577) (lf 3547567) (lf 1140973577) (lf 1140973577)) (node (lf 65425170178103) (lf 7822338300747308433424) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632852) (lf 1008898681950814248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135037413527748780) (lf 1108004265991782488) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 112161729380396) (lf 2056363) (lf 2056363)) (node (lf 136904298930391) (lf 954868679756595264) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440377399) (lf 8707754992490189996044) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 11074084997) (lf 14020088513050675216444) (lf 8707908139066776682552) (lf 11074084997)) (node (lf 1499271) (lf 900818886352863267) (lf 1499271) (lf 1499271)) (node (lf 1646665) (lf 9297870667660967264284) (lf 1646665) (lf 1646665)) (node (lf 1585320401323098192) (lf 828747553117241358) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740957888517) (lf 3195157) (lf 24740957888517) (lf 24740957888517)) (node (lf 368657) (lf 9297870661063897497616) (lf 368657) (lf 368657)) (node (lf 100949364644900102929465414) (lf 7896026205547059920926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121032777) (lf 1071957876786708536) (lf 8121032777) (lf 8121032777))) (node (node (lf 14026940553) (lf 3457359) (lf 14026940553) (lf 14026940553)) (node (lf 16577388695) (lf 9372062961325334003728) (lf 16577388695) (lf 16577388695)) (node (lf 48934106488855) (lf 7379508371979579588652) (lf 48934106488855) (lf 48934106488855)) (node (lf 893009) (lf 1099009161364930670) (lf 893009) (lf 893009))) (node (node (lf 10478164998020038606868) (lf 3539325) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 136351522422836) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 9150548943038434689100) (lf 778315) (lf 778315)) (node (lf 136905775538359) (lf 9076734911060837531662) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10134560903) (lf 17114718399) (lf 9076843028238220197958) (lf 10134560903)) (node (lf 11342749833) (lf 1117004865827602499) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 7084369465202851627036) (lf 13490512009) (lf 13490512009)) (node (lf 942147) (lf 936833944576983060) (lf 942147) (lf 942147))) (node (node (lf 95118293082253) (lf 3408159) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 774698305979777040) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 8265105202209998159902) (lf 6510223437) (lf 6510223437)) (node (lf 1117020815994978472) (lf 1130533262130511942) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 139648446742556) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 9150548925446248644652) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306159669) (lf 7969732104954111623176) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14966579343) (lf 954842291477438480) (lf 14966579343) (lf 14966579343)) (node (lf 1581247) (lf 116561118134336) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 9372081019704308629600) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968232630) (lf 9076626829067826954262) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 9740205152083120300038) (lf 139654621561024) (lf 8707908156658962727000) (lf 9740205152083120300038)) (node (lf 1925291) (lf 86871082516496) (lf 1925291) (lf 1925291)) (node (lf 1663051) (lf 1134992876326469660) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 1071941933532561430) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794823) (lf 3424567) (lf 43432789794823) (lf 43432789794823)) (node (lf 103916265447589) (lf 7822239221555506102288) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 8264952085320225423400) (lf 1728595) (lf 1728595)) (node (lf 8389500973) (lf 1130533262801600592) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 3178857) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 98967321215016) (lf 516123) (lf 516123)) (node (lf 66526426882133) (lf 9150548929844295155764) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028053) (lf 9076770936559321677832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 123158188490896) (lf 13690830915) (lf 123158188490896) (lf 123158188490896)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 1130531058946473992) (lf 15101304989) (lf 15101304989)) (node (lf 13872496543863466164280) (lf 7674737337554715590692) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 90117) (lf 136905775554793) (lf 9002902910864219226148) (lf 90117)) (node (lf 29140078370853) (lf 15033172035) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758963845) (lf 14362001486) (lf 13758963845) (lf 13758963845)) (node (lf 14832738461) (lf 1130537656016338952) (lf 14832738461) (lf 14832738461))) (node (node (lf 92918464454789) (lf 3219847) (lf 9076861052532334362712) (lf 92918464454789)) (node (lf 7315234853) (lf 105562780467216) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 9150548916650155622428) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 891802896575283236) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3326265) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 864770298527350800) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 9297978760649094119464) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 1107999865461932059) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 11274928168) (lf 1548459) (lf 1548459)) (node (lf 66526963769429) (lf 9372080995515052818484) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664461525) (lf 7674485122781442850828) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1204363) (lf 1024123) (lf 7969885253729721565240) (lf 1204363)) (node (lf 125906229436549) (lf 86866653634590) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321375) (lf 1044920335097200652) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3260681) (lf 11476787339) (lf 11476787339)) (node (lf 1958059) (lf 8264843985735028801552) (lf 1958059) (lf 1958059)) (node (lf 130306155323533) (lf 774706002561171486) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 1130538757407031332) (lf 1908967) (lf 1908967))) (node (node (lf 5435957261) (lf 3293511) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 1008885487811280912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916693) (lf 8265096200508301541416) (lf 14295916693) (lf 14295916693)) (node (lf 8523735119) (lf 1071984265065775208) (lf 8523735119) (lf 8523735119))) (node (node (lf 963870385950048390) (lf 3449251) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 136350985551916) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930377) (lf 1117002666804363336) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440148023) (lf 9002983962463372509196) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 11074183301) (lf 16980484285) (lf 9076897063737167347768) (lf 11074183301)) (node (lf 3825541157) (lf 954868679756505152) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964745) (lf 756690504540028956) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101272273) (lf 1130531059349127182) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000833945388945089052676) (lf 3211543) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474045837328) (lf 756683907470262288) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1712209) (lf 864777995108745246) (lf 1712209) (lf 1712209)) (node (lf 136904835915945) (lf 1130538758749208632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 98966515908636) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 8264961094718503436332) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395719213236274) (lf 6789032397843495747592) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 121506572181645) (lf 3473791) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 112162400469046) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 1135024762163740750) (lf 1810635) (lf 1810635)) (node (lf 136905775440055) (lf 7969930269934786052116) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13355835527) (lf 17114800353) (lf 8781623070961850581072) (lf 13355835527)) (node (lf 101716168319113) (lf 136347495546947) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 7527136358968959959068) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990885) (lf 1071941933398343700) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3178789) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 6715425569931664982032) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 9372080983420424912926) (lf 5436416017) (lf 5436416017)) (node (lf 15906726059) (lf 1098987168984891462) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614280873) (lf 105563719991326) (lf 136901614280873) (lf 136901614280873)) (node (lf 122609976533143) (lf 9298276000423524368428) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306044981) (lf 8560117987306438590472) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12953313425) (lf 11274616867) (lf 12953313425) (lf 12953313425)) (node (lf 1564831) (lf 139650862661696) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 698140414741495816) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393833) (lf 8560226081394077073430) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 155655) (lf 16712130745) (lf 8707800041680603316260) (lf 155655)) (node (lf 88255274414894044227608610) (lf 16912449603) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295867525) (lf 17046683726) (lf 14295867525) (lf 14295867525)) (node (lf 6510338135) (lf 698139315498287116) (lf 6510338135) (lf 6510338135))) (node (node (lf 756683911430455428) (lf 3293443) (lf 9003083092232709718120) (lf 756683911430455428)) (node (lf 95119232770189) (lf 116557896908816) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 9298275991627431346204) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547813) (lf 936838890701586468) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3350935) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 7527172381168909221904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 7896107275837910876200) (lf 16309182611) (lf 16309182611)) (node (lf 130307497500845) (lf 1130531064315183192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044238822162438) (lf 3482023) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 136350717116456) (lf 1564843) (lf 1564843)) (node (lf 12691900403601495457864) (lf 7896125297933001785398) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9298276040563618513108) (lf 7305649320498383061004) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1409359877) (lf 2072827) (lf 8707800052675719594040) (lf 1409359877)) (node (lf 1026919682362613892) (lf 1144001175226966046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118210990497927) (lf 6198817663272125448220) (lf 118210990497927) (lf 118210990497927)) (node (lf 1144037465621446814) (lf 1071941932861472780) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 15944059559947) (lf 3195149) (lf 15944059559947) (lf 15944059559947)) (node (lf 1958031) (lf 6346391609265000529936) (lf 1958031) (lf 1958031)) (node (lf 8707854109071898132620) (lf 9150359766565317345310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 1130517868027969592) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3457353) (lf 9731956877) (lf 9731956877)) (node (lf 16577405111) (lf 9150539902853831098384) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771093) (lf 9298122875837170237480) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654017663206) (lf 1108013062084804712) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 253979) (lf 3219847) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 105565196386356) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454554312) (lf 9372062992111659581512) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 113039213253971786519593014) (lf 7305649321597894688782) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1006706695) (lf 14093884496544902398014) (lf 8781587036667273412678) (lf 1006706695)) (node (lf 57728185999397) (lf 1135012667535679552) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 9150341751067296202780) (lf 57729796874249) (lf 57729796874249)) (node (lf 942181) (lf 1098963530759962638) (lf 942181) (lf 942181))) (node (node (lf 112709673787531) (lf 3375389) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282405043) (lf 9150341744470226436112) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 9371864810638310735902) (lf 53331750412361) (lf 53331750412361)) (node (lf 128108474212521) (lf 972886381565771846) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161207443) (lf 3178841) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 112160655638556) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038389123694614) (lf 7822320301741961707564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 7674485120582419595272) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 711647910458277904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 123157516910646) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 1144050653250650190) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 7305649325995941199894) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1122313) (lf 16980582593) (lf 8781695128555888640080) (lf 1122313)) (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 9371846795140289593372) (lf 14027399305) (lf 14027399305)) (node (lf 133056612319460) (lf 1130493676490096662) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7527046280383705464964) (lf 3162411) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 7822230214356251344912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 774711500119310376) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501035) (lf 972891874627551259) (lf 8389501035) (lf 8389501035))) (node (node (lf 117110136283269) (lf 3514795) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116994424628740264) (lf 116558836432926) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076798002144061571222) (lf 9150404814656219037748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434528969722038816768052) (lf 7969930263337716285448) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15100780689) (lf 12080021539) (lf 15100780689) (lf 15100780689)) (node (lf 4362592313) (lf 123158724870216) (lf 4362592313) (lf 4362592313)) (node (lf 6241820701) (lf 891797947497889800) (lf 6241820701) (lf 6241820701)) (node (lf 66528440295481) (lf 9076843001849941131286) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 286739) (lf 16712114361) (lf 8560262117887677497380) (lf 286739)) (node (lf 99517413531813) (lf 900805692213452828) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413252) (lf 138552693194836) (lf 125358017413252) (lf 125358017413252)) (node (lf 6376054863) (lf 1130493675819008012) (lf 6376054863) (lf 6376054863))) (node (node (lf 900812294115631238) (lf 3449251) (lf 9076897092324469669996) (lf 900812294115631238)) (node (lf 130303739076749) (lf 138548129792016) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432139) (lf 6715371534432717832222) (lf 14027432139) (lf 14027432139)) (node (lf 7986815079) (lf 1044925283906158628) (lf 7986815079) (lf 7986815079))) (node (node (lf 9346855575561) (lf 3473729) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 9298059812248247402512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 9371846801737359360040) (lf 64327403610133) (lf 64327403610133)) (node (lf 1067481769849749676) (lf 1071975466825269336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145171) (lf 3228021) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 100067101294636) (lf 1466523) (lf 1466523)) (node (lf 119311441764553) (lf 918839882334961728) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298262528114529304756) (lf 7674674273965792755724) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483200005) (lf 2072701) (lf 8560262128882793775160) (lf 2483200005)) (node (lf 1892521) (lf 954857684640227372) (lf 1892521) (lf 1892521)) (node (lf 126457260597382) (lf 711654508266242076) (lf 126457260597382) (lf 126457260597382)) (node (lf 1585320401457348696) (lf 698140415144149006) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957921293) (lf 3244303) (lf 24740957921293) (lf 24740957921293)) (node (lf 368681) (lf 711647911196475408) (lf 368681) (lf 368681)) (node (lf 43435743043599) (lf 9371756724247253647390) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121032807) (lf 1130531062167699512) (lf 8121032807) (lf 8121032807))) (node (node (lf 9731940489) (lf 3490125) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 9298167898639304491024) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 9298275998224501112872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 909417) (lf 1130537662727225452) (lf 909417) (lf 909417))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 116560312827956) (lf 12953559221) (lf 12953559221)) (node (lf 1007709) (lf 9298113888429124780108) (lf 1007709) (lf 1007709)) (node (lf 113039213249465437307715638) (lf 7969930266636251168782) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4764852231) (lf 17114783967) (lf 9002983994349209714758) (lf 4764852231)) (node (lf 7046766601) (lf 112155421147203) (lf 7046766601) (lf 7046766601)) (node (lf 14027399367) (lf 6715425576528734748700) (lf 14027399367) (lf 14027399367)) (node (lf 843843) (lf 1130504671472320532) (lf 843843) (lf 843843))) (node (node (lf 86321394720901) (lf 3490077) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308953267) (lf 7084324422609508073488) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 1144001175227056158) (lf 53331750412305) (lf 53331750412305)) (node (lf 1049465172316979368) (lf 1044943973456347206) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465171) (lf 3342681) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308769138242404392) (lf 123155772080156) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 122610110881943) (lf 8265096202707324796972) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 8559964864919107715080) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 900799095143686160) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 109964048269376) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 9372081013107238862932) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 9076536757075279380502) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9740205138888510980100) (lf 139654890193088) (lf 9076861048134287851600) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 1135043453861691459) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 9298077833243826683932) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258149) (lf 1044920335768289302) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3424565) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 7379517363785671557136) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734800) (lf 9297933724652820332584) (lf 123159329734800) (lf 123159329734800)) (node (lf 68726792478765) (lf 1044949473161969744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954862087049461892) (lf 3228003) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499739) (lf 138549069316126) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 9298059832039456702516) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 8560262102494514708488) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123155906789520) (lf 12885426211) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953559225) (lf 13690847308) (lf 12953559225) (lf 12953559225)) (node (lf 15101305045) (lf 972862740790706184) (lf 15101305045) (lf 15101305045)) (node (lf 66528305946681) (lf 7674674287159932289060) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1138821) (lf 16712016057) (lf 9003056033251550101540) (lf 1138821)) (node (lf 125906229469349) (lf 1144000075715338268) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 138552827412566) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 936833944040112140) (lf 6375989279) (lf 6375989279))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 6715317483540607893520) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 8264898036627138740254) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 3162439) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 9150503874056812068880) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486623764) (lf 1116985074618318888) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1957999) (lf 1108004263844298840) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 3309943) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 11543363628) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 136903762043081) (lf 1144019866924728384) (lf 136903762043081) (lf 136903762043081)) (node (lf 69827109511255) (lf 7969930265536739541004) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1122437) (lf 14020088513050138345532) (lf 8781695115361749106744) (lf 1122437)) (node (lf 1892535) (lf 100060793167926) (lf 1892535) (lf 1892535)) (node (lf 48933703852103) (lf 6346436651858344083484) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321433) (lf 891797947900542990) (lf 15101321433) (lf 15101321433))) (node (node (lf 42333143932933) (lf 3227925) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362412049) (lf 9371657637358869921808) (lf 4362412049) (lf 4362412049)) (node (lf 100948774286038799349235726) (lf 8264961087021922041886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121032745) (lf 1130534360702631992) (lf 8121032745) (lf 8121032745))) (node (node (lf 936828446616682632) (lf 3342675) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 9372080975723843518480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 7822230229749414133804) (lf 65426915254295) (lf 65426915254295)) (node (lf 860241) (lf 1108016360619688046) (lf 860241) (lf 860241))) (node (node (lf 10478164998020038606860) (lf 3359103) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 138550545711156) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 9371909871923351961676) (lf 680011) (lf 680011)) (node (lf 140204444672231) (lf 9076861011850404134926) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1122439) (lf 9408965512754617893054) (lf 9076861042636729712710) (lf 1122439)) (node (lf 15637749925) (lf 1135019264605519939) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013063) (lf 7822239228152575868956) (lf 119311039013063) (lf 119311039013063)) (node (lf 548899) (lf 1130522263658627092) (lf 548899) (lf 548899))) (node (node (lf 112710479126669) (lf 3440927) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579221) (lf 7822194185559232315408) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 9150548917749667250206) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976939) (lf 1071965573368102982) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981046450943836164) (lf 3490139) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 92369580261406) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116164807) (lf 9371909854331165917228) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 8560027915313891016712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8191210140077751713934) (lf 963849490866397200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 698134917183275016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9150697582724241866934) (lf 7674737329858134196246) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9740205152083120300036) (lf 138555109933248) (lf 8781695132953935151192) (lf 9740205152083120300036)) (node (lf 1417261) (lf 92368640737296) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 8265096193911231774748) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961376916589078724614) (lf 3522871) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103916265447573) (lf 8264961079325340647440) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 9150395800859894513704) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 1071971070926241872) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238650327059) (lf 3211625) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007679) (lf 100066832859176) (lf 1007679) (lf 1007679)) (node (lf 53332287348809) (lf 9371909858729212428340) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028021) (lf 8707908112678497615880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 303139) (lf 639043) (lf 303139) (lf 303139)) (node (lf 614467) (lf 136353133035596) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1062934733338279944) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466033208) (lf 7969885242734605287460) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 155653) (lf 136905775554745) (lf 9076689887159191650340) (lf 155653)) (node (lf 29140078338053) (lf 16643981347) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295834757) (lf 15033172046) (lf 14295834757) (lf 14295834757)) (node (lf 16980353181) (lf 1107970729612066824) (lf 16980353181) (lf 16980353181))) (node (node (lf 110510650499205) (lf 3227907) (lf 9076897081329353392216) (lf 110510650499205)) (node (lf 4094009357) (lf 109960827043856) (lf 4094009357) (lf 4094009357)) (node (lf 15772246155) (lf 9371909845535072895004) (lf 15772246155) (lf 15772246155)) (node (lf 1941733) (lf 1130512369127571492) (lf 1941733) (lf 1941733))) (node (node (lf 87420906365063) (lf 3359035) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 7822284257551779889168) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9371765736944066543656) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 1107999867945271376) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832446984199) (lf 3285391) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548443) (lf 116559507521576) (lf 1548443) (lf 1548443)) (node (lf 66526426865737) (lf 8265006136212335362102) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664461493) (lf 7969633027961332547596) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 80273610948740) (lf 1040507) (lf 9076689898154307928120) (lf 80273610948740)) (node (lf 810742502202318980) (lf 963857187447791646) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217785703672605851654) (lf 138555109113976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3293449) (lf 13624270987) (lf 13624270987)) (node (lf 16040419471) (lf 9150287701274697891856) (lf 16040419471) (lf 16040419471)) (node (lf 15906611405) (lf 7822194193255813709854) (lf 15906611405) (lf 15906611405)) (node (lf 16577847527) (lf 891813891691561016) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 3342663) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 1116971880478785552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832836821) (lf 9150539916047970631720) (lf 14832836821) (lf 14832836821)) (node (lf 69826438324303) (lf 1130534363923857512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963870386419851398) (lf 3506553) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389140541) (lf 138550008840236) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905638600) (lf 1135017065582280776) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1220741) (lf 9335178535360133824700) (lf 7969930297422576746566) (lf 1220741)) (node (lf 2751766537) (lf 963875879145463872) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 7822176177757792567324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843417) (lf 1062934733740933134) (lf 1843417) (lf 1843417))) (node (node (lf 81000834017446539126980612) (lf 3277079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 7822176171160722800656) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 900806792127774750) (lf 53331750412365) (lf 53331750412365)) (node (lf 128108608430249) (lf 936857584546742342) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 100066027552796) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151174) (lf 9297978762848117375020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 7674476113383164837896) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414155484147122316) (lf 3506559) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 12214452278) (lf 16980091037) (lf 16980091037)) (node (lf 2056413) (lf 1144031961552699470) (lf 2056413) (lf 2056413)) (node (lf 136905775308983) (lf 8781587009179482718228) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1237127) (lf 17114800321) (lf 9002983999846767853648) (lf 1237127)) (node (lf 128105521160357) (lf 138546787237955) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 864776895597117468) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3195173) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 7084360451406527102992) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 6641602578033813061672) (lf 6510223377) (lf 6510223377)) (node (lf 16040943819) (lf 1130537660177088582) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 3440993) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184553) (lf 109961766567966) (lf 136902151184553) (lf 136902151184553)) (node (lf 135804116066455) (lf 9372080991117006307372) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 7674737322161552801800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15100797073) (lf 11274838056) (lf 15100797073) (lf 15100797073)) (node (lf 2089151) (lf 13422411848) (lf 2089151) (lf 2089151)) (node (lf 6510321693) (lf 738675560167014408) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393817) (lf 9076734915458884042774) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 548871) (lf 136905775456473) (lf 8781587017975575740452) (lf 548871)) (node (lf 88255274378863047984037892) (lf 17046683683) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369609349) (lf 117661971955796) (lf 15369609349) (lf 15369609349)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127))) (node (node (lf 900799099506311300) (lf 3326211) (lf 9076870068527682142312) (lf 900799099506311300)) (node (lf 130303739125925) (lf 117657408552976) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504266) (lf 9372062967922403770396) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1876133) (lf 1130517866685792292) (lf 1876133) (lf 1876133))) (node (node (lf 10671480967) (lf 3375425) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 900799095546380304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089988771796639890) (lf 8265042157312772997160) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104127393965) (lf 1062968269717995608) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044239291965446) (lf 3506547) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564827) (lf 138549740404776) (lf 1564827) (lf 1564827)) (node (lf 12691900407449987498056) (lf 9371909859828724056118) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9298276040563618513076) (lf 7674584201973245181964) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2483101701) (lf 2089211) (lf 8781587028970692018232) (lf 2483101701)) (node (lf 1026919682631049348) (lf 810740295393411107) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023044231) (lf 6346391615862070296604) (lf 127008023044231) (lf 127008023044231)) (node (lf 1843297) (lf 1098963530625744908) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888523) (lf 3244301) (lf 24740957888523) (lf 24740957888523)) (node (lf 130854635782286) (lf 6641539514444890226704) (lf 130854635782286) (lf 130854635782286)) (node (lf 61028331806791) (lf 9297933719155262193694) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023655) (lf 972878684984377400) (lf 2023655) (lf 2023655))) (node (node (lf 114908697059469) (lf 3375437) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669463) (lf 9298113855443775946768) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482325) (lf 9371909852132142661672) (lf 16443482325) (lf 16443482325)) (node (lf 7449976937) (lf 1130538761970434152) (lf 7449976937) (lf 7449976937))) (node (node (lf 1286299) (lf 3375485) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 109963242962996) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 1117004865827618892) (lf 778333) (lf 778333)) (node (lf 113039213253971786519461942) (lf 7674584203072756809742) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1543577607) (lf 14093884496544365527102) (lf 9002947965552190685254) (lf 1543577607)) (node (lf 57727112224777) (lf 918844280247222339) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 9297915703657241051164) (lf 57730333745161) (lf 57730333745161)) (node (lf 827459) (lf 1107970730014720014) (lf 827459) (lf 827459))) (node (node (lf 95118293049483) (lf 3391773) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 9297915697060171284496) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 963857187447881758) (lf 5436465225) (lf 5436465225)) (node (lf 136904835670185) (lf 972886379418288198) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161436819) (lf 3211609) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 10469621788) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415315) (lf 954857684640317484) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 7969633025762309292040) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 774698305241579536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 136351656640566) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 1144052852273938510) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 7674584207470803320854) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 22541129293831) (lf 16980385985) (lf 9003056057440805912656) (lf 22541129293831)) (node (lf 7181017131) (lf 1144030862041055299) (lf 7181017131) (lf 7181017131)) (node (lf 15638143177) (lf 7822338307344378200092) (lf 15638143177) (lf 15638143177)) (node (lf 1876069) (lf 1130504671606538262) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3244331) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 9150395787665754980368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085524113) (lf 7895981175048344272936) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315742797) (lf 972891879123910736) (lf 7315742797) (lf 7315742797))) (node (node (lf 810733704834072708) (lf 3539297) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780456) (lf 117658348077086) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076770979996205891734) (lf 8265006135112823734324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104933028083) (lf 8560226073697495678984) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15101075613) (lf 12080144436) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047702584) (lf 136352864600136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 1130512367248523272) (lf 8389369933) (lf 8389369933)) (node (lf 66528440164409) (lf 9076861016248450646038) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 548883) (lf 136905641238745) (lf 8707836070477622345764) (lf 548883)) (node (lf 95119098552453) (lf 918820090991370268) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554284164) (lf 139652204838996) (lf 125358554284164) (lf 125358554284164)) (node (lf 8523604055) (lf 828747552983023628) (lf 8523604055) (lf 8523604055))) (node (node (lf 900812294115631236) (lf 3482023) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304812884109) (lf 139647641436176) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 7379454321087469649950) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047274567) (lf 1130531060825522212) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973581) (lf 3506497) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 9371846788543219826704) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 8265060171711282511912) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135037413930401964) (lf 1098997064589541464) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615985488007) (lf 3162487) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 136903762043093) (lf 7822338327135587500096) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040562678857908) (lf 7969822179145682452492) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9463472261) (lf 14020088513050675347548) (lf 9002983986652628320312) (lf 9463472261)) (node (lf 12282306695) (lf 1116987273641484332) (lf 12282306695) (lf 12282306695)) (node (lf 1035945575462789254) (lf 7822131141761518780444) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1585320401457348688) (lf 738675560569667598) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3457297) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444817) (lf 7822131135164449013776) (lf 4362444817) (lf 4362444817)) (node (lf 61028197556239) (lf 7527091324072197799966) (lf 61028197556239) (lf 61028197556239)) (node (lf 7047274569) (lf 1062950677531951160) (lf 7047274569) (lf 7047274569))) (node (node (lf 114908697043081) (lf 3359055) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819292311) (lf 9371954874934276915216) (lf 12819292311) (lf 12819292311)) (node (lf 1761367) (lf 9372062974519473537064) (lf 1761367) (lf 1761367)) (node (lf 909393) (lf 1108015261108060268) (lf 909393) (lf 909393))) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 9371900864724097204300) (lf 761883) (lf 761883)) (node (lf 140204444672243) (lf 8560226076996030562318) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4764917767) (lf 17114783935) (lf 8707908146763358076998) (lf 4764917767)) (node (lf 57728185999369) (lf 954875276826345539) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564270279) (lf 8264952078723155656732) (lf 14564270279) (lf 14564270279)) (node (lf 843811) (lf 891797948303196180) (lf 843811) (lf 843811))) (node (node (lf 95117487743109) (lf 3522845) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308920467) (lf 7379472327789397770256) (lf 16308920467) (lf 16308920467)) (node (lf 5436465169) (lf 9150539910550412492830) (lf 5436465169) (lf 5436465169)) (node (lf 9150634525732254580904) (lf 1130531063107223622) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190509587) (lf 3359067) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511308769138242388008) (lf 136349911810076) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 135804250415303) (lf 9371900847131911159852) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867123) (lf 6789140484234552836104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14966579351) (lf 918813493921603600) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 112163071557696) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 9298276023513268551766) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363734) (lf 7305739397988488773654) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 79791760605864921497911300) (lf 1144052860462039232) (lf 9003083079038570184784) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 1144052852273938499) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 9371864809538799108124) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852630117) (lf 1062934734277804054) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789811215) (lf 3522869) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 7527091316375616405520) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329702032) (lf 9371720700947792756776) (lf 123159329702032) (lf 123159329702032)) (node (lf 8389501029) (lf 1130531063778312272) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 139648580960286) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 9371846808334429126708) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 8781623031379431981064) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123158188507292) (lf 12885450816) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581245) (lf 116561923440716) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 1130522262853320712) (lf 15101305037) (lf 15101305037)) (node (lf 66527500640313) (lf 8560118002699601379364) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1204357) (lf 16711884985) (lf 9076843009546522525732) (lf 1204357)) (node (lf 99517413499013) (lf 864777994370547742) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 139652339056726) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523603999) (lf 1130517865075179532) (lf 8523603999) (lf 8523603999))) (node (node (lf 2885804043) (lf 3178761) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 7084252365015470014480) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832771277) (lf 9150341752166807830558) (lf 14832771277) (lf 14832771277)) (node (lf 16040927463) (lf 1098968479434702884) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957263) (lf 3211591) (lf 5435957263) (lf 5435957263)) (node (lf 65424633258007) (lf 9298077826646756917264) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544308438262711230484) (lf 1134999473396236328) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523735147) (lf 1130538760896692312) (lf 8523735147) (lf 8523735147))) (node (node (lf 819742003734659206) (lf 3342711) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 116559775957036) (lf 1548349) (lf 1548349)) (node (lf 123709622493385) (lf 9298113881832055013440) (lf 123709622493385) (lf 123709622493385)) (node (lf 69827109511223) (lf 8560226075896518934540) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 10000375941) (lf 114852565098911132447113276) (lf 9003056044246666379320) (lf 10000375941)) (node (lf 1892487) (lf 900825483422752832) (lf 1892487) (lf 1892487)) (node (lf 57729796874311) (lf 6641584557038233780252) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321425) (lf 936833944174329870) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217674757) (lf 3277077) (lf 42334217674757) (lf 42334217674757)) (node (lf 532521) (lf 6346436645261274316816) (lf 532521) (lf 532521)) (node (lf 100949364581849158054887438) (lf 9150404802561591132190) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7047028777) (lf 1098979474550980664) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 86871887822876) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 8264952087519248678956) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657385143260479568) (lf 1130538762373087342) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10537312397) (lf 3383707) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 139650057355316) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 9371954907919625748556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672215) (lf 7305649324896429572116) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13355786375) (lf 17114833145) (lf 9076897071433748742214) (lf 13355786375)) (node (lf 12416524425) (lf 1144026463994478659) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035271) (lf 9150404801462079504412) (lf 128107132035271) (lf 128107132035271)) (node (lf 106994141370981130044981282) (lf 1044920335634071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3473695) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 8264916043329066860560) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 9298122870339612098590) (lf 5436448785) (lf 5436448785)) (node (lf 109412288176133265261412394) (lf 1071965571220619334) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10182981059645083369476) (lf 3539291) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 94568603549726) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 9150593961442522431532) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 7305739390291907379208) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671595665) (lf 1143993478645571600) (lf 10671595665) (lf 10671595665)) (node (lf 1564855) (lf 123158187999296) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 698136016694919176) (lf 1810525) (lf 1810525)) (node (lf 9372063017957162926262) (lf 8560181045397803286550) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 92918464454791) (lf 3162371) (lf 9003056061838852423768) (lf 92918464454791)) (node (lf 3020251149) (lf 94567664025616) (lf 3020251149) (lf 3020251149)) (node (lf 7181295691) (lf 9150539909450900865052) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 1107970730551590934) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593089371192508422) (lf 3178809) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859493557) (lf 9150404794865009737744) (lf 134702859493557) (lf 134702859493557)) (node (lf 7718215763) (lf 819747496393097256) (lf 7718215763) (lf 7718215763)) (node (lf 68726792429645) (lf 1130534362313244752) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 47830836371475) (lf 3260777) (lf 47830836371475) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 105564391079976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526963769431) (lf 9150593965840568942644) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641205973) (lf 8781695088973470040072) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 352291) (lf 14227767363) (lf 352291) (lf 352291)) (node (lf 680003) (lf 138552156323916) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 1130533257969762312) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543862660726840) (lf 8560181053094384680996) (lf 13872496543862660726840) (lf 13872496543862660726840)))))) (node (node (node (node (node (lf 548869) (lf 16712130793) (lf 7969930278730879074340) (lf 548869)) (node (lf 55528894341157) (lf 16643981379) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576581) (lf 16643981390) (lf 15369576581) (lf 15369576581)) (node (lf 9298167940976408625308) (lf 1130538755527983112) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110512261111941) (lf 3260675) (lf 8781713156148537688168) (lf 110512261111941)) (node (lf 7315234829) (lf 112159850332176) (lf 7315234829) (lf 7315234829)) (node (lf 128656552321162) (lf 9150593952646429409308) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906676901) (lf 936838887815544859) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 3391803) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 9150449830861283524624) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 8265006128515753967656) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 1044953871208480856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256632915856606773254) (lf 3375473) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 117659019165736) (lf 2056381) (lf 2056381)) (node (lf 66526963769417) (lf 900819986267308086) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664330421) (lf 7969669056758351577100) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1089541) (lf 1007731) (lf 7969930289725995352120) (lf 1089541)) (node (lf 1026919682631073957) (lf 1116979577060089886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217821732469624815622) (lf 139654620758136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3326217) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564815) (lf 9297861653864642740240) (lf 1564815) (lf 1564815)) (node (lf 14832738445) (lf 7895981169550786134046) (lf 14832738445) (lf 14832738445)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3375433) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819308727) (lf 1134986279256702992) (lf 12819308727) (lf 12819308727)) (node (lf 16443449557) (lf 8265105207707556298792) (lf 16443449557) (lf 16443449557)) (node (lf 17114718443) (lf 1099005862830047336) (lf 17114718443) (lf 17114718443))) (node (node (lf 7896026205551422750854) (lf 3539321) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 139649520484396) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570708) (lf 1144024264971239496) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 65427854778423) (lf 7674512145478718750734) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1351813) (lf 2089087) (lf 8560226107782356140102) (lf 1351813)) (node (lf 7046766629) (lf 1008911876090257472) (lf 7046766629) (lf 7046766629)) (node (lf 57730333810761) (lf 7895963154052764991516) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843409) (lf 1071941932995690510) (lf 1843409) (lf 1843409))) (node (node (lf 86321394720907) (lf 3293463) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 7895963147455695224848) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 7896125284738862252062) (lf 5436465229) (lf 5436465229)) (node (lf 136904835899593) (lf 936857582399258694) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 3424599) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 105563585773596) (lf 66524279136297) (lf 66524279136297)) (node (lf 103366625961301253300994070) (lf 9371765739143089799212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 7969624018563054534664) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 116560447045686) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810587) (lf 1144037459110920270) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 9002947938064399990804) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355901063) (lf 17114603713) (lf 9076770976141740277840) (lf 13355901063)) (node (lf 128104447385737) (lf 139646433083459) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564335817) (lf 7822284264148849655836) (lf 14564335817) (lf 14564335817)) (node (lf 1990887) (lf 1130538756333289492) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3227941) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93089501971846011145191444) (lf 7379508356586416799760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 6715389554328785485864) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023324234301610) (lf 1107994370387132486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670533) (lf 3473761) (lf 117108525670533) (lf 117108525670533)) (node (lf 864792845495992488) (lf 112160789856286) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571270) (lf 7379517383576880857140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329300533) (lf 7969885227341442498568) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15101075615) (lf 11543085091) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 116561655005256) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 828747552714588168) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393785) (lf 8560262110191096102934) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 155659) (lf 16712114409) (lf 9002947946860493013028) (lf 155659)) (node (lf 88255274414891845003001860) (lf 17046683715) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358554317000) (lf 123159530176596) (lf 125358554317000) (lf 125358554317000)) (node (lf 8523620447) (lf 698140415009931276) (lf 8523620447) (lf 8523620447))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 9076897090125446414440) (lf 7379454313395251101828)) (node (lf 130303739125901) (lf 123154966773776) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052440094493458444) (lf 9372080982320913285148) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1892455) (lf 972867689868099620) (lf 1892455) (lf 1892455))) (node (node (lf 711647915559436422) (lf 3408193) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 7896107262643771342864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 9150485872852442087464) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598604) (lf 1130533263338471512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985488019) (lf 3178869) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 139649252048936) (lf 2056383) (lf 2056383)) (node (lf 12691900407449987481672) (lf 9372080996614564446262) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9298276040563618382004) (lf 7969732107153134878732) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1409392645) (lf 2056435) (lf 9002947957855609290808) (lf 1409392645)) (node (lf 1499305) (lf 810740296400142376) (lf 1499305) (lf 1499305)) (node (lf 126458200129735) (lf 6641539521041959993372) (lf 126458200129735) (lf 126458200129735)) (node (lf 12986944728738600517712) (lf 1130537656284774412) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3162383) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362444841) (lf 6715326490739862650896) (lf 4362444841) (lf 4362444841)) (node (lf 44535523106831) (lf 7896017198347805163550) (lf 44535523106831) (lf 44535523106831)) (node (lf 1892551) (lf 1130522266074546232) (lf 1892551) (lf 1892551))) (node (node (lf 9731956873) (lf 3391821) (lf 9731956873) (lf 9731956873)) (node (lf 12282388631) (lf 9371900831738748370960) (lf 12282388631) (lf 12282388631)) (node (lf 14832803989) (lf 9150593959243499175976) (lf 14832803989) (lf 14832803989)) (node (lf 909421) (lf 1071986464089030764) (lf 909421) (lf 909421))) (node (node (lf 1302683) (lf 3391869) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 112162266251316) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 8265096220299510841420) (lf 761939) (lf 761939)) (node (lf 113038991888536552793096246) (lf 8560027918612425900046) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4764803079) (lf 115457101795695841518534718) (lf 9076734941847163109446) (lf 4764803079)) (node (lf 3825541129) (lf 109956397858883) (lf 3825541129) (lf 3825541129)) (node (lf 12101532535098593321030) (lf 9371702679952213475356) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 827427) (lf 738675560972320788) (lf 827427) (lf 827427))) (node (node (lf 112710479093899) (lf 3440925) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 9371702673355143708688) (lf 16308936883) (lf 16308936883)) (node (lf 44535523123217) (lf 1008893184392675358) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117020816129425608) (lf 1130522267014070342) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 116558702215196) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441748119) (lf 1008900880974069804) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 8559928836122088685576) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572064459407374) (lf 864770297789153296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 138550679928886) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 9150593983432754987092) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 7969732112650693017622) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 40134926016521) (lf 16711950529) (lf 9076843033735778336848) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 1135024762163740739) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14564270217) (lf 8265060165114212745244) (lf 14564270217) (lf 14564270217)) (node (lf 7315726437) (lf 891797948437413910) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3244337) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 9297969740255699828752) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 8264916056523206393896) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315742765) (lf 972891876976427088) (lf 7315742765) (lf 7315742765))) (node (node (lf 954848892909928580) (lf 3162467) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120764072) (lf 123155906297886) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9076798002144061472918) (lf 7896107282434980642868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320661) (lf 8707800026287440527368) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15101075601) (lf 12214255651) (lf 15101075601) (lf 15101075601)) (node (lf 1581247) (lf 138551887888456) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 936833943771676680) (lf 6241755165) (lf 6241755165)) (node (lf 66528306077785) (lf 9076897045045469675542) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641238713) (lf 9076770951952484466724) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 85767142006812) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554316932) (lf 123159664394326) (lf 125358554316932) (lf 125358554316932)) (node (lf 6376054815) (lf 1130504670935449612) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 6346382602065745772560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906480331) (lf 756691604051656734) (lf 15906480331) (lf 15906480331)) (node (lf 7986864231) (lf 1062939682415673380) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508531) (lf 918813494055895056) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544200349672429731860) (lf 963862685006020648) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9298226494919463764140) (lf 1130537661385048152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532423) (lf 3211639) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 109962706092076) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 9371864829330008408128) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 14020088513050675347516) (lf 9076770962947600744504) (lf 10000343173)) (node (lf 15503646889) (lf 864790088998453300) (lf 15503646889) (lf 15503646889)) (node (lf 126458200121478) (lf 8264852999531353325596) (lf 126458200121478) (lf 126458200121478)) (node (lf 1585320401457315920) (lf 1130493675953225742) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 3178773) (lf 42334217707533) (lf 42334217707533)) (node (lf 532525) (lf 9150296708473952649232) (lf 532525) (lf 532525)) (node (lf 61028197523471) (lf 7822239229252087496734) (lf 61028197523471) (lf 61028197523471)) (node (lf 7047258185) (lf 1130533261190987832) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940557) (lf 3408207) (lf 14026940557) (lf 14026940557)) (node (lf 16577454263) (lf 9298275985030361579536) (lf 16577454263) (lf 16577454263)) (node (lf 65426915254343) (lf 9372080988917983051816) (lf 65426915254343) (lf 65426915254343)) (node (lf 893033) (lf 1130538762238869612) (lf 893033) (lf 893033))) (node (node (lf 10478164980977407000588) (lf 3506557) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 123157382692916) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 8265105227498765598796) (lf 778323) (lf 778323)) (node (lf 136905775538391) (lf 8707800029585975410702) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 9597689991) (lf 17114718431) (lf 8781695123058330501190) (lf 9597689991)) (node (lf 12416524453) (lf 1008918473160097859) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 9297969746852769595420) (lf 15638012103) (lf 15638012103)) (node (lf 876611) (lf 1130512368053829652) (lf 876611) (lf 876611))) (node (node (lf 112709673787525) (lf 3359007) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089971177462849682) (lf 7527046280379342618640) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5436448841) (lf 9371900839435329765406) (lf 5436448841) (lf 5436448841)) (node (lf 1117020816129196200) (lf 1062958374113345606) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 29139004465157) (lf 3391835) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719541) (lf 138548935098396) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 8265105209906579554348) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306159701) (lf 7674584199774221926408) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12819095695) (lf 79170072240144) (lf 12819095695) (lf 12819095695)) (node (lf 12953575607) (lf 12885540928) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 9298276029010826690656) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 7969822184643240591382) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 9740205152082650513412) (lf 139654889996480) (lf 9076870055333542608976) (lf 9740205152082650513412)) (node (lf 1400971) (lf 85771570872336) (lf 1400971) (lf 1400971)) (node (lf 8560262142083443769480) (lf 954848888547295260) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 1130533258909286422) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789794827) (lf 3359031) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322573461) (lf 819734302253563920) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 7379508369780556333096) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389501005) (lf 1062963871671484496) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087519248516) (lf 3342691) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516147) (lf 94569274638376) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 8265096207105371308084) (lf 48934106603593) (lf 48934106603593)) (node (lf 134706483601589) (lf 9002983960264349253640) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188507280) (lf 13422362691) (lf 123158188507280) (lf 123158188507280)) (node (lf 1581241) (lf 117661435084876) (lf 1581241) (lf 1581241)) (node (lf 16980386013) (lf 1044920334828765192) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 8707691955289546227748) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1138823) (lf 136904835801273) (lf 9076861023945032040484) (lf 1138823)) (node (lf 125906229502117) (lf 900806791725080606) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990151) (lf 136354475212896) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321431) (lf 972862741059141644) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3211529) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 702640711941718032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513101) (lf 9297915704756752678942) (lf 15906513101) (lf 15906513101)) (node (lf 16577798375) (lf 1130537657895387172) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 3227975) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579666835947542) (lf 954842291477528592) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564368595) (lf 1144006672785195048) (lf 14564368595) (lf 14564368595)) (node (lf 7449960527) (lf 1062977065811017832) (lf 7449960527) (lf 7449960527))) (node (node (lf 963857191810515078) (lf 3375481) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930389) (lf 8265105220901695832128) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528440279127) (lf 8707800028486463782924) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 11074117765) (lf 16980549869) (lf 9076843020541638803512) (lf 11074117765)) (node (lf 126456052383878) (lf 918839882200670272) (lf 126456052383878) (lf 126456052383878)) (node (lf 44535120453641) (lf 6715371533333206204444) (lf 44535120453641) (lf 44535120453641)) (node (lf 1843423) (lf 972862741193359374) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 3326229) (lf 42334217805837) (lf 42334217805837)) (node (lf 335889) (lf 6715371526736136437776) (lf 335889) (lf 335889)) (node (lf 100949364644900102929465358) (lf 9297978755151535980574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751456828358694338600) (lf 1130537659237564472) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 92369446043676) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 9297969755648862617644) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 1108019659154571380) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 3408255) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 105565330604086) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 963886874261880910) (lf 1827037) (lf 1827037)) (node (lf 140204444672183) (lf 7674584206371291693076) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 10134610055) (lf 17114833121) (lf 8560262142076933308496) (lf 10134610055)) (node (lf 15637881001) (lf 116553870327875) (lf 15637881001) (lf 15637881001)) (node (lf 114912455614601) (lf 9297978754052024352796) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892581) (lf 1130531059751780372) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3490079) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 9297933711458680799248) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 9371909846634584522782) (lf 6510223433) (lf 6510223433)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288703145) (lf 98966650126366) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164759) (lf 9298167914032467279916) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867093) (lf 7674674271766769500168) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12953313437) (lf 10469531676) (lf 12953313437) (lf 12953313437)) (node (lf 12819292319) (lf 136352327729216) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 698139315229851656) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 9002902903167637831702) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 9076843038133824847960) (lf 110510650499207)) (node (lf 7315234859) (lf 98965710602256) (lf 7315234859) (lf 7315234859)) (node (lf 5302214667) (lf 9298113862040845713436) (lf 5302214667) (lf 5302214667)) (node (lf 1908965) (lf 828752501791981604) (lf 1908965) (lf 1908965))) (node (node (lf 9961593097067841052678) (lf 3277113) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 101716973625493) (lf 9297978747454954586128) (lf 101716973625493) (lf 101716973625493)) (node (lf 102158438002440724053245970) (lf 7822239234749645635624) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68726792233005) (lf 1098992668690514000) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650327047) (lf 3309929) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564861) (lf 109962437656616) (lf 1564861) (lf 1564861)) (node (lf 66526426882121) (lf 9298167918430513791028) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641205941) (lf 9076861008551869251592) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 417827) (lf 14362001475) (lf 417827) (lf 417827)) (node (lf 14295867593) (lf 139651667968076) (lf 14295867593) (lf 14295867593)) (node (lf 14832803997) (lf 1071941932593037320) (lf 14832803997) (lf 14832803997)) (node (lf 13872496542763149099064) (lf 8707755005684329529380) (lf 13872496542763149099064) (lf 13872496542763149099064)))))))
set_option maxRecDepth 524288 in
private def p44473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e32905c3f9084e06248fb8920a4131a6c2a18426a40f47c4027920592fe01dc901c95f1149480633e88150da904a601a812923b547fe33e88170da946260fd9188a3fb1e2c16787189167266445951fb8aae10d20cec01d003206728fcc019033d20163a288050fb547de4c288c4a3eb018c2194313843205ac187c31307020c3a885c069221547ce2348d3f8cfe1b3a0d2c3a5073e0e8469f41a1834a00840d0479586922ee41a78baa8f1f050c0b647198f2a198c3c747158e32198438a51f18d2a1afa8f7c68d0459148e29185daa3db027c07351eb8e8a1e328f4c7450d121e328f3c18f02920c441b451e38d1a08b40af8169004a033c20b51e196c62d7c19f8b60a05f40bc8f191e120bd47960a1819ea3c740bc81451e18fe641b2832d029205a1cb481542898a16176a106c1fb00620a24106502fa05e41943f89026a05f1fd43f7902ea3bf1d148e84fb79f6e1cdc7da51dd82d20c328edc09f01d51f76416882b10e91f663ec86670fb947661ec9116a3af17cc2fa8416a3ab270447cc9a311f1474e3d1879b17a1474635288510fad473e3eb87d5067215a28e6c09f01d1472e0d981ad01d147262818750a38f05b429951c5923a26464d58990a387027c08751c184e600928dfc425237b46b403c51af809e46ba212c3f90849410e82187f10fde40da821d0430fea42128ddc2cb073546e63f387e5206546de1c28397052d46d6022816ea3671aa43354aeba3662bbc3af8aeaa3671d843b28b2ca36301d4472c8e51356227a477c99911dd46be1fc842500ea46b648d89a91139459e0109166a357112c21e8dec958713442728ac29ccb3afc16f8e64a35314544d9893f934624fa8d3c46f007610528d2c66b105e1d2c2ed51a388da1b3a4d7c69d0da122464d788912343258c319519f87460fb24d0c9b30ff6224e44989a0a33b0e9441b48358bc620d28cdc8e3233326a448d519783f6083241bc823106d465602c808ca3272a34540818314f1464634e86cea31720bc8c5518f915a239a8c6c2710735462e3a385daa3130b7c3398033041d03c60a1816e81db03b400d80f0a30f1e0c3b9866aa30b20943cd8848a3070ebc37f883aa30325a44b58914a2ff20ac2fe8779108905de2a4910111b505c60d486330a2606e204ac171003a05da049c0950032024a8bec045082145ee01180210c4e043a441c017110622028bcc6e5090d45ce0339172a2ef18d44269175a14225828b9c5650d5610da8b8c3e510b545be33f840ea2db1a0412d86d291ff0ca412f823e91fb19cc10648898a4214b42ed487f91fa23fc43f8889132a25f48b5c7af0c961afa8b4c67d0da1459e011810ea2cb07dc2fc81f0a2c70b4c1cd51618bf612aa8afc781104145760228172a2b701148acc53102e5455e8ab902720521fa48185157a2ae417c3f6906ea2af1fd43f59066a2ab155c21b51539112253c2c551518286068a42dc82d10b5453e4c288fea29b011c012514b8a02176a8a4c50f0b15451e22b9134a28b450435f514384e20a5a47ac00b000223d245cc9ab117139267248e470bb5450689d897aa27f1a340238412a27b1a9c21b48f582ba23d42c5513b9356239289cc7450fb544de22e91358d4210ca858c145073522fe0e890b0911f223c45f40a78366029a899c985129d440e052810e91af440c46b513185ea1a2c3a48792a25f0854012511ba236235a896c71b055944ae25d88dd912a2372894c6870e2520d64118834a163043c011819c927342c449c51278dbe1caa892c6af0865448e356823ea24305240ce511f8286067288ecb6303c22d1a49ac935223726f44b0511982ce0584012511784e20ab244dc60d0bca12ec44d8934a22b178c5ab511383ce07b459e5111a20a18d2887c6af086d44368678bb6915b266445650fb937a24d245ec985117923d687d88b89133226447a510b8d5e08fa884c961128726f44a15107919a258a44ac8951271226e44d89610c6944168558962a20726f44d6494992d62522880c893128d43fe5ba8be303be2d6287ec3b521b543ee4d5894c919f23cc4d188cea1f309c486750f7835e06cc08750f58ec20eac41c50f38dbe1c42878c8f3134626ca877c6a521d61f5a876c69f0d9d1b66138870b042e0a6236bc6d70cbe1b62875c6670cd21caa874c65f0cc21caa873c897136d439605490e38dd2436a870c6a50fad26ee4dd89bd130d262644a8988a18b0eb486250dfa14226b286ec8250c321c8c42450d58752435286dc2710539436624185daa1af20ac1e1870d108942de41190b6a1ab208c2f887611071434e85e83eca1a3243c466c9b1119923ae43f88eb04dd433e10983bb052d23c64d888f0a19b15e427d8518a197102c01250c985de4302863c1510ea614ca862c5f10df220ea861c2cb218309c41dd839aa17f06a42f881b8a17b42ac48750bb86962eb285cc2c7064542de2f88838a16b1a2420a50b381ea429248bc899122d25be43f896f0cb942c64c589c2a15f0f941ec8872a15b140429950ab936226ba852c825214942a648690a7937a235a852c61b03561c8c1ea884d039a428e4e288df92d6237a850c9bd1375427e054829ca13b0eec14c48d3937626f44864897912e234a84dc4d12133183431a5097835217941d181b88c7306ac30883cd039518de31c85ad0c6d425637383970bb5) (q (ReplayFast.packedGroup 6 0x11c4046528580760232036c06d1eae40242389280a50700dc045528184c249fe01d8090a4fb3efc7f9900f061e0b8c5d6527b8f8a15b290fd21f1ead49e607e88b3123d49de34f86d0a4eb17442e58566853709c414d5273806a04cc0455267806a04cc046521f8d460984238921e850b26a4460406da01201b414252498082492292bc64d0c9619242a192090636486e49192570f5d0cb6196836ca2730bec178839a80db01b440d91392436499a913c11f244e3e3290dc06d100e486a036c06d023e3e32931c67f0da123fe29a87d8908704fc0c5406d8d46210c120823f00da044412781191fe63eb447f832b1f9a404493386a3048208fc18a92630a8624844c288c5031a071c8e15271837a07c28fdc6a108c247ea937c1d1021d210e93388432437404402781111d1a3a2408c811f1f5a3e3404f9263123626a444e926f004e00ac7df920f004a129c24c81470bb6076490d526f809e01da931c3f924123f34920c1d12385210e920811f1f1a210c7fc92558cf6010422b92498952104a421d2411086489608f8f8d00563efc254920e9087013c20c811f1f1a04647d692410cf61a7c088806b1d1a3a24421900700ee229c485892524aa08fc91292629087013c03b804f07f21a7c7468e89114e242c4929249054e0a84155900d0d32109c29a87db0e9a0e6c32283f5108621ea936c4a724d712642ed52598cfe4962934c55b0bb5499e8a38ff8a4cb45ec2ed5241a0160464920520f807a044408c920f1f59498e04f80410826105401284a7093214142ed81d9021d498635186d0a4bf1cac92dc7b50cd50cde027924286630cc419b839aa15f20fc3884285a01242bc14240058d36001292bc95f133548ae33d82410da148864c7899593522652857d147215d487e33f86d4a273093c7f950af9ff2093c7f98241215d001602783f90a72001421350af809e0fe435188ff047e3f3418a832b202248242a18005923624844d48985113a2314039800503150a168049139050a496c857881b1fe542be92d86a1215e08fc3668432a15f487c803925b100e404403c88a512be2404453890b133a254c3f086a10cf60c541a990af08ae1b4a857c7e10d421b3421a83eb0a6a1eb42c5858d0c1e177c91042958dbe1c4a03dd257245620fc14a828f23fa42bc1cd407980f2000403d525d865608fa92dc6a10cf6496622b86ce850b40241428ff9009e20648038079114e242c4929243249d0a1680486a31ff2013c89c867b00d60a148038079114e242c4929255047e48943675255a48640441fc867b06723f3429c84270d32403411789ae850b40243519255227109f6142827d06f9495e915883f04e2433c38c52498d4619ec92452558cf6468a928c745107e1e2a89cd009228e44e2927c80720211ec613c839a8f5b1ec432887aca4433a2c407900f0e7e1ebc3d6869722ed487e3508461086544e680590091ff20fe40279139249a01d4453890b124a487c9108ff306560ca480892091f994886804804f249a01d490f86a3249e1f84453890b124a0fe49108fcd241240449288699201a214411790e90da149460279009249a01d4453890b124a0fe492787e1084e14d4322846d0b5146f602291bca443487c351924f0fc2494480887e7201e19f4924521fa49e1f84027924d00ea229c485892507f201ac9108fcd2412487c8085221a4423fcc929c6a311fd48863f0925120221f9c807867d0d464884367524f9032493a91fc9b112c618c290fc6a3248e48fc34c921f201948fe1fc84270a6a48fa928c80d0672156491fc7d910a248fa926c02700564932927c46d17d949367df8529249719fc8dec46d082944e67fc804f200e44e49258ff30d46097c11f832b2379492e3f0804f0fda1fcc03c9011201e229c34f867d0e8a242c4929247249308bc368524787f21f6c8e88535201a1a6421351bda02246f49215139a01644e4920cfad055648fe397900ca2733fe4027900700f2229c4858925248640444a986a300d603cc91f8fcd067208fc9129241227204ea922c1bd007a03c289cc3390d4619fc02084150826143c2fd80cb0b16009429a8143029614cc4019138a4870fe434d8537084d49063518339047e48944038b10a47f03cc7fc804f200e01e444e89a91182229c4858953124a0fe403585392412162c808850f0d4619fc91f813b1ff2401c29c8041082a105c0658025027a062c18a9225047d48fe5428807244a2b2a91ec0190d12149c20a523b837a48e600c8021246f14a40b752358fc21564919c6450b5148c633786be8aa7154c2a785daa45f1afc916d19912f148ae41f92298e2219a43c55225846608c4117824108ee19fc36692219eae10e422b846d1ff2401c910900d1ff21a6402783f9244a109c48d89a9113a01dc03c8005241a04647d6921b038e07449058fcca44b3fe402785350a723f34912807700f24834913c1191f5a074490d52258d32013c453890b124a109425b8fad03a20682910cf57200e013c1558fad023201e4453890b124a488429a85372022488e42887d8a4430fe4213869b2022487490fc85121d548763eb87270cd5486e088811923863eb22b7cb250e462ce22b6c56d0b9215ba892c06922494866280856aa42f1d14344866aa42b1a2429391a6a42701340c5800500ed484601e920f837a4732906c02d0052) (ReplayFast.packedGroup 6 0x242c453922700f123060028e8d1d12254c4c088c0914b00142268253009a229403c92ab241e3efa452c535000a11341298e8d1d12229c48589531302229480886930fd2230635f92310b1619b4338900b0a1e4aa2452c535249e3fe43d6c6af22a90fae4ce8981000a0c5419590110d261fa48b5418d9eae06fc9128535249e3fe400286b104d2442c0028535249e3fe47f9818d1f9a159480886930fea11341298e8b062a21fc1a983eb1216229c160807887d71fd4349887f12a626742c5858d0e66177c3d6418d8a6a493c7fc8005089a094c885831523463efc0c6920f00f1063618a804d000a1fd429a844d04a63a2c45388a5113a242c4af89a912a6267448088c10b1616343998353031a177c1f586110f5a45dc80887c50fa234d28d1c04d2556468c421524f800a11341fc8695009e493a957c1bd02d94ab633887ef23e148969329224a55700ac03b52a9a01e204c03d52a784a62dfa912cf57037e3fe40278005089a48949219234a54714e421341c384d22dfa0dfc1c3037e401c95192a58b364492951c1bf200e115403484358d5e10d294fc6a70869070e0df900703863d5c94f843925461554808800504a62e2c3f1900f0c8a149c2d552a3a00e4a7c21c9232a53f06fc80381c31eae0014129845516fd251e2a285bd128e268c4ac529d8d4e4a82934c3292215491e0318436837f401c0df8f571ff2491c3f08005088a094c01592070ce24a72923d0071eae3fe40df92691f9a013c002844504a63efc40490110a5249147c6920d023e01d4453890b1302491c94ec811201d48fe91f893ca4d3013c002844507f24894904925d90124042923c6710fc647c20dfc0051ff21a541fc8f57088a013c93481be86d71ab492e41bfa48e3fcc7fc8f5706d606fc7e6436ba48e3fcc7fc8f57009e001422283f90386489490490110d5a0cac1b5836d0fb220143ed83b30cc61d343a5929d062149a629a924fa44a109a923cff91eae070c9278fcd009e00142228253244a2e2c3f887eb201e40443a286ad0672491a927c04f000a11141fc9225241248d680886ad22ab001439b873320164034588c6df10a21caa587c6e10bb5070e00286b104d220749348fcd00ca070c457c6af22a9070e00286b104d249a47e680651eae094c7468e891ff20fe434a8445009e2c3c0df85350b26109c48d89a9113a2c447df8143008a483c078802500ea48340e180a10aa506fe587804f000a111419480651d1a3a240d181a1004600740a18149038e3efc58888a7113a074c0e8890b13523eb449288af02324a3480682a301f60e6c04c83f11f1a0da40df90c101ce03bc0f283ff0b4d2c3e0278005088a1a541fc8329161e14d4213891b13522274588924f1f7d2c460278005088a0ca403282531d1a3a2401580750222046408f8fad1f1a074489082a1054e0e6c0df83f103e12c3e2d481a103ca07447d68119161e2c4457987a3246a4042932c069221d483e0228e8d1d12044408c811f1f5a3e34030809f241e00942538499028e4992927c529249d49a6934845524d210e47ab804d000a1ac41348ff907f21a549129209084e404429a832b25454a76002869507f2489421385351d1a3a2429480450b4e105c31091d70bb6125c94f52699eae49a418a929d009a00141fc8695088a48949048427202214d4951c7d910a24a86399900ca44b00142228253123626a444e807700f2489494fc737201549a6934929da24a3fe2934c005088a08bc5e051fb8ac249a2804c06723f5203608c8070800b402440686a1000a10e490f529b8bf614ca94cc05d08654a4e21c8432a43f01a421947ad8f5a0d4c1e789978c1e45da40ac5811821004e34b86db0f5e265c4ce89ab121625c4464865d0026062a406d21f25324a4c90f80191ff2001421c90090886401c40f880d102a19fc8de84151fe640448078fbf061e16541718bb50a8601947e6529980b63d5a94bc3e903e1487e7fc921f000a401c804843908864a047ab521fa43e20648045295935222ba949d0090d460014804867f08721b3a90fd21f1ff14a3e01b8090a37b19fc8de528b83a2067a93cc08d24b3006c937521fa43e4964803521f800a4024221921ea4b34024351806ca37b14a48de524f8c8a16aa926c9bd120a0df28d1c8c5130a228a036c67f23450016036806900091956350842e85f71a8492c400580da016c804800500d906263a287d4800b3d5c32a881b00ca3f34926900700c23eb432a825f0d463fe402481190a723a34744924f0312000c7df800506d60db417882fb07b20e6c151900d096e498e93c928c800b0c5419580052021493632a881f249a01847d680651f9a097c3518ff900920464927c3f91d1a3a2403988a712162494904928d20224034195836b06da0ecc1ec82a307360bc41678fbf0fb614d40c4c02b027e0624039465580b63fcc7ab8ff90caa01940308fcd1f5a498c08c8ff9200e3d5c945924ea4c708c490dc6a324c519560328ff307f201247e686550fc2203440a9011201e1a6c2a1831b24121cfc90d465580c23eb400c80210caa0464294816f08da4a3a948c67b05294a3e54281eb0b554a3634c84b708491956236928c831322744d488c1114e242c492889f135622041fc84270312108c32a80f7002d4a36351927d04624802945c31b00094a2601b808ca50f))) (q (ReplayFast.packedGroup 6 0x20e2211c3f9084520ee411883a909b209442641bf900206fa47dc91911f5238648c88e091ab246446a490792d6241a499c96b12d1242e4b58932911b242c44649039216240a453c90b114d222e4af888a918f257c4634931931624c2495c98b125522d64c588b49253268c49448f3934623ca36ec9b10db923b64d888ec910f26c4443492f936224ba484c9bd121123de4de88f684df266413748ab935622aa43ec9a910f91d0e4c687428dbb260c36e465d92ee19724abc9750cb925564b9865c8b7b25742de493b92b216f2484c9550b79241e4ad85bc91db255c2de44ff927613fa1bec90906f9221e483837c84df23b41374017910e005a442c885002d21f643e80169117222c00b488d911a005a4bec83f0d0648a24b8c6690e2125462578424929f1a9c217494b80a64a3219bc443066d248e41791c8841b19dc106491b84964622482c6a322d9053e0d8814e8ea320bc3a841c5835a0712373c8310dcd076e0d781da908b20ac42248c9876242da462c0652425230603292528c97180486b407b8942104a002c0051ff201ec0298fad031a04bc0028ff900f6063432580591182014c7d69259011523060028ff900f6014c7d6818d0c9601644608089045e22fa460c18d000a3fe403d80531f5a04bc0c680051ff201ec0298fad0c96016493c44218d2a0fe49178420914b14042b347ad85b21e3a002c7ad0009220643c877910ed1eb622c818c8c97063402d8fcd0c9601547fc86af086606347e6864b00aa11647fc464b8f5a063402d807b0c961abc94947ad9f9a1eb40c6805b00aa3fe4357887e8f5b063412e807b08b21eb243fc4590865210e3558432800b063402e8433253a00123d6c07b031a017493f47a980761164048464b800a3fcc128864b200e3f343fa818d0f521a4c29d831b10fe23041a8890b05b22324421818b1f7e04f401b81730a1e162c4a78951130a257c4be899b22d51ea680887ad00f51c760de816d0046039a325c18d00f60014950846300ba163635384328a231a14924431787ba430a061c1430b1901ee0c6800500f6144480387f50fd23fcc808805b04ba0daa03dc0051ff214448038441031a030c01b805b0e3a01ec7f9825d06d6022c80885372486306448d856d13521ea44a5914880f714440028ff9200e110438e80c30d2a0fe403d8fcd0a72109c60c89230ada257c356897f04a2260203dc5111ff2401c38e80c30286192c491895f12fe00142208695031a3a347448251062e2e2c95692310cda403c805853100f51c760c6805b000a3fe428890070882030c01b871d04ba0dac04590110a6e490c48d89a91296162c28787a90ada063412e8b8700b6001415e873317b640341ae87af8d5208fa3d4c32901e2077488f471d9ff2144480380c31fe61c747e680050d2a0fe42208539084e248c4af897f04a21ccc8f8900d24ae1aa44c090108e3b3fcc8038ff90286192c491895f12fe0014220869504a247c495692310e6619b4807900b201a14c436f915d0ee246ca325c18d00b60014220869507f2109c92185352022163619c81a28a23030c294818d234e1a14805873700090c6624184aa862f016c34a83f904a22e2c35f89791352246c2138535045e068a07fc6a51149030e0618fbf000a3fe40c6805b04ba0dac80880ff200e110429b87e92486246c49089a9130a252c462858b0a1e144c8078689062e0c5419488431f990c5e0c6825d00b6001411f86670d524034409878b107e489207fc18d0186097402d80ff087249fa07fc18d0186097402d836b20223efc0028ff901fe1f8c90740ff831a097402d836b2022001434a83f901fe3f3409f85432412247449189211356257c4c28971133623140c58315047e1aa418b900c81ff063412e805b06d64044002869507f20ca411f86a9201a03fc29a8427123a248c4d5895f12e2266c18bc317201e19c439f87a90e3a197440e8a04862f48540c640ff831a06840d181c7003a022c08881091f5a4a3425b891f116603fa13ec62522e1030e7fc827d200e3efc7f99235000a1fd4220818d0a6e490c48e8923123626ac4af89a9110222ac4bf899b1296162c2c6850f0a22144c80786890076105c244818d0076063402d80050d2a0fe418b808b24e604440978f8d1f5a00bc128809913c6005c0aa80c2862f001474582410d7e192c39987af0f520c644cb427da3463efc7f9818d242a403c171830f000a3fcc0c69215201e1fc45dc925d1fe606340028ff9242a403c21c803b00b602443f88bb90ae63a2c743864524ce2edc7c6863712c226f4482822f0872016c9338ba9062e0c6413e8b91244e16548d386850535489e5da841b17614896396900aa4270ce489143538d2a0c6c3f5854310fe0d4a907d215201d468e0c6846f031a485493e5177903a48ca8aac963127b26c449e4f5787f24a8a402c6ad065620124ced18b0a5f176c0a5850c8a4714bc2914981808a001435f92310cda19c4805900f0e8a14c490b84170e0220043c548c18d262302452c8510fa90fae0898074837f1a0c928418d9eae001412981bf244a14d49278ff9031a22941f548c1930226748b543eb800a11348859269062a0fac7e6890b114e232490948a5831a3d5c0df92250a6a493c7fc88a51f9a15944604901808a0092460c00520221fa4349924f1ff201a422682531182) (q (ReplayFast.packedGroup 6 0x1948f3522f88ae104a916c253211148a68d68424a427023c7bf9213048a407a90ac08f1efe10e421f9214a42748a49099040a453023c1278f7ea4270904848808f1efe3cdc79a82532426422483991e700d2018482d8fbb096e046409b8a88a42709040478f7f1e6e3cd4092825321121a048f3822b009201a403082ff20b63eec7e4843f0056252c8d6d1ad00e519063f09212811f190404752278272024a047c08f007611bc8c1522590fa22a4062464184c21902909c6430b51190684492132112023c39d90730c8211d427a522380620a048cb521d8c8213d2909c1391fa1483e345822aa40f0b2c1ee833a9fa716fc2b5409180720242133c3bb21b5023e7e9901f011e0964133408f8266023a133c2671fa6407c01c920f04560eec903520f9fa61a3480f5207a1b6099a8c1c05b0121444e34e86d284cf3f4c80f8039011e04e4839873b2112099c801c68104513f4e047900323063fb47e98201011e420c26181331f4a0a6c140911301122dda889cfa50502080414d9112a307023c09991830402420c7d2829b0502444c7d2828104020a6c0bc808f21061164238808920b615b48448539048e33b2889d07322262e5a8c1c139011d400e09c9072811f00ec047900321120164943500380760164046846b1fa13f4e12382432112230482044658e66460a047d0031f4a00d4047905b00ba3f4c844846501193f4e047905b00ba400c7d280351fa60232806c4c51511023e7f6920f1f7601448018fa5006a420c20c85390ada481c02d900d011e4224120825d04b21a542209041203e109c3fa867324254856839867f00f5481e9038fed0a723eec257811d1641483e8018fa5006a015c0458fed2106090412c901f241e10e412e8261208242243fa86731fa6416c02a85390d2a109c909d22d23e1483e8018fa500ae482e01a808ca007400c7dd920b00ae4a12905d0031f7611c484482ab24131ccc848520788d641ca8f3c6a30d02472611f822b062e08a2801d1c9022a3fb4841845920b615b480151cf8d1a08aa8e4c115210647247f68ff12006416a8e4c56d237301749424885915a22128d1c68d0451462621a853922a7454c49051838b1a4242889c4470876422482d805d2269407601c808aa033015c0465013804605ca7e9c45f1fa31cec83949ab90a226aa7e7cfcf0a723f4a7c8c3df06753d5e3ef8e8d8a161d340a7443580aa3d5a1f9c43508e20fcc746800487e7444c1f9491f8c6623b44b143f3886a11bc002811d07e6014c00284af00b610d421c8faf2026460c04481331f2202648c290190d5208fc07e88b3123e108c9218539203a0ce47e8518580a6498a8c1c3f3000a45b62578a88a2d70b2c18449a9837a0c3a1f9c00507e626a28a4c2d31245447613c866aa21f14c420b43f380b6443a17ec2fd07e60dba802ca8b0af22a427e5d0051f95444e2388434a1eb18b40fa50d7a1d226ba862c69d0cf61b42861c3e1073542de31681f2a12b0164045501b90260dba80bc9091195400e29c8a8c9fe7202c9114faf8e760012743c57d1519266618d853b179103fe3a2880101fd263636f9216886b001402d843524fe0984746443580b610d44c680051f5e09840488035133212bc7434faf931a016c21a80051fe626a27d6c163029d3eae33887f10d7d3ea6294841493332f944c6c005131a016c21a92811f5526364c68fbf13313a2e8a780169333016c21a898d1d1600147d4803b242a0144046809104ba04cc80b80991f5a3ebc801850f0a522664187813f005e0b8c0ae89ed13d622f2805d00b01f9400e80d843d2005405e7c8843d1f152636002803b00b610d4048826113193f4e2a190169f9f3f3c29b8fd2a0230284074500f859a053a806c26100b6023a401c69f10060622805c8b31109401629c853b2009401e47085bca00309843694ffd8132220a7fcc53121693fc602e84309f9b18a40ed4fbd8906029a742ce831d0a176a7d4cfd1087a3f2a745c03b00b23ef402c809100b210c474580051f9a09747d48ff11fe712bc5f24fcd80b210c4745800504ba3eba7e0c57d17d13ebe7fa843d1fe13eae7d7843d1f553efe32288190b513a2e0028e8b00b23ef613080909d0f12c4800869d1d0e19ec36f872b0d9e13444318bea9f5b19142d24e8b9d1601642188be5135212bc746c73b1f5d3a1e7438f8a9d170164218808d1d1a13347454f8d83ca2eda746c98d23ca079429485a49d170cf402c8431131a3a3421e8fc1242a0c3c745901a9d1b0164218898d067a3ef490a830f20063a2e1718bb09d131a142094e8785363ffc1438b96937b031c01249b1a1d246424d5d0eb01fd26364c68ffb087a404a4d4c73b1ff9268e40c806c93333f0421e8fbc917b22f400b498d888e10ec7fe498b8286479a0b8c5e502e12616352921c93071ab48e7498180aa482a4bbc445240d1c7601e871c917f017c45f497590624252061c065018525ce22092ac92d70fe4904479587d21e524b4c7e3237123f60fd88fc92bf208c8c1495d8c2a46124add113223906e60d481b8839b06ac0e6483d904620f2105c1fb041508460fd8210841307ec104420f83f6083a0ddc1a9037506de0d481b6839f06ac0e741cb8356072a0e4c1ab0391109e1fc8426909f2094427484b904a212a424c8251091256641190c49233208c87a48399046) (ReplayFast.packedGroup 6 0x19438ed08320b615b47f68539170d193e0478f7f049e19fc08c804b005a148416f926905c23f2444e9093237a14c402291992106105421c845708d2416c8398539095e108a320c67d04be205c4d7462b84b608aa296c74905ad05d601e8531004a105c06781748a43023c7bf824f005a04640258071113e44ec92b9093113a466410782090c920a047d2909120e649e40478f7f009610e422b895120b513b622b905a88cb1a3402391c882b70c5c11f400f88ca003c0478f7f04a63eec08c83270d52012c79b8f3502b63f240158075113a4a54290817900ca08fc15482a3065e0e6c53d8b7f0e7641cc27484ed17022e0c5c485e1026e0fd484d8fa516fa258404c90a70c7203ea290c465011e3dfc7dd804b04a604640ad8fc9005601d444f800f1fda04fc53d89e313ca220c39d809920e604dc7d2422580ca0ca411f415b88ca003c0478f7f04a63eec08c83270d52012c79b8f3502b601940a1823f05520a8c194832f07364104112901f005a19cc03a889f2276495c107909305b2456a112c043060a08941e0878e82b71194007808f1efe3eec08c815b0a4214b4013802d239e407a296c08f1efe3eec0258119001e11940ad852104a601d444f913b0a5a407c95088fd1f4a09ec38e81371fa114b6232808f1efe3eec08c800f02b6148402191ce8a43424c338808f1efe094c35882d92546227c89d8521041e407c17f8b7f20821cec3f89073171625dc410845b20b51486849808f1efe094c358802d203e0bfc5bf90410e761fc48398b8b08ce2082232c3270d52023c90f8f7e82b7003c0478f7f04a63eec08c804b03aa407c016867302b60b64208c20f07e34974474415b808a056c8ac41d580861a2c183822a82b7003c19386a91e6e3cd40108145047e0aa4151833b07360c0c1f8901a801f003c0ad905a834f0104208415b80d2119439d845320e5025e22a8fa8801f023c7bf82531f7604642228695001e420c04b802d0052407c7d2815b09423f4204bc695011e3dfc22282531f7604648d784af20e6119c04b866d0ce619c480f92632125025e0478f7f088a1a547dd804b04a6046403a889d2332109c29a91af095e41cc233920312fe19048f8400f811e3dfc22286951f76012c08c92a9113a466421a8fed00ca10942579073084e14d4901897f252a227c89d83f904a6075482082570652407c8a881fb005a19cc47e92a11f9247c413d8fa50af201042508097027a003c0d341d5811e3dfc1298fbb0096046422292a9240625fc4b990930d2a22748cc8425095e41cc21a8fed084e14d44519133252a227c1fc86b1064e3cdc79a833d0fea09a435f864f133a143c29685210a62163c7e4862d00560754279813700ca023c7bf8fbb0232012c7d28099110604f411781a781f6071c0d341d58926176c42b81d50c5526760238689011e3dfc08c804b064e3cdc79a929d082a139c24e8493094226747d288570c5602640e380fa82b7023c7bf913f253a119c29490731f9212bc01591ae812f22e4441815b012e06d407752a984824a8e04780791efd4a863399222a53b1a340238416a2f302848bc521f8872111490f905aa51b19a4330879087d700a402583eaa4fb047c03c52638a4e49460238414a40b01340149204a483124c2ed521582564902904c2ff02d90c9e193920921110c9e0478f7f064e049408f907321223e92909c05f24dd424633f846900f50c9e1939213011e3dfc79b8f3524c6416c0279091087248542218fa5210600a48de8fc924a2227c89d86a300c24a4c80f82812446082433c82df212649f48205251811e3dfc7d2802900e14246848926320b61a640478f7f009e0c9c9098f371e6a0184949901f251a00b49289072a527011c8f3528d8cfe11a403d8fa5011e3dfc80f802d00ea227c89d829b0502488c1048ce90cf2097c849904105be3f247fcc0451ff101ee020807aa4df04c4937527d84be47fa8f3c25b23cd48be33f922ea4c74244193922d24c511760de812b23d90c9e848808f1efe3eec025811908ba41049469199252a097c94980fd012e02647d2927d20b6442c19382ad04e24a740de803d01ce04dc931529d9f761174820808f1efe4244946825f23324a540258119252603f404c8fa524fa416c88583150d4601a44608fed050a3f2409f818b0a6a10da949c4b1096e41cc82d8069226d4a3622e9041250e023c7bf81190096484c44e8070a50f023c7bf8027005a00ac80f8fc925030994340923585fe08aa22ec08f1efe04649099091246a3e9422e8027005a00ac80f8fc90d0246f48419281113a01e421c844900f641ca940d19924fa416c93fc069228d117691a8fa5011e3dfc08c90910096484c934889f113a44ec8cc86a324fa416c22e8905203e49e492b9092a4fb48544a5525785c2495a93cc67d101e1b3a22ed09108ba498e39a9072a46b023c7bf81192122012c9098029013249a444e929501fa12c425b9263246a41ca934c08f00e23dfa931d091096e416c0349134a4bb480c038525980ce44d2916c6a12459495e33c820ea4a7203c84941218d3200a40909251895a46ba927c4810dcd4926165833aa46b117482d521580824852909d213011e3dfc1228047203d48ce40f84730dad48b622e91f4a427023c7bf9213245a48cc80f82410d0208ac1338228a467023c1228f7ea463)))) (q (q (ReplayFast.packedGroup 6 0x31424588ee95af091433b922311d2480c47388ad023e0a1c7bf83eb001203142458e3d1e6e3b124d1c2c312ea4d3c89b8ad7048a19dc91188e924061a7408f8027134634ee027807093470e141438397053a268c7708201070a171c1c985d51d9601141888e550a660b942898d3a95af091433b922311d2480c47388ad023e0a1c0138ad7018a00240384cf199e23b142248eca99e310fc2218eec95af091433b802709161fc421c846908ae3dfc0278ec491df38f438e8ec48fe31a7493c42c392ea4d3c1c28397053a0e4c9a2833d15ae0b0c02186811f921fc418642c38d3a08fc127833d023e0a1c1c2839326ba228442b935911de0c2c67882c30696339256bc97504b60aac9a2811f050e01ac9a780271c6a2b5c04c9365113e22ac062846926c14d96127802710194d86244864709dd4d663f0824f062a4d74451914f008a393c1a882e3101e3a729a2d34504b6097c73f534592ea047c14381b103664534155806b070a0e5c14e85cf0baa39fc460836b1cd23a8456b92331d1e15ac29d8b9e95af0e141cb829d0bb2171c255813b000a122c56b4975870a0e5c14e85d90b9e171c1c985d512ea4d841209359048a094c127872f1d363c8c75c86810d460dac33593450ea14d669ac934ea6c34d3c9b093598e5e4d629b1c047007637929b0c397071a0ab49a7802726ae4d8433b87370e5e1ce47918e2b1df61a8c9168edb009e3dfc22189a31e214d863978e9aa6bf184498b535d823e4d3401385d90b9e171c2ea880d00e238d40278e85245a12ac002935b89162e629acc03b1bfd4d5e0d881b322994d369ab934d1c4d4d5e14082871d2d4d5639c8e1aa6a70f341f65351826243da9a7c1b1036600929a6c2831c214d2e4bf9203269306cc0d78079101a04440878e08a2a714dc8a99242a68f1abc0348464a68b0c041135343846208cc21b5341817e06ea99fc4c50bc202fc0dd9073266524462f190d3107523e631387c5033215aa18fc3cb063e0fb447c8910a67b20c437285daa67706440cb8024a673183c41281a90bca23b299bc56d0ae214042d5533584ee0ab2999c5e109214cc63ba87850cd54cbe307915922ea18ca996c6670cbe1e42995c5e5262545661e99158a65317949899327a20e18ca992c4d30c1a4c8e2f293132643441c31a531f81ea134c0e6911b0c6d4c763448ff9082a4c6e07081c4a63317442e5856aa62f073498ad11b0c654c4e1d680b303754b6e41192daa62345e42ed495f8bc24ac44af530f89f6242296dd2db10754c363cd92f2a617178c48c53098a12053a977d2ef13654c1e1ea861d1099226644c87fe85db0e9c101834d05d94c163438228a56f054495b53038bda20ea980c74b0a194bfe3a689e293432684464512d81e644b2878d0f105d14bf62ef85830c5d4bee113868b0d0e211297cc1510a3145663079158a5ef428496552f58bda257a248c47b09214bce27d85790a91269e310885a913322644d352f18dd22112977c93f0a314b1e30a92c6a5db1d4c46452eb879e212a965c61925954ba61d587691071269631789331349424e30b83d50f36424c92952e381aa4b8a973c27107ca0ab2972c61b07aa4b2a971c0c900494b86165830ca5bf172c25552dd8d0a105296dc907136d250644c8940a5b318748ad52d78a664b562e884aaa5a720ec968c90b091947568ea884a937711ec246432393761cf20e7c3d10c2e060c3d181cf064623e446d52cfa1422132966c8d512814b2e391884ca59342ac41c52c78f36212a962c29725871a1c11552c1876217c4374883aa57f084c95e883f05314af6109830aa57714042b452b9a3aa0c8295bc75306194ad623d84bea567018401252b1936e24cc31752ad81ba0a72954c57d0c6d4a8e1ea884b2527428c0e6442f8d5610ba945c93909714a1e4df9281a1562462934c84d127212fa931c391053149762f4875f1071494e3af88c8a4a3437c41c521f920e27128f9c93f0a2947261ec82aca3631e94425515b87a645663ce884aa22741cc2475093a1be212a844c1090559420e8749112a0e724c4468494992922712485c90b136d416e4d988930ffd410624385daa03f26d44988490a03701147444fed8d061e34334870e9fa305e43cb833a9f931a041134fbb80ce10c27d4c24324452036025880c9f4b20648f94f7fa446047c8d84f3788ae1c724f1c14505ad1486290822c933b017c9454951805a047c8d892a090af19f43f8c69d101e1b4238ec0630b191906346804704550c9e346846700f5003e00782ab064d1486072809489db00fc114417585be0822047c68d24a1003e0478f7f1f76012c1938119001e42240ba9041250e230412f86411fda424c2908fc90822407c3408905135e10e43f0881f00e6420c45185132266162c29c84ec8823091433c82e508211486007908902ea410412f88c1064e1aa40478f7f0c9e407c12285208c9f010c94045218cfe46f436984570e3905d600790891f760c9c35487f1203e05d43278fec82eb01940079089011e3dfc12787f1203e00b47dd804b023249a444f913b24ae424c33e83270d52148416c82df1f92050c42b86cf02ea3e9414d828114fa11a409d48578fe2407c7dd800f2112023c7bf824f005a012c08c9269113e44ec92b92528fe3023c7bf824f001e4224482825b1e6e3cd4949846d08ae) (q (ReplayFast.packedGroup 6 0x6c40d98e23139a0a0456d49cd9c4637dc7798ed11e7606c40d989cd15b7453474949cd939a013c21f8029048a048403a8f23113e22ac79b82ab1c812736027843f005206c40d9914d1d2609147bf8649098e46ba442c5550012451c77988850e6a3c8a442c0c10dbe00248a38e23036606c40128555072e0e14342914d052e3a4c0fd82810e26011472e8df71e76388c01381ad0912100c205871d0276390456d8a97139a012c04c8f3702aa2212857c76d0ea137fe39a8dfea003011472c4f398eda201c3a845558aaa0e5c1c68f389d63093c7584fafa302426a79cd351055939360d681af03e538fe122824f1cfd23a61ad830c8e2f206c3684555818215540e14557805a00a47084555872e06c41c281b3229a0a5a113c69d05850026060839703620e140d982270012453414b81c28013030411386df001210e41cb81b1070a0e4c2ea81b30d0a453414b85571bb637946f782810062091c950843d088e239c6f58df3115a1a9c38e929f1bba155479b84890cd6103c38b87730ea1155e0d981b100124534113843904a6112c2228e1b241a001476292a10e3a23a471e92031019089e00484391c9a11141cb838d033e089c156429585ca3392113c6af23e901c644f8070801306c40d9914d0011067e3998eda8013067c0608397070a0a5c39980091c56070e342829480131ccc0cf855704a600243588029023e089c8008695009e254403a8e8f113a46648ff853508ce45dc0e1422784a617642e785c70baa38fc1138f391d36254402581311c9138fe71f8e8e833f067c39d8e1a833f06c40d9914d0aae3cec1298009215e40047d792a10e6638fc47492030e76067c77d50af8052094c34a804f235e25440028121095e3a6c1558e34a003094c2ec85cf0b8e175474289510e66012c76d82ab1c7538fe12989510e66012c78882ab1c7d067e01483eb00ea01340cf82ab1c653cee092811f1c353ce687b8397071a0ab2726c7331bfd392e04c8115096e46124d1c6a51621155e060839703620e140d9914d052e1ccc6ff86df0d0a1c4c24f81bf8e7637ba004c0c1072e06c41c281b30012376c342914d052e379412392a10e6644ec6ff897b0dbe06fc3f790af1c0106fe0d981b1229a3794123867323e21cec6f589a31bdd00260df825301820e5c0d883850366453414b80091c2200b49a585569c5b01143c74557836606c48a68e110ce61ccc8f8873b1c5638644d18e1a80131a141298e2d0aae0022716c1b30362453434287330e763a6c0028295893e0a522abc673254245042ab4009823e00a412982812542254439988e711d2002402788ad24060314244871320021b7c76d41bf84a603041cb81b1070a06cc3f787e9229a0a5c72681bf1c5a3a744a8873300963ce41558e4a9c9b094c7188ea112a21ccc0258f3b055639320dfc1bf107e06c40d990cb0e29488e35486ad1e75400680086a70d563cea8ffc04f084d40068008f3b1c620aac1f58e4ca0032c448005009836206b4021816ea00349f47154fa98dbe46ca7d2c64703e53b8634288ee8aaf1a4c3f486be833f06c40d78557033d34ee10e829695af06c40d6816e92eb1a1423388ef893e104a457c04f102f092403b46d58d464002161c8190d9d0846236881f0da903069a78385072e0a740608210844f116c2c642119c4e009c023803b008a4d3474b8dfb1cc2091408f8211044e0b0c78687f11cea205c78f927d088a22bc76b4817804e1fc473a90091a763b5a3f8c04d00e10b0e93e880d088611242268e451dae3bdc9168f1e844f389c122889f2276465c10492a102ea19e416c8f1f1d6a3cc440b82c31e1a089c17d8ed68587149c996806c844f110c5cb4211807637ec08f80471d2e09140228e61004e101c2028211113e227489d9199232e082495081750cf20b6478f8eb51e62115c2368ed7102e3c3419b87910e8a3cd2108c43900f103069a7803b01824d3c4ba82271dc208440228ad70912171c2ea916f0fe214ca108c22712ea4d3c16188ef1dc20a1c0139363008a377c10888e7115a3cdc9a88ddc9e6f026408a80c49dc34d3c11382c311de11a456bc7371bed23be1438385072e0a742ec85c711dd03061c28397053a4d3c11382c3050e17642e3803b018223be255935b1bdd03061c28397053a4d3c4ba822700760b0c143802726c608040fd804508ce377c10884670b1a37ac1fc88ef26a2377404c8115018123be0d9805300aa37749378de291c7090412182471bce48cc6fb42118cee0a1c10682111f52090412382e51bce1aa46fb91ff1c0103066ef83850726238c473887d115a03040aa8153173a2e4429383108c87190c0f942c38076376a113c975269e009c16182271c321a9c56b8e230cde094c9ab88ef11d210cc901843926912b5e16182271c3244dc9aa4227858625d49a782ab1c121cdc711869d044e2b5c21f84431c363e9470f4ad7804e04640278075113e44ec9ab8e110cee23ba113ce23070a0e5c14e8241048a093c7088e15047e1a04113835b0da123be9a691971c210b0e4ba934f058623bc56b804f023e009c39b80471d2609141f8820c95af268c39b8ed093471a9c229843291df0b0c39c87371de50b0e08f8975269e009c1618677048a488c4749203134634ec1228677244623a490188e7115a047c143802715ae10e403880090096) (ReplayFast.packedGroup 6 0x46c7308045012e3bdc060846b1bf600a408d8e6108d23c7c126867308a63b5c2338f0d087206b411a8f3112e625ec902913b1cea1eb41074235823639840d881ad0a6205ba08dc0971dee03042358dfb08d23c7c126867308a63b5c027869508ce3c3421c92ab12ee22743f787f50fd246647988eb51e6a47fc29a88048183046c0608049012e3bdc030806900b6391476b8dfb088a110c78f8f0d212219fc35191bd247a389c7308f310052044c369825b08223a5a08dc0c10032025c77b8397070a046c11a8137053a08c467491a3269908d606080691dae0fe40328e7500c239142118dfb0236012404b8ef7035e05d4713802902260fac04c8ab113a22b0444f8235110605ec579442380b6030208dc0971dee090408d92271bf5046e1298f1f0182006404b8ef7212209041cb8385053a09148018e968183030404b8ef7026e046a0bac0410942472a08dc0971dee128408bc397070a06b40d980e901da00fc14c4097812e045c7138175072e0e1414c81330421025e3278e451bf6012c08d81751d2e00b4122809700ea36fc44f889d1d6a44ec8cc92571e623cec76b84af235e252c211869b1e5e14d407f8f349e77045c7138e7f80823ce204bc64f1c8a012c08d81751d2e00b408b8e27008210e421f844b08923b5c78f8f0d0cfe025c20a8e610a4e10447984dbf9b7e39fc76b4f39836206cc03480249cff1cec78f881b05f536fe0ba8e97005a09143278e450236012c03a889d233212bc8d7894b08461a6c79785351e6a0cae1958ff28c9f05d408b8e27072e0e1414c812b042306b40d9804101cd05d61088dfb00b605d2108c211036206cc21f8ed700d24532108c1171c4e00fc9ab804900c2016c03480651c8a37ec76b84af023639fc79c86810c561a8c1088f3b1d6908463408e751dae173c2e385d50c9e0c041088e611e6214cc78685690a72144c6df4f3b849e2e0a79ccdfb1e3e094c76b8f1f0d2a37ec08d84af022e389c2618d09235e11dc015923b1cc13a8612a80789cff090412d8f1f0d2a46fa08bc0a9022e391456cc061001105d60d881b302e9045e08b8dfb0152016c0604117822e03cc26185d90b8e02a42558397070a06b40358009053a04ec0348ed7095e2b62731c61d03993976021934e9cb317c41d8883a9cab060c3d28e7c9bff42a41f64ddb895a12c42578eda962f17c441d4ad9953e2b6405f8b16895b17642e785c70baa38f472484ad1c75352e0d681af03e131460dc8b2191aa26e441d4121887e048214ac009052a01846ee48bd917a057214ac009052a01a46f54adb893e0a724e6c1bf1bed238e0d881ad246d0a5656d8009046227346f98ddb001200641cb8385035a0e4c4ba8467247248f414e8dfb1bbe380414391a31bca0c44471829495b703cc4608def027645b24e6c573083203cc46080090b9e17540328de30ad214e44e68def027612bc59049cd801201946f185730b9e175420c8569139a14e46ed8397070a0a746fd8287173d27361cb80f3071a0ab40e1839701e60e3415686df001208f41188019070a0e4c2ea82970d0e46cc115849f0e1e4cc4480cb110ea1230644288c1022a04646ed48c1801223040308e088c8706b40d7864291df06c40d6802b0aae482470548c1910a04440d681af0246047c7d28dee910b016c00445558d0a00ec23588ee8013089c00443f1850200121b5c5d90b9e171c2ea8e1905023a12113c1b1036600ec012417580720092004c555044e37bc4428ec5009e352c79d8e1b001227341cb81b1070a06cc56d9357052e0014140836b04be24047548e5907e205d21b5c00505023b1456d86a30362173c2ea81b3004a3144460836b0ae239c4782854319d9314600282811d8a013c1c283931d52314421c8cf124023bfc18582e119c931461408075113e44ec0ba900095b706c40d98245229a0012113c22715b6352c2638c509a9706c40d9914d0aad314656d888518a2386421f85551e7603046a5868f0d321a6c7158b111c61352e027922898a32b6c01485551e76089c2448009110a2734060839703620e140d9914d052e4a4439a84d71d363b6c122804f235e19247bf4adb844e12240048555110a2734060839703620e140d9914d052e4a446ff4227836206cc1138adb229a379256dc2271bfe0e141cb8201052e03040048555110a273433d8f38844f03040048555110a273433d8adb087210fc6788735044e3b6a56dc555001222144e68adb036206cc628914d1c213146060867b072e0e1410082970e6a3ce47154adb95b639741c2839704020a5c5cc81b1036600941c2839704020a5c12280290aaa3cec44281ad008a100c2058ad518a2352c09d8e631caa056403c88e50411398e1228029009e048403a889f227608240ac82ab1cc5397601485551e76002444289cd018217641cb83850b9e171c2ea9357052e3a140278e5d049e46b473f4e5d8cf604848a04adb8aaa002444289cd036206cc1408adb113a466472e914d1cff17642e785c70baa3a1473f804f04be23041b58e6912d63a8272ec28104f615540608009110a273433d824f1cba04849ab91419d363ce636f92910e221a740d883930baa06cc8d9802508063ce43674e5d850206c40d9914d1d052b6e2aa8f3b001222144e68adb009e013473788c11d4a093c03c4adb8052155479d8072939b))) (q (q (ReplayFast.packedGroup 6 0x144404b4003812e03ec32786790006070c7628075012e03ec0c686a30cf61b7c254866b0aae1c3a0e1c18d01f6495404b418d8c9e000c0c68f391d890636327818d1e72000c07d80970f5a01d20c6c0030c9e03ec04b84570eda01d639a8eda8007193c07d8073012e013c03a8029005619e400188c11c16386c8de8e1f00f222748cc92431c621a7c39a8b111c55000e04b80fb0c9e01d433c802d000619ec0c68005024a12a48e5812b03f612bc8c28e9b0d461b7c395870f065619aa0c6c0970c9e06b40d981c280eb193c07d80970cf21ed41c6804f0832193c07d8073012e227c450818d00ea22748cc8425095a376c4a58efa884b013c0398075012e06b40d9842504f612a407748a1835e0184324489f84b610423dac38d012e03ec33d86df0f6a12a4387418d824a06323dac0fb012e1b7c33d91b30aaf1a742ab432b90a20caa1c6c09701f6193c1c6876d8cf61a7436f866b072617543da90c5113e1d443b8876d0c5646dc388489f8cf61a7436f925e8f6b08c4004438d872e0e3456c82ac8f5b19ec36f869d0cd61b3c39583930baa1ed493c87508cf311a4770464f8032010400446498256470a212c89f113a44ec8cc84250c921a648cb8e9a8aaf2c4419542358e1e038c388412d94fe056453b40fb812e03ec09684390a21067e09b8234825b03ec096819e87d700fc012419f80e6025c0d881ad0366010425480ef239609ec14981111d2600b479c80251da20124030806500ea3904739889f113a44ec8cc9197129625ac33c8f231e56488c480412d825a39fc07d418d823238f2096c0fb033e04b4013802d00561cec0358097035a06cc25480ef0526063472789750c9d04b604b81ad036601040968111095203a2096c73b0082025c09684a900e6013c03a889f2276025c36f806b035a171c2ea81b301de09ec14988fd000a1aa4342841712ea1c3c32791870a6504b60398097035a06cc76284a3046a04b40778e3b04f60a4c0258e8300ea239447e419f81f6067c08880970bb2173c2e385d5023204943998e491df608d400c90f686d723f48cd8424833f03ec1f5819f00e6025c0d681b3009e01d444f913b0e6601041b584a911fa09ec07743eb812e009c016873306d706b40d981c31d3507ee0d681b31c6a070e254829301dd03ee0048061116603ec0e181fb1da10cae1c985d5107e1d420fdce3b00e6386404b81fb07d6227c455802901321a1c004801911820e4c2ea836b033d07ee22588a11d89070e07d80090092006446080730386111434a806503f600a403a91af113e227490188ab233225fc2ab832b0e66391a195c0651c661c6c39d832a8aaf002403280970d0e006446083930baa026425784b7065639e41b5c6df0d5246cc3958231045608a413d80c509121c3c99888510ea10cae34a8049084e14d404b896b086a488c195836b1e222c4478c432ba4461a5403980971df63c1436f92171dfe3eac1958ea886d700644ba809683f71a542228073012e382470781fb113a46642128435095e387c4ba8e1a83f71eb47508e14838700240e180651ce5070e7208e230012230404b801911c6392c79186a90092025c014807300ea22748cc896b16223caa07dc8b3001201244608073012e0e5c1c681af236e155c4778075113e227489d919906d60fe411c82ad00ca08c407d8e931c46390473981fb1efe0a0404c88830c9232440be842681f70fe44608009009201cc2ab8075113a4a548cc91b70d2a109c0e18e351c2239a404c80fb02fa060c518887c838700240248073012e254439d81c31c350dae768836b11fa3a0a480c98d1e4d23be8db8009003223bc22288e391c610fc77948ef9da2112c76281c3033d238e222844312ea3c1a459c069001122c622980fc914310e407e47ad80ea0fac477411ba22220ea07ec49f227d01ce04b82410f5a03f408d8411001201a412087ad01fa046c343841100120064402822b060201841298e4100e63b4434383930baa12dc79186df0d5224048d9411b84a6091474940fd8f5a046c12082951bee10441238de480e71eb41208253048a3b447208e93009e046434384110012388c00c8029013208a413d80fd116222cc45588a11e6e01cc2448439227d20161298eb08f5b090433d88050d3e1eb436f925f21891eb612087ad0822046c14a88e31242093c75c4921823609043d68411052a238c004806919d22bcc0308973096e2482674c24f1d492bce21c890492e7093c71c49218d32046c12087ad08220a5447189210052002402488c1245124861278e1491c7201434f82410e2d201635182410cf61eb42088009003208ac1cb838d072617549158061055a1b7c33587710ea1104601f84108f5b046c12086a30f5a379412187171bcd1eb61208e3f0d461c5e33d87168c9f1a14747844d0bb206c42e785c70baa06cc0228f39004a3a1403286951cd214e421a89212266193c96e84170d37127c23b464f8a1e14c42c587ef1d39108e02288e288231a1c1498228849b04cc00442358946472a0bac019006a002208dc05b044d03063f69152812f025c77b80c11c4e04dc0ba40c1812e3bdc060846b1bf611a478f8253012e3bdc060846b1bf6119c786811b1d2e06cc0d8914d0052114c76b804f08d23c7c34a843900ee22748cc843500ca39d208dc0971dee03042358dfb0052) (ReplayFast.packedGroup 6 0x11bc86786e922ed31ee2f883b10776232c4d690bf071a31ec41d815101520c34374839105394b7e4d786d125af1a7c42d52bd8fe620e270cc5ff1c314ade1cd85d7014d4aae28685daa547185c1ea888503064612950c2f307354a7e10e830ea52b172c0ed525581be4952948c2c117b949f601a8296a4f3016484a926f803a068a92fc2ad0d52496e02d823ea4ab0eec0de80cd1db60c2291ed289061d48e601b830ea3db0f948f652378a2620e2919c11103ed48c61f190c0a45b037c14b522b8f8a066419d4e478bfe391a914c5ed091620ea8f7c2cb21ee0c5c41791eea44f17ec96b522384ea0a62908cbcb06862e22906c2cd02860c22904c3a5107148163e8885aa40305e40e551ff8f2e22828fac5c725e2000a8f7c317106238226f2c3bb1bca0c228f6c7290e4e3b5a8f1c77f04360c3a6dbc4dd1b6d477639491cb8d5a39228dfc83f061946de05481baa36320fc18751af87460b0a8d6ce33138d468e885856ca30b428c0e54fd191423f440e550c9879e4322896d307225a398a8bbc0a922db20ec8a3d0e70719450627a91118b7e4b7a887c83104ea0e6a87bc3bb043e1dfc18550c9935a26e4862c7b51c653ae60728eb8a15302a48b05091a15620ea821c1b1059a430281ac5f107623fcc0dc4f318d8e1dfc4104f0d821a3c32485d2f512163cc2801c1652635400602d826891f723ec4dc4ff3a1ce23227e6c1c101ca4c427e0c78b06193eae0af816500493e4685592ec9eff307c1a28bca9e771d4c3fd4f35877a4772798c5ed0dfe38f2797c6df05313c9e1dd839105e60a5a791c16903f13c7e135839a9e33305c0c18b6e9e230e441c1830a9e1b042c0124eff859e1d4277dc30b061a010c1144ef788ce12aa63dc7530f0220e446485e918f53b861dd81690bfe0714149830e84fb1ef413e4edb859a009276bd0c1059e19aa590c3af0be22c847074eb98c06071275ac411062138fe3e78e3e9d6300fc1884ea19d1e0ab274ec3bd035a0b2c74e455b905a45c42ed86ab0e96156c3ed4e9d87ca20b43e787c91d3744741cd4e97858a0c8265dc3cd079632ea749c03f23d93a3e030823e9d070b3c1cd4e4b8776392a73fc041082d39e601181a29ceb1d2c3354e7380ae0932734c2710776000c86482969cc303d430d81cc9c9f164c95d4e4b85320bbe177839a9c9318a41f3885a9c8f05a40e242ff8776180c07281c505fe0a6a722c7290cd53906177829e9c7f1f243354e3d816e38ee26484909c7309d49274e358796434a719c91707d938c630b81cc9c570f340e64e278782039414e4e238e4e493a710c3c101ca436a70fc3df0735386e0c18617039538661dd816901ca071270ac6f72605384610d82689c1f17c49894e0b92b217c487393129c1308ec3354dfb843619aa6f2c391053d377e179829e9bbb1ee43e1866a9bb70b2c7c84dbf842609a2674c2710531148601e8520932f20944cb48bd8bfe22f2488c3a512212c46306931e95e70eb499f48af888622ba56cc25b246128c602291e291571e0445547bb8d121eea4e6c4c526651fc601587f0931b1874951482987764af217ec81305f9209e2c38fc089ff0ff427f4743904e1d0a36ec8290db923ae0fe88ea84df07f413748e9875a23a2450c61d114122161e98884871b0ec41c649738bd24ba2315c6810c5525ae82187e30fd61fa481a41fb8d0e07ea07dc2f701f503be34480ee92a3011c8d1494b808e47ba480c3d5214e42844804921a5ca45d484d49018c3a22840e5879711fb05e42b548ef8bc2136431a48e98bde4d02471d13f0a220a5a45ec4110d0e08ac459c167038922ae165816911d122861ea884a913f0ec42f888cd215606e495b88c8910b18548d847bb881e180c98e47b58c3a429c85081cb0636212a161c5ef05851eb630786328edb0eec0d680d9062e17140e246798c161794319464f9c42387c2ed417782ee072a321c38b06fe0a622abc099005e22f2291c611104a18d44cb89610e36429c8ec80f3039912be31984ada2ea212a237c3910702084c14c4461855a027c959442587760d8c109926325790fae1d2925c871b17c40dd436b808a148c96e432b8c5a07da161c0b503750a563dd925a849b0f9c7e641fb807e0a4c11641c3892e12942ed41bf8d063ea20cfc12b242105d630d912b039103ee0a2852c81df0114887409780b24542040c1b103660faa03ac6df00e71a9c3954003800601d40ba8295012e01cc92a8dea80e701d400180fb1bde02046ee80ef1be60a5403981b10b9e17540d98419095e010401280651bc615a429c82311a2d05d603a8003139a03ee0018075012e0a54020819e810301840018075052a06bc8e1800300ea04ac14a407580ea016c126407582ea025c03a80fb001101d603a817500e6025c0408a7b118203ee25491ca80eb01d444240ef81f603bc02e84630385063606e870e81f703bc00180fb08b611844e640ef800603bc14a818d026e190a0c6c0ef000606fc0c680031bee03be077805b0387499c00440ef88de0634001829508ce37dc6f58695087201cc04b81b1035a06cc6f78685008212a4012841701de0124030852904f60a4c6ee8ddf1bca12bc019836a831b11b404b867b0d460b0a07dc003012e144414a4003812e193c001818d01f6070c35184390cf60b0a0e1c67919e106363278f3880eb)) (q (ReplayFast.packedGroup 6 0x30da75cc3c11d7122ce2ff83c101be22caa34c06522414e2e0e281d5052d23761e9938a85cf23c417344c991ba1322a33c627243151961ee93f09aef1d7c6bb5463858e233aa30c043052d517e1d2883aa8bb1edc2838566a8b714240a783950bb520f61d5883ca8b300fc0e242eb91b223c417550138036404aa2bc0df038950f610a943ca8ab0f0c1cd545389025112a28d3d511b14f960a585daa17f4f9485f54458bf65114255544f852e1b7ca26c6870e1d233e1d488cf27c5512e3d185790ff551260528486a8271ef4a0954478f7e216aa22c3ff09e949ae2fd926aa8871d946e854418dd20a6a3a4c7490f1950fe10b870b05354f7e1d893dea87b038c14b543b8e9e142416b543987861c349e6864aa7df0f641da93eea86f1e749b35435858e0ba29cbc3cf272d50ce2858750a8632024a18431f858e0c7aa18c8110ea150bea0b884ca85b1c0c395431f867e0c7aa15c82f05aa0e6aa14c023003a03a295cc3412571509e85390a12259509600e91cca847185430c8dc0a843232c85092cb1809507e1cf9410a71718549c5541d8ef2192a9fdd0bf119205449fd541b87563852a0cd3e321ce25caa0bc3b1137e271c719d3d51c65132623d84c9097d233e0ac88cea82b0854071829a806b00d40744f1f9e3e4932a09c595243150461e7940f86960fb2a06c90d21424b1aa04c79d2811502e26a84b8a8130f4c1a082c725734ae445054078e8a1f5a902c3e1240950164df88a0a8071d643b1865ca80305643b282eaa7ff1a8433553ed8ea64fb29fec0f3269b0f7c9a653fb8ea64d729eac3b127a90c863cb8320a7f3054c0ab888ca7ef0b441cd53f584e2436c14c803f0d0208aa9f9c2d30ede248a9f8d0a721423f441c8912ca7df09c487289bf11b244b29f6c20105d14fae340829aa7d313d4002477d8efa1dbc72253e78d463a3a9f2c2e511914f8e1d485eb02b206e29f0c3cb07d943961d885f1119a42ac872512d87aa44b29efd31121ce385270dc3d11c354f763b08ff2a5b3197c3c650e5871a439441d52878be24a1c96c53db87a64b2a9ecc71b1d414f5e46681b8a7ab233485590bf27a70b8c46453d18cfa1e32467c8cf05d54f3e3be866aa79b0a7414c803f241d4f2e12382451ec54f2601f803d06114d9e9b3890ca76f0f3c9654e458e4e3912937d3b724de03aa9e3c19504993a760d683bf07c60b2c3d8878526623a743948e48a78b00640b753c3877e4da442253c19f663e6c0898f6aa77f03c49c753bd861a010c18553bb85722e829dcc1bd09d94ede00f801901d51ed61e987b511954ed630e83d503954ece1df87870bfa21129d8c3d50f69398e1ea8e62a75f4e3c01c8308a75b307c607858517d53dfe7bf8bdca42348445ee53ab885211da9d4c277019e3ef29d3c0eb03894e96340867d061d4e8e1e7861907da234c8ad53a18cd219943ed539f8d061c429cec1652737088c18753998d5a1f6a9cbd1ad10994e56312885aa7270ef4723816909d94a4e98383d50c3a4a4a9c8c2ad00c2470a9c7c30926da08a29c6c6870e214e2e3d2884ea7131dfc3b88e088f6320c43d853878cca1c42981d0a1260620941e881ab214e4284731831d01e6493413582aca70b06540c78024a70701949be415b8572056a9c0c3d11cc10c761e9861d11420c740e54e83905e3a0a9bfc03d007e0c3a9bec7af0559452e2fd914aa6f74bb401a801f01cd39ce739808ca007180c1de9002a6f34a0c97681c4a6ef233498953758a0214cc2c98510a6e725242a253718a12176a79ac7871e6948ae1ef922aa6df1e0479a536b8f0217fc9b544eda6da13b41844fd18c3a0f5485390a11fa14db6184868b0619387e1658e1e9bf705a479a830f059e37ea9b5c16926b94da618586871df54d9e85088a0a6cb086c185536387d207e29b0c16306194d762ca90aca6b7015c04553598c4e076a9aac7bf06754d4685e88c882b7056c5d0534d8c4e06640ed534b8d5a1f5a9a4c89713893fce7f98e0ea00303348008024a5af1a7496b5345a1a20fb2996c4fb02ef185c0bb415b8582056a3fcc7f90a261ff295fc3e510f149a630c9268833f0e4417a829882b72f740ad83bb265a0d7c10983d904e24afc8678299059e1c24386883f061e067c9a0cfa905594cfe41583bb1c960a642e3830110894cce20b929d00820a5a996c2bf17114c7e1dd821d245949f61dd821d24f94c769418037004205ba891c05b22454c461d882c2a6071c6c9835291876242fa0adc2c102b62f7292ac5070f6e1dc477f415b87de056a8c2c80f10e131ee724880b10f526a61ea861d230a4c1a0add29107ee09c4088815b1352084c867823124aa07ca4d4c15b022231ec0f981ad13520c5c97bc82d10e126a6088815b03e631ec4d4865f0cca1aa411e91d923860eec86d81ad10e21c3c4168eb91e4e43024d4c1ad04e20eec7508871105a47b4331821f05320a5c0df89a8a2ef20146fb82511bcd31ee0ad886518462dbc8598c0482b730840ef815b22ee2d4a0adcc7b10e206bc41691dd062e056c7478065049931ee0ef81af184221948f78c7aa5e30f4c97b4c7b9796308c1e98b53180a4bdc63d4e7380b239ca8b6c3b10be245b2976c0350115393e3ed88531c9d4ba66f482511bf145de10983bb076245dc41483090ea6054446490e7217d45de2f883b10722) (ReplayFast.packedGroup 6 0xc9c21c9565103e1b5a778cef11be210ec6fa4ef1887e110c778481f864e559432083870b8a0e542e987810a66207c1864327a3560244ab48df91daa110c21f955d064e3bd28d5d56901223b7c8d58ded08820c9c6fa51abaad2024476f8445089a0c9c7674edfa35637c42228ec8826b04d414e409180b602424c9c7351dbd0c9eab2832712a1024621c809092ef3b3c785843d2a9522c64bb9565116225424c7c98f132625bc4568011018955a634694f48123559404849778d0225da77cc7371df153d6418882f29e9559e39d8df8aa0b023c2949504aacb08ccaa655638e663aeaab0c82f105a1ab419c87deaaa720bc41686ad0fa94ffe39b8ed8864f011c1cc8387064d383639a8f248fbb0fdc3ee4327864e25d414e48b1aa9a1a9c79288b11c4a0a4caa948b1aa9a1a9c7928399070e02a414e88b10e6a3bd24bbc831105e4ffa337c66f12ed00a6014802b1c19557ea82808e8a4f149c3c5555d9e1611146fa555b905620b43228870a5ef20ac97b5559905620b443947e98fd21fd476155578e663bf2aaac07b0539554e3978f20aaa320b4395554f8fd61fa4757554d906220bc346866aaa973c3c2aa8ef08a1b198c286554985063e3aaa3c4d90dee046a4f1c2f313c555163d6918127c1550e1d786f9023547b641691eca93318442f1947ca5db184408d5197876a43928c4c3dd293126461a293e08ca309649764245850609148cb458ba31214e4328858b0ed626444a648e591ca495aaa0c481095546b68d692eaaa7f1c8c604553d87a612b630784ac9617137c2728b0aa78b00849e2553b96b62e0c53d90b3171d54e606e829aaa6f17e40e250ad8be616448564e4187760e4472055358be218bc88288c8961f1a143878831161d54ce90487e707d954c62c1875f0bda13ec30592fd12c624f428a552f8ef653baa96c5e514ed54ae8ba8636aa531c0492755278e0e1e0c422552587aa4b1aa91c39f281d5486305857d0c65547e2cc81f2a5df25cc3b492eeaa3b0ea40dc48af805a22baa11c60f2845477e40091de9c4709e471148ab877a22aaa19c2d52865546e1cb80030dd20e1414e5519805a0012291c3d50a454b6e1d292da8237178c08d5517877a3eac76d8310a68b0e8c9a2542b836250aa967c60f259e18ca5bfcbf10af630722c0cb850b022dfaa8ad15916e920562c38814aa273fe41845511875e20e2a87c3ad037554363078611194142461d29090a68b4d140dd54d98cfe5362a85d1591971542630786110c16337aa83c689082d5416293830c9577183c3088abaa34318448d05503a1ce4bd2a80c06523c9427e44f838d0722427aa7fc2cf0eee1d428cfc3cd233d53f608c8115023a3d12a7dc9630c6953e60778f109e8304940918f40a9ef007c00c80e6a93b527431a54f58d5e19aaa79c1cd023a18d27c2cc270b0e2fc27a6d4f31e9a047c7c24e7f895239faa6ad4d515095226a4494f5024a3d32a7ad4891f6553ce08a81191e8d53c62e885c30a6553be1df8844895b12b431a52cfa59e2582a76c6332212151aa75c60f25d553a6011801d01d5539e1678922a9cb051c0b754e38c0a2112a70c5a108ed537e1e78996a9bb0e441658ea0a9b700741668163271d391e1de8e46a4c703a410e9263279152cea598a849f5b14147d654ab859e52aa70fc1af1c3d4ba6974824f04a63acaa6cc0410829535e1d181baa3b74dfc8ed54d58af62a32a3cc3bd1f563b6ca3c4b198bc2177c58c54d385060a047cf54d1a27e103c8be8689061d533ea67824f04a23dcaa67cf6104a640caa66c67d0d020c2aa65c5df265d532633f8414a98f178c2ef8d9ca3ab01141874325a3aa0c92a62c8d325d5530e5ec857517b553066098575183531b62f285e10bbe31b2622c5e50bbe31120cfc3bb033d52fe2f0932ea97b4cbc54d54bb877e4cc442244af8c1e12baa5cc811061d4aae16692aaa96f204c18852ab872a0b3c95554b5877a3b6c7d5830ca967161c54854b181ae00927d6c2cd1f594c563089315039152be3c4830aa95b178c2f285e118e552ae3bb8922963b178c2f08b1c9d0f3a1c54853618eee4d8263fc5e30bca177c63f54a986fe216aa53c8cd0375529646688e8a947411482f84451ed552861f0885aa93f1a142074e7f8d0a39faa4ed11b0395526e30893150395526671f885aa927160c5a742f9a92615f42c18c0c85df0be417750c3905a0b2c86154978c1618caa4acb7b17160d145be5493983215d4608549187220e0c188548f8c5a07e2664c5e30bc23322a46c3bd035a522e76d839aa913046408e8f6aa90f199c32f878aa90b2dc42c18b6aa9070fac1d290d2a903160c5c2547f8c220f34a3ec635223607326d9c5e30bc2177c6d9547b81b207daa3cc1c5004a17040a7547797b2160c5ef5475974615f45cf53178c220f3498b52338c5a48ca413c827183215ec5f65473861a1d147e0d36d1f8151c64998636a8db2a441a28a80a79f182c2a24e79803e39e2896d0a1214e09c41ee912c8edf1dbc9e75441835e51b40ed4b1787622334855838d162e02a4a2048cf8eca233aa21d0df10753c6678c8bca9aff1a2c3c64d779aee510c6bf4d778ec235da8cbc07711ca465aa36c3330735478e1b191e2a45b08549164333866651b2a37c01b0032043a73ace750bb551b60a4946b8e9a0b5a61bc1a90356))))) (q (q (q (ReplayFast.packedGroup 6 0xa0477c40c1a24a3b540608df91daa110c78588110a4d03060148e951d6620c4417838710560e547fc86890612397c335878d0f260b7c35687e11022143c79680c11e153be671285111e4138a604680370389207e40f8e288a4f20bc41586890a4d19c601486730ce23a7a714d5b12b6e38a477c873b1c5356dc91a8ef49c2700a47148e131d3138a614182811c5156dead98831105656d63428710ab6700a41cc8387052e1444aba4e13850e384aad8c82b105a206c1fb8872ab5f00dc8ca509989a64262897c29d0532027c89755ad87ba0b2c18b90430366546c9e495ab847200929cac3db272952c61c883830611473e023895104ce473a4dec0cb2961034e06989bc818f031c0b64f5d9eba3d8c21e8f5eab532df45c5834b16f1569ea618bdcab4b1a1c7d451f9803a47e2ad1c151212d5686408864aab3f245cacec3a3132146062f287ad2302565aacdc4e50c6d566608483e3222d42261f19088ab2f0e8c6fe559586e206eaac9c5e50c6956461638324ab1b0f5cac6558f81b20a5a8e2c60f238956361ab9248ab170fdc1345377a6ee258a97ed15922ea4bf2ac4c9190afa4ac2838d0710e6641a2ac3c96321561f72ac2c891107555d61cc9574ab0700a414b558182124d32abfc60f109155f61e98996aaf708ac14c5443a8864c1aabcc12b001155de3878ce8a94f529c4b1557580520a62ab9c3ad050e06eaab8c02907320e1c14c4af38df62bcaab7c3a51c2955b608481f8aad721940fb556987a24cb60c1932caaa30f04aa84b0b89b22c2aab3c6311262259aab2c3cd2ac746041f6555fa94a258aaabc4c50c6909561238254aaab22544b38630a5034a044b1555181b2436aaa7c5eb219b1d9486652cda7c64b3428c4491898e1242aa5c0db1c8d42f685e9352aa6b180c06d81c4aa330364867540d879e5032a82c3c50389540e114830ea68f0ecc9a3549d877e0c329aac2cb07c24d52a06c39f281a50427f4c5431fd151c62378828a1a343440dc534785960d5c186528fa20e18da921c3cf095d47ae4b190ab12e5471626d8634a37b45d43174f9f89ba3e7a8d5c1370011463e30f8566a307187c2b44fa185023e82889d471136d439e8aa8516a1a718942ed50b58c220f44a4e50338c7a176a6facdf525213c96a8188e89e3b07f40ff88869dfb17c49688e589d7f262439e4ebb81ea398a706c0b52225381e3af95349bfb0f3c1f64df5a1ce39626f4c75302a240d26f0c6e90cef02a48b642458cee09126d3c0052a32495a1f8c13902660fc47cd4da18dbe1b8c1564adb8cbe19943894ac98d3e201c367481780b64a3a026c04d005a205a3eec3af0df2178c41d46a590021a0c41f91ea8d0300ec85a4327850200c4245820d231e3cda180d13f01ba254209ac247026909561219028826b090c81941218d56485a07ec04700523ce49a34029905e20c43468121005203f477a91b32aad03f6351954c812318b443b402980521f8432392f6805303f404884530051024624f8dfc805304d4193830100525594320868103aa55344a8809107320e1c12a91ab253919be0ad8ac8866f1f042b3425585b2143c3c08b8b04aa37846f680c10d5a381a193d54d0d1a0c9ca7a86a31da90c9eab2895107320e1c56d830100525594320868103aa553416c80910a1e03f42348e5f01821ab47964301aaca190434083012a9a04d419386a31d6504d6ab2895108d6155409a4327aaca190434083010d1a0c9ca7a8ea6864f559434081d50c820c047298de9005600a43468091106220bc027866f1d860cdc8a989250a1e229c94e8077093e0c9c8d9872d1d7519beab286810c820c04352954c8053191c34095650c8200a43c092f680531f74ab286410d020c0475781d5105e0e1c4158395011e4a747e0846b08d2114c250849f0fc237d47858ecf1e1e00a412a866e8d0355944a887dd1b421a3434085c50ba614cc94e84a1093e552a6d0d56512a20e641c38da115b74a742508ada9b431f74aa695650c820b64048850f01fa11ac23484531b4237a47598eaf1d7e3a9c3f78671009e22c476186a58d4a558a6d0d54d0d5a03f4229846908d6559432087dd22be36843f492e9171536862e685d30ace3ca47858ed51e5a1fcc29b8c1881fb55941c3868d12a20e6407e95548fbb55943208387072a1f746d084672a0936866d381211b423bd26d3c7dd2aca19041c3839508da46f4aaf4da18242553439986a91df91fa6aa787e91e39264e1d890d31cb1048639d812091631cfc92191c50ed5048609088b108e21a34418882f23663832458c1212aca1046023918282430484aa6873b11623b5434e899282431064261954d2aca19043468831105e17142e986a3236636842088477011e048497483012aa110466d0954d106220bc34691b30d461f7497481218e761ce4ab28f211e4a10440908e249b43553435195668fbb19143ee4d879b42369c6c392a3198955463408532aa970e641c3829ca89b20c434e9550a46b1ce47904ef1906220b4354872a9bfb20c4415944c91eb26fc86e40c18a6e23d406047dd903a1f7240fc82b105a0fdc32388768d03010c91a43279d6e09546fe413581260e641c38134812310e489f8439011e207c193956500861a0411480912ad210e41cc8387237a3bc407e91ab89420a72778cef11bda3b242248ece903f) (q (ReplayFast.packedGroup 6 0x1ce47764cf3835e33cc79f8e7d0b1719d42c54cf38a6e266469689a9193131067738ecb1d4a26647374253807a014c1ec904304e211841d986e90dbe000c74186852365090e121825304a2093c7ad425384863fd41298f548487090c9e545319a2634449f78c4080a70ecc1cc802900a655d414b8e7f07660e5401483090a620c2a029c3b3072a00a4184830b105e20ac029886f19e614c43c54cf3872a0ecc014818d8d120c2a029c3b3072a00a4184830b10620e64417882b105a0f640c68053055a34348d9418d831a0e541d9802906161d4c1848831105620b44389185273e1dfc3c08e131a7233cc0ef8165106220bc3358d39105a08f404592e919d62af467a90b3192134e6418882f041933ce0a8882b19e64c749744cf399e640d461d4d0f9e1a0ab20c6c3b3072a00a4185882b105a07bc0c6878110e106361ec83b303de07a4687839500520c2c4188399105e20ac3c5880f100234e4aba818d052d34e61ca8029061205441858831073220ac9cf8d391c264f24922813300a605bc924826900424df269cc75310562d0481a8ba49a1f0e54014830b105620b4686c77f10e1342e16595ad105e00a4aba81bf0615342600f801901d133de0c183410f460f4485c4ce59bfe072a51cc25924b5263e3868e26930709e4a94497f8f0e3b849d9497b8af6138431b49798c16155a28cc7650a3125de28481910ad525be01180212969246e3e687c70cd522be05490ce914b0f143028167263521fe30785df112225ca318c57509f618c48aa85188fd309c43f4481f84e2445c3f4d0db2b4a0a5a3c9c3a321a2565a3a2c8cd21564fea379ce2d0a651afe46690ab2522431c41c46958bd60564966428d851a0a441cd46918cca199c32f8e088d1f018c21846718dbe1a9c335466d96e603d460445c5a9320dc408d45578bbe18ca2aad2910aae0e32294c4fb0c16151a1c3c39510560e1c01483090f25117630f88a4886b1d1440087da88431f6c86187d4864f010473f84170d122112192c6e10142121a16fc4330cca121a125c98f0ed508de02e887e841714a48ae40c78bc6183cac24053807a1172000c00100a6556a060c4fb0bd24bba029cef100021914063881f018244943588399071e20ac41682ad00c20c9c97480530262042476f8d111a2634346848c950413178c490405381821ac440f8001224a2024408864507320e3c1568061064e4ba402980c70fc2487433880291dbe342435f8d0d158225ec269913b1d5637c46d38f00818f207c06086b100520e641c7823104d2031c19382ac818f20bc41882330cd620b487440538d261a4479e40018002030440f802904a2091c7404001a24a082c2aa80c10d62207c01488310bae20bc2e685c50ba61fa40008e850d2a031c10482370d5a19ac90b866d05ca47c40228979233210d42138e6b0092014c19c81431c6e3c3488f42378ba6175c01485cd0b8a3a140638831105e159c6d48d0b10421a24106c2330cd5082610580010ba6175c01485cd0b8a3a14063881f01821fa42aa86b1070e0e5410487970ace36a46b795131041082610580010ba6175c01485cd0b8a3a1406380c10d2a0fe440f87e90aaa20c44178387105620b41ca8ea30d5a260c33592170cda1a1418591f108423a6451c8d731aea35bc4bc86190ad21f140bc8d6719d20f4c69c83250de60b244b740c7805214d429b85391d4655847354001903e03043f48555005220c441783870b9a20b41ca85d30ce600043448ff90cd60c2434786ad0d7e159c4bd913b018e33dc6ba8d6f041e08dc0198d670f4a399a063c81f0aaa20bc41880010d1219ac7fc85d30b9a1ab42b3820b018e082429b82331a15082675382df1cad031e1048ec280030304339881f0fd2082c2aa86b1005220c441783870b9a20b41ca85d306160004342866b0d1e1ab435f8567104225e46d48d0f1b5635c48cc8615046e339421a8d890a6e0f4cac8400180520e541c3881f0616030433987e90416155435880c71d6e3b64799869523e20b844bd89791ae244ec8cc8821041e10d40008e77084e14d4ab040c780520e541c3881f0616030433987e9041615541258ce505ca1a548f8804512f625e44bf913b2332480c1068435018e385c736864f82864aba063c2e1115e38bc73d8e0300ca050c01280c70119092e0148395070e207c1858555050655d469c420b8aaa030440f80290bae17342e285d31d223abc339824b224a3b3c3f491f112f644ec48d8e5b1ff23c5c6fc9257041600c4327851105063c3a3f4c82f0b9a20b42e987e113061fa22aac0c10aaa44943588ecf2aba1cdc4bb4555889a110422391251bda3b242aa93fe9ca7437c4504e51922e390e19f93e09c4b20048f44df99d5e0b8478b4ce59dca0b8475340c1818219fc418882f0d4619aa473c80f27a10b9601482e51d023a7c1718e5085cb399417082e51ca51e3633f91908a4f1a8c130925a864f04bc942420980523a8c16f8e668183207c0148387072a030402d852704120c2493380291d2a0e641c38e25052e0a045c842098a4e0304014805b1d2a3acc121803700523a54046812f026604e47218e251dea0c9c01882811e42082447388ad1e6e122480d45279d6600a474a82e105be3ca47fc8e5e818300a474a8eb304860e1c1ca826901820c2c79482e100523a54ad98ce50506) (ReplayFast.packedGroup 6 0x410c024806f0726546c9e48309061a118410980812b5a215c02d806923be45dc11a807b03de037409b8065033e094c68a84c71a31094e5c084c51705067e7798ea91d8a37bc738844506a501ee037951b00a60f64821827107660e4c9e4846100920c34184821310ae020402d80692b5a477c11a917726da06b40d7825300f6218443388651c8a19bc3bb819f158e32646238d2b1a52348430884e50b06381a0cfc60b033e340c61f8abf1a0233fc272857d1c0d067e3d18acb193a346c69283d10aea2c4203dd1df0e3606b42e783930baa06bc1d9807b033e32846828d2d1c361e8c46c8d35113e21ac69b42538b9e17542b386451c99067e8ef85cf0baa06bc0cf8c930f3a1e9464e8c991022159a11ac0030e6e3caa0cfc71b0b9e17544d4930702f227142b888df033e395455f8ebb19f9067e5638ebb1a2d01ee6278c2b187e26a495181790ae2311a037c05307b2410c13883b321820c5c12980a900de08d484e846f033e087c01f84610e3647b403d80dd01ca0344325948b05e6108c2988609189e0afc55446098a6218242f1952d18f242cc61c4609aafa148c61845318bca14c430789970c6a15be1b894a68a6317942b789630a62465c6c7456f8c6a184455d909919a514c64b08963214e465c6718b3b27023732211c3d90e363c3403281db0c12108c2f2863512c623348cb81bb06e2265c6144423a22a2d14abe8b5885e713942688a8880f701bc03d820989a213645f9407b84e2014c18b825307b2430411a846f213a00fc179821f208611848f6871b00de01ec0f482092766105a180d15717150826a568209060230a45ba8bff07621844aa34301932e148c1e98b6084132d6459e8921169901ee1388053062e094c1ec90c1046a11bc84e803f05e6087c821846123da067c037807b038253bca9d820916d2302c60485e30a45082610482bf1529082615f8a93041229e2179c3d903c6077c03d423587b20ecc024825305260c3c1388e830d06014c037862d268208d48218422846b04ac149830f0d0620fc82186df046a1c3c78680e503e501be129804900de0bcc14991b085e70f64037825300a64304138909d033e4ecc10f803f0c96105a037c25307b2014c8608317208609c4298909d08de087c01f84610e3647b4037926110de201c40c830103d2078c06e92e300d201942b682f31bb236f46e38c890dee11ec2638efc85e73c644d48b6e80df09c4298909d043e094c02983d9208600fc23091ed076601bc179887106020374099813725c601a4a7093328603056c54742f384a609c484e803f07b2014c860846f062e0ecc0f781ed0c8a191c03d80d12916016c034847680f74734684937c80df09c4298909d043e094c02983d9208600fc23091ed0e3643041d9819f08de0c5c024807b227e023c18080e501a2522c02d8069154621bc0f38645215a01bc179866d0ade0afc64f456fa60e428c2b7466d959a2c4c59b8b15166115be3368e6285e7338c6e68d8f167603d4179406f80a60c5c1ec827104a6410c84e803f08c221bc0f390c1033e012485681a10c8a087c8f6871b08de02a42b78b23071a23544dc8e5915f62ce469a8dcb19c236ac07a806e9647313c6358c8d190a2c562bf94ce8adf079c1f4856f14ee256c98389c511be3aec5a6456fa7de465c1c689bf11aa26e4464856f21ba4f6c4b48cbc95f71ce48174aa382b62ccc57d8b3516462a8c4ccd3db232e26fa298c253095201241298293061e1a0c1ec805304e2410c38786df0847010423042f398522634951879d1ba9094e029831704e2433c1ec825326fa3a3c332826707660a5c343842305e61914860821d1db6410c7868103009214c40f948b189a2046a402d19712c5162e38688708adf2acc15f8c968a633ae40e286050e1d108e10e91e685e70f641d98271052e433c10e80532182094c76d831726fa040c80e805307b20ecc1388297043a410c867831704a64df478690c11db6040c17a82670d0e3a0c0248fa91d1e442c33286ad05e6108c23b85310846533c23b882101e622fc2b6858b00de40bc39a880480df15bc03782bf167115be15f8ab680df533c4c68e6311be2714983856f00de3d7412889991ea5162e6c3858b214a2d922c5c2bf16290bce430886705e61c3a298c423082620843868eb90a62162c4588735205d22c66998d35193a4fbc625458b8b1620148178b8a900b111c21d90568b1741eca51844b1ee9094e1d9827107b23a0c3f482528847191c27982f39d7207ca129c06123b10126138805307660f640248f272a360e6a024c05307b2410c13883b3037a00f42308253213a087c10982f3073606bc02480dd084626bc43781f288470f641388253213a0ecc02982f307360204034804901ba06bc0de8fa504e2094c84e83b307b2014c179839b0102012491d80dd00b6084c18391f5043e00f40de82d908ee10547268867084633c46f78df3088e37da211c50f00b6000c0d78531299e20140328e011bc6379c6f587f30b1501261ec827104a642741d9805305e60e6c040805b0092084c18381b32b5a087c01e904308c206f416c9263026e05bc03284228a6314c464a44238a1e442c00185cf0e36108c89f8477257610e493087e110ca201c62088b119e633d48a9824f1be533d61278e0491633ab475e8ec10cea22c2679c00319e6))) (q (ReplayFast.packedGroup 6 0x1bdc72c4eb58c3627ea757c6f71df9240675a89ff14163b0c503890113ea0fac75789fc87d70ff43af85e923520faa757c9f514163abc764c2c113913b1673089fa9d5f06ac1fe83fb03d6277c2f889fb0c364b6c37b8e6a9203187c7618a071d5e06ac4338a0f0c3a24ec4fe85011202232c0f781ed1392277c70793ef13d13b0e43789f510c6283c30e8ec187aa06ac76085f113be07ac75b4ec190460ff41fd890725b62714397884c9d6f27ec85989c89d6b3ad45058eb70be2277c0f589c91d7a3afe4318a0e9d7b42cc4fd4eb79046185c0d583fd07f6241c4e28863141e4b944fd4eb59d6a281a0bbc7a307a2060c0bb4eb58c2e06ac505893b13fa3ad42f68e6b87fe27e24a4ce6b1292549275ac1ab0c2e208c1fe83f907f623b4483890f128a26dc2a2879b141e219c4fa8eb3874a0f34a994eaf835615cc2d185970b3a27fc50389fd0c2e3abc505893b8bd224ea757c61707fa0fe475785452202270442f9525141d3abe3cd8eaa9d5b1d7c2f4851492770ff41fd88230ebe47cc49d4eab90be283a754c62725753a9e1d991ba8a37146c2d7851c9d4b06f4a3081729d470a2c1774e9f8eee19aa74ccf0d03b53a567238169077a4e4c14583089d23071c0da90fe9d17134c6044e858ea61ffa740d3b30f0e3ad23cac7952b5133ce3bc8d0b07fe33ca73ec2cb293939ee07a81c922364aa273bce5f1ce3441c1614e6f8bda4712736c3fb07fa23b2735c5af0b5a1e6c2a24e678762046a732c7010cd5375e1a283411755373e5dc833f17bd35de6bb8d7d1b9e1da46eb4e5f8bc2471272dc86103f1395e1fb80489cab14ec29b8fd49c9f19043c0808e9c7309dc0534e379d7e26d2191d3b70e4613441914e358f4a490a717c4e52645091e7ea8fd90a6e3f5a107c247228a083a208c259082138b634186e10cd5083e123820e9c2f0a341144e098c3e10da703c5e30b0e183426592b1123138163de8e489c071bdc4c94e018c2237e26ffc5e3213137e627295429be3178c95889729bdb4944a924deb8a0216442b54de787c632526f1c21719d11dbe3b78dd98bfe44649ae4dc78c0221126d5ce270dd2046a19ac335065e0e6a6c4c0510132402a68cc2d903f523961689308849301a44bb404d809a09244724d17a336109a169c7b905a60cea685c3c529c533ee209841509271274249851f0bb5312e00e8019034530fe0d892e32a3528b61e7860f285d207e40f81e507ba08e46d48253222e342c6c7822f171a2cfc5168b88945f18343058d16945b2e0c2f8909b12c6190458b481f87ba09c411c881f1b5236aca8d839b076a08bc5be8dc71b1e08bc6e68b8d07ba09c411c881f1b5236aca8d839b073a094c88b8d0b1b1e08bc5168a2f187e05e419d87bf171530fe1e68c4b1a32218c67d8c3f1a3534661e68cf91a3230fe30d8c3f19c9312e2f886111b1218e2517c3cd1896310c43187bf0c36312419d8cbd1b124802516c2391b52094c1178b3f07ba445c6858239103e1c6c1178dd5079a0c544d493071fa22714a0b88cb121a237c5168a2f071a4a44acb8e63013204fc017835100a23a2a6eac22f171d37361178b5a9b8f08bc6e38b5b07ba09c411c881f1b5236aca8d839b076a0e7412991171a16363c1178b8d1baa30f41e687e11b9a26e448b95a907d937366e68e589bab1d841a59353121e42ac41b8dcd8dd2372e320829a9b8f0f741388239103e36a46d5951b07360ed46dec22f16f936ae11c8da901ba02a41298d8f045e2e346d586f7170136ae8b68b3e84ab09540024da987ba20bc41691171b4f20c487491b2903f0f741c082d105a64b8c40f4d8f87ba09c411c882b0786363c97181b127ed363e1e1882b07ba09c4a8d9163103d342e1dd8d0a9b13236485390ab12c2361ea2f87390c6935d61ee839105a64d021c3c82f070d14a62ba8528851b00a41464d7382b2553a6b8c1af2461194602d865095b300a456c49778052479a2e7c5fd0b9d11762c8845c92df189c4bb464f803a25ba01ec03d0c9d35be1ad935489371804a93432589360c926b3c7051c7134e61d893fa9a6f393c3eb4d3581be4002699c1ad1f9934b61d490be9a530f049c54d25877a4ee2690ce7924dd34561c992aa9a270e24a6e431f873e0c7a688c35b23dd1196aa684649a1b0b3c9b042ef80520bba684c62522e2260c48d4d0585a61d42680c2b916ed33fe325870d01ca3ae40ea829a99eb4aa48ba952499e714445634cf1856e2dda65ec5e317193276ab1863299330f0c38692ac992b20aca2a4c8d87ca0e6a644c3c12b1d32162f7934498f3183c99042c387520b0a565c39f159531ae1df8e1e989f0e8c2f781b88cbb1d9c3ae865c988f15ec33c4acd8ea62b32620c30b1bd20c2261fd451039530c648b959698570cfc1d28e3510712cd61d2834b217a2462599d1052a412cc62f1920896474d441f64b158b06155a589d0ab26152bee2f18632959b05448564acb91a65042563c6052a092aee9b395969547184436fc3af2a8d19be1d786f909be046a336cff705023e5a304cfcf1f963fea2e7c77926b914c62ef9544888b1894a094423900e1b421a9c33f28c5094e1ee8271055a06b41e0839b05a20b4c3f48235819a037c012419f898e4ad203dc4df09a22c32037d4fd1e823d2c08f8f8280a711a427a404980a60f641d983e904e2) (q (ReplayFast.packedGroup 6 0x276c512c4cf1405276e4a489db13c21ef4724871b0bc607744eb87e78c1a13443f349db944a07744ed4a618c1a298277ac3f907f6183425c4ee787fa0fec772c1ab0c22247a770c5090322057c8074ed590ba283a75fc82b0a02070c8bf49298c6e24a44b249498c22252275bc3a5132129a649a863694af0fe41fd8a558c1a12ea2f3c4cf14aa29a42f38a5694ab177c2f08a54820304140808024929306ac1fd83fd1046178c476896315f5145e2678a0313be145c2f18a0b1292281c42e886b141e2b364fa899b942a27ea4a4c94903ba25244e488c78582231a4a4c4cf1406145c2ef89fd0bc227e42f18a0b078a0fe44f08949141e21844cd89ed02d2274ea9a81f69337133c50185170bc6282c1fc8949141e21844fa83cd06960e7c1f6891512664aa44a3c4d113f5231e0ef89f48a2f133c50183f907fa145c3cb88c6928b27840ee89c88a2f133c50183f907fa145c463d3cf22022594a4b4517899e280c30585171416231c507885d140e1e8c4f8885d140e21844fa84cf14063b2c566833d069627f44f682cb1e69231e2678a030c1620944a38a0710d627d476f89e103ba3b223f3c3f907f6555425c45178a2e27c42678a030c160ff41fc89d30a8e060c18d89e103be3b544fa45178a2e208c2678a030c160ff41fd8315128a3b8441184cf1406196400a800d07fa194c1fd81c7030e077c4638633123e27d44cd896306e63b543d590ab0fce20e24e9c4cf1d6e280a4a2c4cf1d7e280a28bc823099e280c30583fd07f2251c3d28a0713e23b944fe89d313da0ef41ad8ee702f214a44a2893d0a2e14540a8875325c13b9e16584cf14060cec1ef8edf13c13b962678a03128e281c30588ab13da3b944fa8ed5069208bc4f24edf87fa0fec76f4ee5899e280c411860b07fa0fec0ef8ee193c23b7e0d5891e9d970ff41fd86331d9625841ba837312113b562f183a51d9528562688a149667178c59989189d9f24ccacd4ecb87fa0fec64e837906f6247a247c3fb0bc2136c2474ec5856e28ca75fc3f907fa182ca764eb7a20225943194eaf878a18141938ac7008a03bc20b86851a153ab601d92dc9d573aac50e448faace123a755c1dd139d38361fe83f9279e44244bc4acd8bbe0f14302850f07fa155c4b1893d0a2e14540a88753038a296673f8d0a928f251c1bc8f16949b077c5124947904a0ff41fc83fb0c2a1e6c4a3493787fa3ab2267c937099e27d2510c4810cd5287e4fd90b3141d284694885f1202d24de77081e71d6e2782480d59d13e117ce96b86ce89af42ac4669291159a2322267c90113ee2884267893714b21f8450885010be6135c4fc85730c4606bc4fd8901143e283c00085db0906120420584092676246ca33493793f613343228a210fc20fe435c86471499133e4f089fb099e3b9c50f8a0f10be282c2f889369bd7187c6f54a598b0a27f249bc82303560ff41fd89370c364b6a510ca21140d28a63c3864a94433afc48089f713f6287e2668a149437481c4f649cb91b2272a49cc53b1141133e2678938943300042ed4a158c320fe41fd8ee4942717c476f476ba4421daa4e5c9cb13c124e61e68938942327fc2bf8a0693a70ff44b987692351272e75d89fa927303d452c44d789ae24e41e689cb13f5135e26b8eab07f63c2a26bc9d3120207ac26b49d39272071c2448a1292732854780893889af135c26e89d293970fe41fd84c70c323b14965493992020fec50f84d712723c2c5144939942a284451181eb1272272a50aca1513c1285e41283fd07f6285a50ace0d1429285e30c8ed4942b07944e44a13942627e450a8a19142e217c50d4a159416217c5108ecf1429293682f82fb208928864128a0e942b17bc0d583fd07f6241c48489c5125a3bd49838a0e942724045108ecb074a24041fd8a4d1426285470a86f709ae4b42526c9011d5e1bdc4118a4d14a624de0d583fd07f20fec30d84cd11da24dc39784b89d5f06ac1fe83fb25b6186c5278a5307f6135c77e4a2187f6287c5108a1109ae3aba75ec723272d240648081e51d793c2e1d285ed1e1524e649c885f145524e61e789389e3306643e894669c1b13747064eab9d56282a34ac7650d293c5e1fe83f90c2a1e6c9b992c69d7b27241608ebc9e1f0b2c9154939a59624e44f44f0b8dee4b4a780c1e113bd3be61a294829dbf0f3c1d28793159a2c8a75ec9f503ce240648089e093d318641fc83fb0e46502a480c90110be27a2706c3fb235e17bc7064a5987f20fec30d912b039927a6507890110da27d44fd8ebd1dce4b944e38917056e0fec39183f90c3a270c44a84b9120221a44368edf038e06d439c800303e220ac4f48a3504e2326452c49e9a83e56744f689e9062e27c276fcedf13f53bd61fd872f0e6a1232773c9df03d6272276fc61d07f20fec76f4ee59d8a4eda50bc61d07f20fec50b8edf898e4b94762c72325153b0644a84b89d6b0e949a949019d6a282c4808edf104606ac7608ee51dbe0f344318a071d8a3b62760ca0b141e3b0476f4ee591b239b42f889df03d63b22762c5f113be07ac76289c89dbf3b7c4fa8ee190ce283a76fc3d50c3a27d441181ab07fa0fec0f781ed13be27244fd85f1200e398275bc1ef1d6d3b661d2882303560ff41fd8909121a26b49a987f324113b5690f92ca9d9f186c30e8a669d9717c42f68a149d87) (ReplayFast.packedGroup 6 0x29ac2c1857514e62764537464d9046282a245c48b1046195a245c37303520fec1fe8a250bca184448389b70c9a122c3a988c90caf133c505464d944a184426781511396282a245c373099e266c2b9837303520fec1fe8a250bca184448389b7099e122c3748e590c9a296c1ff929b14a214042bd8a6e8c9b0dcc0d483fb07fa28942f28611120e26dc3748e591cda258c267864c89170dcc51285e50c220fec1fe81a90b7a23540dd80a90ae653c473689630c6a130c48389b7099e45842458e5914b61936aab8a6489170dcc51285e50c220fec1fe81a90b7a23540dd8e6d12c618d424589f884970dcc0d483fb07fa28942f28611120e26dc4648e6d12c618d42de88d50376122c0dc891711c2196c32c80070ca6193432b83cd0fce0fb476c824a941f133c512861105c60dcc2f281a907fa0fec53a88230762272c2de89071cda3b9c0a888d5136e258c2b981bb119220ec31a80a924521d4c0b886e9098629749138a6c94070b8c507493f85c6289449f8944899f071c1718373036a133c0fa89fd90c2283a4ebc9d71449266e1d88a0a85c728941b982e30bca06a450b89fa85c7266c1718a0311aa0dcc51285e507fa0fec41281a90c1e247c1b883d507a627844f8835d142227f43dd93e303321f1450d4a1186e628942f28a0311aa06ec05481b902a2266c171860f07fa0fec99c89630c6a130c41281a9123e15cc48389b710d6282c464883b24521d4c374922713f1266e1b98a250bca0ff41fd88250352183c48f933912c62514503858713ee0ffc4fd955713f10b8e4fa899b1449092e17195730495280e1b98a250bca06a41fe83fb104a183c2de49d583c627524f6c43722e627a6031824c93cb1f043db866a93bf0d5c02449cb86e606a41fe83fb142127261d181830c2e339249ac5071dfd231e1638341119d177672485010c520934515856a8a2f0f0406c81c486e70dcc51244b18c4e4cec0ed437386e6277a244c4d1118d0dce2448373096217744fe85df0c1e20940e381ab1cda272a258c373091227240f489f503ba0f3c307882513fa27842ef81ab1cda26fc46c8963109a398c31a84b113f50dce50783730a2e12244f28a0a8f7724d44fe462f878a18bc3dd8a59158d279642e894481c3033c070802493bb19f433d8d0a93b3299426888c70e3609f2244c5170912276476a8a0a93b3122428b8a0b10d62b32244c5171416281c1b9851713b21444244857313da27744f081df13ea0f3c56589e10c1e212c8ac879713e22914a3349dd93f64b9439184d11386225477a49d9940e275e2be89fe8913282c5078a070b0e15f44fb89ff10c214444fa89ed13b60e7c24489e10c224d4c48a893311de39aa244ca0f10c212224e7c40526752526786824c928b27f42c18a06927f219450749358aea27fa463d09b126a3bd228bc5170bc6208c1fe83fb035618444848961135a361c30888230bc606ac1fd83fd1212258446389c91bfe27ea463c1e913e91f9e30885e3079a53ca28bc9e103be12260ee8ec913e90dce4ef8373144a122428b85e3104a3b9c4e485dd918e278228bc5e3104a077477389e0891f17fc2808a228913145c4ff8373144a277c24481df13c207a44238a1f13ae1344a9592e48913282c1b98a250c1e277c247815113ea177449f87e70912285426f8a1c927f18dc4b090a1276e27ea317c0451ff24b7468545e79022342a2eec60f07f617744fc85e10c5e258c497848d0dd203bc68545dd93f2183c41285e109b63b7c4a2448f93be0f141b98a250c1e209456380a90bba123c51f9535139e139431b896121f627a452045dd93be28941b98847099e24fc2f388810bb9179e1e295351d722b1c30783fd0bce18cc4b1893d0952342c3a985151d8924fe4ef8eaf06e628944ef85110b9e24fc2f08a1514a524fe1b98a250c1e3b2c4ed8a068bcf177c2f3448f8bc2123c7738eaa8bcf27642f38eb9056a28ca3f3c3fd0bbe439c2ab4511944e4ecc2888e4686e7133c1b98a028bbb2b1c30293751a150dce3f38a0713ca177c4fe89e50bc227e44a4850113be27942ee87e70a2e0dcc505893f078a20ac0d684cf114a126c50786250bb6120c240891b146e27740fb89f501b6391c4ed89fb13da13441cf95650c6d277626789dd03ed28de312850107ce4cec72481db28ce28ae2b885930e3927760ee89e0927f21840ef8a2b03d22774272893f14cd279628b89df0fce0dcc50589df13ca21840ef8a2b03d22774773837b1622299a4f2c9e513e9289e30285010f0e05a4511c5930a6527964ef89e51d9618345138ecb0c1a18440ee8a2293cb0d141a789e5045e27c2513c2c113ad276e1a589ec9293145c4ff493f81ea29a452b437386e627fa49dc3cb19390dce5078a251292251451289db144e27842f18373123226dc49981df1bfe29021b9c37303be189441681ad146e290c2808e47148202a4306848f24d628fa49bc60d14810dce49b893f136649741b9893b0c1a077c5204a279492077c5134a458332278250eca5314be0ffc52749db87d220cc267887a8fcf277c28b84cf1daa283c4ed8a4b0fce219452347e79046178c3f38a451dce29323f3c8650bc6208c1fe83fb0fce3b9450e47e790ca1ef42f18e490e361f9c5204a4b90ca292a4edc9db14de29942678a7109a218dc4b090fb04fa1c6c77a49db8582)))) (q (q (ReplayFast.packedGroup 6 0xbe460b4a2b89ca28aa520c72324d128fe60c834b1769132607a861b1d761c8c2644a3d9ace19aa51dcd7922b235a251ace5f17ed081e13893cc840b081410389fa94670b44012418b831647dc00b4a2b89aa3702513c24d27524e12512c3e504e206b464a83c310564c7c23790431d061c247228d0e94471c24381866a943f25b41cf8e50943b0ae46534a1ba1d60b5a50bc2b91ab5285615f82b919d928461d293d526a51d36198874d2731283e4b1896d27aa30c2505d311220e39ba503c3a9037525c633189709407437c97249ff926642624fecd591aa2356c6a0860f25f92556308895493f7222c4ab49f9a50242624fbc5e30c6a441497a49f5919a427a4f8cd590f3a35024f6c6bb069a1ffa4aac60d199909be137895493c313946db428598362a34160828493b73aec60149d98c324e5a4ebc82f22c52756109909c939739048604007800e362232ec0070cb9155600385549337001ca014995800e4fe200bc007002d2236003888c90fb001c43e4013800e004a4aac00712a9255e00389569117001c4454883800e220a4a3c27327090a161428a8d17b607b45a889471c162e7a4a3c1ed16a2079c5b693ef10ce30724a2c6b90ff924fe6c693811b8924de2f48769107924a61f181da92231ba4a0a4285850a241e54682c117b524063748e2091c30b447864899a1322262461d003077a0d6c97082390c9e3eac78693a8850b0a1460b48ad8c1a300a142cc1b050a2a344568c03264a37fc4028b9e91770ffc2d494f088433a0c21048b787fe209a456c1df16a1226e1d59546913318d43078dc4850b0a140fb47e7a1ca258a3f1c2cb113d119e1ab8466850b305c3f18a8d18362db460e8285057e2e1a142c6110bc6219460c84e51bf218d45cf8963215624641428bb48fc72a343f18cd9216637023f1c89903e62a3413883d90fce1f8ca13896111351f8e138860f113613944b08963214242ac45683710756212c657804906c20d5c3f148ad9c2a36ac663489b8bc6183c27286349133305c3078a8d113237e45cf4899951a1f9e66e90b31b851f8e66d879d19710bb635d82ed069a22623ddd5012b191ed685091fe8f670eec10982cb18811cc63848e448293052432b465ba4ba441458a465982920cbc32bc0650345194e1b080488c9b399c2dec72f29bd1456268872329bd133e268954289132334855848889174414aab4489800e0ec42f892910376385409f802f24490c761ea88250356429c850831d2499119e1d982cb113e00421fec75310410fee1d2915b11a626421fcc5f1119626b4ab98e5887d709c44c7437592c223ba1b9d55f11dd0b8e0e381f2850b0d7c02441878bde0f5464287b529ad05c6003876100a2435481a89b7027e055c44b818b071a3ff4461401191b226fc45093b50f2e05e4ac64007800e00444eb80070ae6280c32d81711e322894008848b06e617944fd860d030e18d44b68917120227d20c3c947144905c651280070f76251200ac6ab13d900463dd8a06800f1eec24580071492196c50183e706e628942f283f907f6298c24484d1056e1c6c44d8a3501e6445a003c00706e628942f281a907fa0fec008864d123d00460038a030cb6122c1b98a250bca183449f8a6514820ec41f58a5f0fce28ec4c883450796243c48a8911268a42ac49986e9015218dc261922914a64584006c40908161204241891b146d001e51284cf001a001c1b98a250bca18cc7658963067a0d144ed88cd13e2568c73e400d8916289449b8373144a17940d483fd07f6247c0068373144a17941fe83fb0352247c24585bd147a280c1fc80111d9a11b42338ed31d8e1f8c3988ee910a23b72008c48b0b7a28f450187bb08aa114c17d8eef1e121cc43f18f1310a23c6a006c00709160fe478a8ee308aa16f451e4007891627d43a98373144a17941fe86570c66258c49e851507f606a448f8375119a06e40dd896d122e2594449892f12c2250c1bd817105c6196400a800d000e194c1fc959d281e057445b88bb050a265445681870a8e1ecc3fb8373144a1794008800707f60b0415b873b0e6e123406247e79406196c3e881990bba297a3ddca030cb623843dd89290f2e241c51287e713362174535499b8aea38323f3c7bb10ba29ba3ddc907144a1f9c1b988230f7524a632d8373144a17940d483fd07f6392442e892910460ec449f890912c226b431a873910751eee51285e503520ff41fd87bb123d24fe3f38a2492531c6c1b98a250bca12245324907920e21745054907920e0dcc1d88823144a17940d483fd07f627fc305891f121215ec4658961135a27dc1c68635245239aa483c65b11c30dcc51285e50f7a392438d848913f51f9e3058a608cb705c44f045bd944a0fe435c84df1252113a245c17113c2122c505882306e628942f281a913f6183473689632aae122c5058373076228942f281a907f60ff441189fb0c1a241c4db883b0dd2196c49f85bd11aa0e3405489cb02a215cc464875329e239b44b18635098645846ff89d48cb728941b985e507fa0fec2458a0b104606a448f8657944a133e30689fa89170b8c4fe417186e628942f284cf02e21934773424b8fa256320b8ca250c220dcc2f281a907fa0fec245865710460ec42de89071cda23544db8963119220ec0b8824b127e290a32bc48b141e133c51283730bca) (q (ReplayFast.packedGroup 6 0x29bc43c4a65819a2992537c6052a5e1c0c38489e524aa288c3bd882b035a2b1c0b28fab2382029c89c92750d42208252dc5e30bc22ff20fdc62d03ee29d40fd8eb901ca0f8c537814514b52b2e5e8833f177929d60fd8eb901ca18b40fb862711660584527888094e725cc60a4a718d821b1c3354a518f6e20045284a5b84e20f040d68a7091030f8c74c46758a0e15aa2f3c675091f183460541fb83f6024216fc3c1035a06440cb81d303a24cec19991c1019a4ada0fdca450c5a07dc24786051056189c0d685e70e06293424788190ae6166c585863712c624bc2f386e90c5a13cc1e08605103a220416f8a5b02e6071405481fb1a6a095453989cd1a3d296e31684f30782181444081f701be296c0e2806f03ae2962440c62d091e165443c448f8c5a07dc2478879078218140e280cd01be4cec31385cf14ea295c4408063125122062b6945d10021f04528448f8c5a21e4440862d03ee0f0424783e314b129d6302882b0c4e06b4011850912de176c40084870e06342a247d467091e45fa440c1bd1101294e302882b078206b464a829f05ae1c0c2839040910318b40fb8191032e220452b8a5b03a213cc03748818c5a07dc0e881d3032e06440cc86051056189c1e081ad0a0222cc2ed91c1192a510416b852d0ace199c6858a53110129ce1608d9694e3560c1cd4a6f84e23ae41e08ea48baf175c0484a6d803605ca16fc62d05be175c43b4a6ba67a359a534c40913c9293e0cb81d1267629268e08fbc8baf3ae40fb852b10f2192cad0880112de4572295c64b10563ae43018627035a1404459852b0bb6120c240933b2232461c2168ea885bf293c459862d03ee189c1e081ad05be06640c8819703a6074499d91c1019a029c2eb944107360b5c333862d0a0229242b38433046e114c0374a498b264654278c4f100dd220611b806e85bf18b40fb862705be24a2247c7090e06279216fc62d03ee075c5278881116617fc2808627078206b4138810d02163c3488c942b029e0e541688a490cc2199416f85951bb220042b542df835a17fc28083950bb644643eb87490ae2123c16f48818c5a07dc52785ff0a02189c0d6882b0bb6029424387031102342a527ca4f14cf177c2f08bf494cb037c99d4a4f8c5a07dc1f18271149e06640cb88bf14c6290c9be4a6383220f0499d8173019a07142e180a6949f291431681f707c629844b090a10c4e076c527801d01be09c41e081ad1d4a436c14b81c5051a170452e87c528d529762b892a50ad5290e1388a42949f18b40fb81d70c1e3c34527827114ba1e5c3e287c127b2212252ec5090c4e25bc9528570949f18b40fb8f0d0a12183c313822f149e298c892859b14ba15aa531c57114bb1e5c42583d3177d293e2848627149e53ac892879714b9298672f909917e5293e2b88a4f0ad1297e52c8ac69493189c0858a491e1929762cd896e94b7037c01b8ac694af05cc01280cd158d29465118d0a8ea3141c3a84a4f8ae61e5c9214a4d804629262849040948b18b443c4a1589a62852521c3c1245928ee1cf8e42946b309c2c18c149457301c2c18c0093b70b4464a40139d66004a33acdb318522ffc5de8c1509b6276a009d0a11142429c31c8b3128be3ad439f86752762004a50ac4db17e527f619f8bce93e3134c26d8d9293c3134c26d8dac93b747ac31a493f89b22c6a44cc7610ed23042413c62d040e07ca147c907050a21b460b8a8d040e241c1428861051e2d445cf84e52646183c60e428f920e0fdc024828510d62184436820707722a3460b8271051e08bca1c8b51183a2ed473b8bf6851f0a3c38690db015228ac5a885e5183a22644b08963214223345038a3a851f2d4460e8a3512c20a3c8508db922b2362a147c96112c6428446682c3147635ea145c021003205ca103c90703da2a34515890703da305c48383f705160a141dc8a8d051e342c50a8049040d0a3e48383ef050a21ac430828b104e2b1c52281ad077220ac5468a15019a1c2406f828f127e0e6c16892b31ae924fe072828f14ad0a2e48381ed151a305c2728a45120e0a144308a8d03da293460b83ef104e2b1c4ed8d0b127e278401f868b045a03941458a5e93c307b44308c17077227f44f0822f13e227144998637143b0ae4a3a49fd99d228724f0c3b919d124fe5468285120e29144138a4d03da218460b89db07ee0fbc0d693b3148618dc4b090a7214224fc1c890a116da306460e91591fa22f2249fc82b1d4e24fa4edc861158e54244ed89e112c2428450e822f13e127862548a4893b7218441f83ef03da2782413c1bd050a1814546882713b6294450a49db904e241c1fb8285151a342c50a83d9037a0ee41388049052e22f452c4827920e293452783d903da291454689fd045e305c51589db104e0ffc52e8277142f08c488c49db8c6e258485390a1127f296c4ed893e93e3285c15c89f111412786325827113c2297e1178a5d982e295ea848a4912c2428452d9427183927f61428907149a293c1ec81ed07722a3452b8a59045e28ac4fe8c1694b7337ca858cda94b306b41388ea5028a325252bc90703da29341fb8a4f151a056c024822f09ca27f615c89fc94a712542794a5184e234a2527c90710c20a12526c28510d6241a525cf9b022a3eca524ca350c6a17846dd4a47835a3eac7938273192929160ef89069487) (ReplayFast.packedGroup 6 0x50546e5452b994e2caa216ca9d27c62b92207caa915e2506459d436783624dc216fc5070e150336066948e843b29240688024825b04b454541c18c22183455940ef905a09c464640df879a548a066c62d03ee18b40e080df199a03bc066821d0a2221ea10ec7cd0f8e1f44459862d05be21ec61883690a56214451184f31a161e0c10e8d3708ae18b42798cb920c9087603d8ac920c903360e083e70c5a037c66681ad105a189428085ff0bb622cc07783c1146e177401180cd090605e40cc8e471292104c2c9927505f60da431684f3043a32e48ab421d960e2bb418f8afc81bf18b406f81f6841751b454140df8e62037c0e087bd0416166c52986250e3a15c42e885c10c5a13d441683c1035a087452642f18c1a067a105c7bd14c6272a06fc62d03ee082c0e08625105a06b431683e7032229940cb82f101be15642a78e4910f618142a9933d148e05cc00d83eb090d037e178819714ca06440e083e704160f040d6862d01be0d9c3e387cd22ba05948e084f1053e288c43d436794ca064421640df8322189441681ad0aba1594724887b0c0a176c99e83eb01be29b424342f194ca082c3168ac710f5082e31681f703820f040d683e7032229940cb82f106ce082c0b28a6e84170644105436783820bc440e88110b36066453281910c5a31042e188bf14ea4a7c75c83e7105a0f040d68949081d0bc60e087bd03220f9c312882d035a0d9c5278cfd22ba115c86082f705e22082527c1c11c92065c53281910c5a1634216c42d24ea011453a4367838218b462081910b8629940cc88bf14ea0f9c41681ad06ce2c2c860436783821ef472486250c5a31042e08567032e16340c885c314ca06641e088bf14ea0f9c41681ad1292115c1b349498cc60b5c8c64367878206b41b38a4f104103be0e0862d129203bc666c4450b2a1ef431285010ace019c0d6882d0bfe176c45983c110ba31040b09119238208d42418b0f053931061e08c4103892966308947c949b18940e285c122ca1c742b840ef8c5a07dc52681c112921ef431283c11c9203bc4e58a65032e16342b385c1038a074431684f514b1272e38e856c81df07044a487bd149a25bc72483e70c4a20b41e081ad14c629940cc8cfd01de3ae40e285c303a229d494e840708ae0d9c41089cb149f14b48c649cba4aa19c46f24367835a272c52183669397495433889ca81df07044a487bd0c4a29341f38a6319fa25bc41681ad149e03bc8ae8045245e208417890c0949f18b40e08949149a298c6668a650f7a25bc52781d1006e01ba67eca6512de0f042b392750b8207140e88a7502ca4572666ca650f7a25bc2798eb9149e400c8ae4a638f7a25bc31283c1195e15b42158235038a01144404a4d8c5a07dc31689490b36070427a8a4d03a2298c7398a430125298e532806e94b356bc0374a4d9292166c0e087bd0c5a29340fb871d9c921c741264a4d9292166c0e08a4d14a703940d34a4d8c4a1ef42b885d10b82166c41683c1035a18b40e284f5043b08748be472d9eda3dc43968f6e85ab0b5498449498c5a07dc0e0836b149a14ac0d6882d0c4a181428085db0a2222cc31684f3142a29642b98f1918620da44a48a651a660c94754922f20c9252629581ad105a189430285010bb6144445983c1158e3e4c0b08a5312923ec416f81130ace3d7c22c8e7294b307041b58a4d0a56285431684f3035a20b431286050a02176c2888a591a660c949028c3106d240b4397902a94b314ac0d6882d0c4a181428085db0a2222cc1e08ac714a64d3461883691f26409c7d88593022639cc7af4a5387ce18940e880a519be1774243920525fe443a526c62d03ee1cc60e083e706d61cc467686050c4a20b40d683eb149a09c452c824d269a298c532801b158e010c5294a59821a29646664ced8e064a346854a5987ce0f0452c47318c5a1cc40fb4cd9a3da1182398c1c106d6037e77086250e62037c53288808e630f040d683e704e23a0c4168d710c0a2b1c66c8b310e62392266fc6e5289133663e387cd144652ec598910e986333646188bbe99b330c466c4cdb8336064c0124cd9979a0d2c5d4436b8c5a21ea0e0c1c1152a0dac0e08cd90bc22a1a66cccd90382336a528c7c114a1337616b8667047d336e28a8a8899b307045414ccd846a2b1a663c3cf12c243144b64af5867e29fa137c35b1e1d027604e826e89172bd457c8ae315ee122c4b94aad956a25cc5564cb9a01a2a1a657c5c11fa5329e59b876915d91b9e373866a988329940fb4b2d965a2a2a618cdd71b9d2cc61c88dde8e171c2c382866a949329240124b2d8b062a422ebc5e30bbe2cb21b5c62d06d6175a216c1d103ed0dae316809103f70dac43c41c18c5a21e40e081fb0c5a21dc1b5c77b0c950a4e27a821d86d612aa0e9d32f19f9070631688790c5a07dc0fd8ee1043a033406f802503a606f40e0887724aa1deca9787090e06288c14989e5085a0c3c58dc81d0ad92c46408881d06192b36400880b061929be8e0829709e300a4950421d83f6074c31681f710ee3b843138ac702ca22020e9c62d10f218b40fb8a6503a207ec77083c1043a18b40fb81d30b3629940e88197251213c20e9c62d03f607dc0e981d114dd08760e285c314ea08745664b0b87224c7a566c297072252dca584a75832e4cec8e080a694df3b840cb8a6510ee))) (q (q (ReplayFast.packedGroup 6 0x481439483d904e20ed47268d9313ae07cc3858e269b63006c066882d07b209c41da862d07ee39340248cb51b6207cc71086031d7203946c68d351d4a0a5c2419119046222f26d8c0cd076a18b413883d9003618948ee8dab05564e546d6cea10db2298a6d5c3d904e20ed48ec8a5d03b6065c6ad937c8037033431283d904e20ed431688c101de006c6d3d20513ae0b4472285e71b2f364c0f982390469364e155934c9b13017c890401b819a0ed446080ef10c2189441683d904e218b41fb8049196a006c0f9852522ce0b5ca3586630cd24e543878d3321f914968ec8d331ab1006e06683b5118209c41ec83f7009232d40778a150c5a13cc430803503be006c6c4810d0216074429285930c0e363424386690dc21e0e16b942521f914961da88c104e20f640248cb501de2184312856b0f8e51ac00e91cd22861e0c4bb85249b1309c40ef83b507b2012465a80ef0c4a47646ac81db22f206446c6852d0c0e164c6658525a05e362200dc0cd03be09c41da88c107ee0124077862d0c4a00d400d912503a24cdca35801d239a238c87e401b819a21840ef8271076a23041ec83f7009232d431684f30c4a20b46ac912500362cec29286069183000c46081178dd2045a6c6c82d21a5362e2f085df1b6136265fd8b5527be30926c3cb3f171a494c5c24d83a9022e2a6bfc67b27d535ee214869f0ad904567d881151f251e0e7f687829af318949024d7588ee19fc4d740a1a53a53e201fc4e117c9006e31380a10bb6006c01f83252446121a6b4cfb102323d7a69bcf6d02323ed2694ca2310e1341628387d699fb00ec046805900ba4aea665c50106660bec2b340a18c4e02842ed4cc98f9619aa524c507149129760718a5c9677510465a856694c34d340f98235037a23960c988e494bb03440728cfc94931f2c6824245805a091245ac8bf14b9170e87e85c3053108ae1da82710ca60f640d78cb50c4e219445a88bf14ba15a43e08ea121d201d459d8299003a08aa320c62703e51606417870b2ae1051692c8566806b051406688650c5a21ac01a85950b36207440c86530c82024c2c0808f048522d69a680208c830ed42cd800107b209c4726839b0ca6547c117943b0c4e21948928c411aea064450d91d88143189c0ed8197011a12c4050806e806b0514316803503e50b7e13883b5258a43f2035c0292b1500d606683d90ca609c46648865076a189c694803503a201ac09380e31e1a14244b7942b11f21f04750870b21d255ea093c271076a43f42f3870513ca15b42b5842905bd01ae0668d29006a0fdc079814510d6332452483d904e221941da86cd0c8201ac0438f0d12de50ac3e0870b21fa02a41798127116a259c31a90990c1e302a320c6d904e209a41558233042a343c6b3942b0cd500d6694810b021a03341388145076a190401a829704b24072320cd29019a0514530864100824732320c65304e20ed4320829694c334a40668cc90c5a05144358a490ca62194366958b253a08bc66587971966183c53089612142437442583d3178932ce2478cb29a53189c0d780cd07b2194c43283b523b24d340ed86a9032243ac6b4872a999303341ec86531a5200040a283b50c5a3324329827110ca0ed47268d37066a00826bac1d103e534a60668145076a18b432983d9199234a26b4c2d70f6133261388e4d03e6189c0e891251991356e13891430fd23ef410a942b004935661ec8271076a43f42f38da10e1d34a61188271045e0d941ec8653000221ac1da8e4d03e634dc1cd8cb50c4e51040c882d70a5a159c3318669104244dc13089051a5255da6a8d0711a831cbc39b906a9a6f07cc1f793589a6b06c48584d2980de038c0688cfd83e60fbc2584ce38dc21c3a669c2131e22433a666d1350ad9332e0f981d128cd33262b4927b19690516066886b028916065bc8b85171e2e342c0887e80430f641da91d9004243ac87487b1236500861ec827126fa47640108a1a828b033432981448bcf0a743438296828b06b40668865076a179c0ef80e50c063ae41f783f704e243f414b8043051a4b0c0a28ea50b2a08bc02180fb21d6278a595c9d70e1518aea15870a8bcf03341ec8271165606b443283b507ee179c2ca85ff116618ac4eb8239197e47646d382528c57285407d871b0c5633241ea8a5b132d33263088cb398522ef444d8bfe8c5732cc6648c8e81f70f6413881ad076a4e4414b829d038a18ac14680fb25fe2082659cccb19c632cc669860d1135329e3078b748bcf285406688651b66179c2918ca6997f09c408791c300360a5c14e822f2585329e5ba860f194d32d62e9943b0735329e5b98b6711362d7a647c60f132e55f41b88cb52a8e32fa646c025046a029a620c571101215a259dc9e528d6443a595c1df019920f6878883c86a72f4460a835316b12c2e5eb90b316c51fde3fb831b0ffd2c1e01d8476954b52f45524aed861a4ef40784ae58c4a1c0c38491ed123645c254ec19d01e1298e4288a6294df14042b38067243129b61e783cb198116de2db8b1494cb1804a5d4a639ace246a529c60d08f6131425d4a4f9c8a3422526d2530b06444a524cc7f07fe52b2523c5010b2a23e24e5c59514d2519a3c1cd7f05351cc66c18dd327c6323a38ec2711bcd170e01f91cc8a572bac295455992c625b448b8a10881f103c597454f81c6) (ReplayFast.packedGroup 6 0x4cf42c9848717a609cc35c829d0dd21cf2296c6b908a114965d191591725122e0cb858c88273eac56342df90162c6a0dbc80b103a15aa093c11707b20ed413889d70a5903ee31282ab2409033665a8d8c8037033472b81270c5a03ec16f8871019a006c0db83d904e20ed472681f313ae263c3c142df8036189490280cd0c5a049c07d81b70a0220b40f9822f116634cc16f41b787b209c41da81af03be275c11588710a5a20ac38681b6845706643e885dc803703ec138862d0456006c2098871131e07ca209c01b0456049c066862d0bf6140472681f31b1a22cc75c80e50906285c16f401b819a006c1158cb90c5a049c2098a79150e25dc54a441390c218944168501076a39340f980ef0bfe14946c6916719be51ac9ca422b81f6049c28080cd076a18b40d786270456104c438858b0c9633a43b9868a882717ec0d7850107b209c41da91dd1b1a120c20985dd146e065ca1e88bf26f9104e13888511b5908ae0668627024e077c0d780fb0a020ed4316822b10e220ac2fe85db05a647640858db10b850b4e87591790fd108ae066827123ba006c65c862d024e03ec1ec822b05a63a8442885dd032e08fa169c593035e0ed407781df04e20b4c9ca946b003a50a42f3841285a7164c43091dd105a06bc1ec83b510a217740cb8191117e25246ac86cf24ce34a2115c4f304560fdc0ef91d9272a22fc2e186a51d520bec8178a9084570fdc0d783b501de13cc31388510bba332c8ab8a9081f7049c28080cd07b209c41da862d0b2a03ec47c82391c9a275c65f88c081f7049c2ca80cd10ca18b411582d30bf60f6413883b507ee39340f988b31d72039471380fb052e43ac4f1828c85a708ac0938595019a219400d81c1163a32e431a896110d60f64138862d07ee07cc2ff88b301f61c6c6478a948457189c0d781270a020334316822b0bf629ac6d58a69116908ae066801b03be54b4435886519722a046598a890e4655f208bc003022e546a093c0cd1cae0334138801b024e0b4c115886109161b64470c22f28711b66169862d03e6006c066812705a608ac430848b07b209c41da81ad13ae1e0a245cb2d04e2122c54a898f19722c64557422b80360b4c0e08127165a03341ec8271076a18b44388a890c4a134411581ad01de369c316812710e203341da801b165a0b4c0e08a891522134411581ad01de2bac312882d07b209c465a8d9701e6476442894690ae2442c010852485a7006c0938b2d019a0f6413883b50c5a06bc169886103be3254245934d13ae0b442968f0d287a50e2245d52d1552183c319896112c642844668af727b62b8c57c93e315350b4e59683b51512183426881df0457175c3198963119a04b454c90e515dd049e06683d904e2006c432886b0bae2a545448127155a426a093c01b019a2a244328a9507b218b4093835d2456066416981df04760e546c9812d012a13443918fc509e61c2c0dbc8e121f9049e31381af00360334432886b152a175c1ec8271076a18b465a81df025a122c6d588bf116a31043cb8809224a08ac09386d9015227946b3871b2afe26fc4e288cd126606dc84d8a9e8917183c2eb8cb9091618d4abe89630e4623345939291153d2abe2918aae955b25844b1942721562ab26cbc5d70c6e258c8558aad14b20dc41e8883915fd2bc6548932f150127d685589f495532ce45978af11552231c58046a18d42159a557cab7265e2aba58fc039163d2ab65568ab88917175c2458afe9b0f25ac83e4b1f806e52c493e4af7964a2c7c57b8a9f118e2ba24fad2c113e92c764358b1c95332a645538df115412bbea8e8aee91c744fc471829893bb27743674d29a27e562a68fd5711c95323ea138c8e9a37361c5c54d0592c2428486e4ced9afe1b3a530cd050ad91b466bd86d094bb2f1460391591815295e13a8f2e806b0f5c4eb402184e250f413886d904623914a15821c8037033413880350c5a006c010858b21fa55c47138a5711c3038c1ec8271076a393452e81f311c20e6a52bc021019a18b401a801b0b1643f407182711c4e0ed414c83d907ee393452e81f30092189c7868cb528561a2a0e9cd1b03a6347a345c27110e2192c30094390d1629ac10648c1876a47643f4823914c1008631680cd006a006c01088c104e20ed41ec89d710e21e0e3c18a1b8476288a3c1c0cd0c5a09c41da83d913ae14b44388c9505a243f46cb939084a708e4129452d83be4d342e1823b1a51008606683f700921e0c01091d922ce0f644608271272243f41da8297051a14b4a3782df04b601842f380350036285431681f310e213cc52b84130b2640bc6db49778bc2148a010c783019a0fdc02488c1003600d43168db30042459c50d40218c5a033401a801b0f0628540f983f70d5223040248271076a21c427990eb21d2008439590e11446290c1188ced053225dc209859322ae36de5b88c272166301a66ed0b317c91e0e06683b5118209c41ec83f7009232d400d80350c5a189c0ef878323b2042c6d983950b8636c44384215803a085466e45c384e20ed42e14db190821c0c8204783819a077c31383b5118209c41ec83f7009232d400d80350c5a36c466f8db3072a176c43890eb10821e0a6d9c3d904e232544384db1819a189c46083d907ee012400d81db0d52064450d83d9076a1ec4395401b819a18b4312801b1b62)) (q (ReplayFast.packedGroup 6 0x2e5437d8e6b177e0b1c59183d1216a05fc0bd8a59064202f638d873d17ae1ae4359847b097203dc4e68427017a2492190c32122e139ae70685e10412184431a896d122e1a9442e8e4b1ca30f3415b8ba32a462e42725cb95056636f2721c5e10c2218d44b6891712c6233413a8e4106e62e5415e8b772b3a08bc5c94e419682385e15b8b468d4b1784308863512c642ac35282b711822e92066c5e100260824308863512c624bc706862d1c2e217466a80cd03e9385e0098e0d0c5a21ec13e8727091a07d2706c2090c22385c43085e10c6a258c8558e0c9c2f2184308820903d2390c72b85e10c2218d44b188cd076a385c5e78b5717760f445038e4114b1390e2f082090c6a258c466896121f60ed46bc89df0e36385c5ab8c09177611ec25f8a071c8303cc0548d589c2f439444d8b429be309d45a38991168937965d28ba31d6e2e4a13acba311d22d52009c62d04ea07dc13a86110bc2004c5f184d911de51fc4b1896d01e62334855891711820adc6148ba71b1e09c45e88a3b177a37945ac80d9219e0af45c74de5a9ae376615e80a9219e2e3a009c2091be22584850827500264b946e990a125ca2e6a6e9c2b717ad36b619e94651725004e6f88961214222843cb93070e36429c73180f3276a05e44b6891704ea18b4138912d222e0e241bf8a450026374c6d680d919b2436c6f28a2309de10a42cd856c9b5b42849728dac9ba7141c8574dad97ae2d345e293b12b2d004e6f889612142178429a92e5002509d630885e104ea006c26c86351b5a258c54a8ba7125e1bec05b8dd89b5b09d400d86110bc218b431a896109e636b4435827500361784308863512c242849728a5d173608bc1598b829b5b428438a92e51966374c1fb902b27622f1213ac6111c2e23bc4b188cd1b5a184470b88ef12c642ac46684d90bc207a45ac8ec3185209d45e883d114b203cc8ec90eb23b21aa413883b507b21fa451180a9140e2ef499f804884eb20ac13883b507b2363c0838c3f073600d416882749c2f08246f8896112c642ac4668e1710d60f64a1382712142429c73193b5022207a445085e11c8223a45aa879d05662d141178b3e9c8322843cb817913ce14945a092e52b1a2e44503951d02ae054c0034e1787b2509c13886111c1b07a465acdd7196937c630885e11bcf082431a4de5a84e0a9c09d82590822166c6e74ddf8746331a009c3d514b2184431a8961214e4ed4028896d122e258c85584ad132e30240098bd69bb338ec6054dd78bc218d44fb8963294a2d5a6e9c3f728c9373e85393b502f2468a6e1c3dd2375370694193ae9a53178426c8d28891b0f0406c90db1b761c3a066c3c50c0a0f9441681ad04e2036486d821f019a1ba423c848c9b770f0413880d90bcd33661388c88995f21f444e416782ce0584572c103020e009252fc5e1137528ce37487371d0a342a2c9cfab2662164a472c8e50206041ca3c48e5a66a08c4a3c48b582f24c623b6c76d078a20ac1ee81ad01b20c5c52f476d87ba06b41388d8f192a22cc0818107146517fe1ee81ad078209c406c955113ae179c9a044638eda0c14644445ba14222843cb93070e36429c9da81791cc603cc1ee85ff28ca08e41179427266a0dbc1c18fab11ca034c0e285c10b7e32bc2b885ab08c6116c09d45ff87ba17fca13838304ee08e488c88b50389171e0798d8e88c30d6c9034275847609d210fc3c307ca09c48218ae50b8e000ca8d86e901aa42744228461043e1dd47224ae587ca09c45728267213a035410f8cd89b73258487d82f116d133561ee82711af221ec39483c31b1e041c61f80ef13ae0b4413a4c93a7b6324a65bccb7265e33524afc4d912bd36de82d89189b670d9c01248498c1e46f44244dad974e23a40f48b589b571794a56886118e9369e4308bfc9b2f139488987dc8cb70ebc32d4d9383d22d2a65cc4db19711b662f086d89a8f077c5b94d419746160c5ce4d29994e18d20a0c14116e5343e97a8b9a99cb2dcc97a8b5c99bf428452e4ccb96e2161c5b24cc38b1a159a65fc78902d64e6a65acb411d862e92659c6f70df62e9213ad2e314460a7414d8275238208843354c8f98c223a46a34c8da6623bfa620cb4d11d22e6a598cba7264a302a40ac81517da160c5f34b27a382323210ac01904292c8e6eb8bbe93c306c4a2d493f93c224fa4e4c3d113912c761df8e8096371a1c70b4b198bc2555a2e2c4e50b8918c6305863095ef0fdc1214aef8e72350203dc4e500f513c650a8cb8860b0c142784aeb87762cc24bcc57512f1133e30684ce8f2b0fa43ca43d787223a52026c3d71d4d00b6016804c865f0cbca344a6d879a29b2571c01b051d2abe22c91b884933ce4124405f80be48523a2c3b10e892ab61d18b228b8b18442e246318bbe18c2554c3cd19c92a7e1f18d0e95330eecad64a1782a24e3a4fad59d1679278e2f183a5193925262f283a319392496446892491831bdca2f48b591ca034a447c13f000d1e0e5f0889b17551bfe1dd8b170dfe27d23aac60d0c22330a37fc21306d91b664fb92f50dfe16e480f46a597aa2f844fb8b948d170eec4fa45ddab3e25b2064c3e701aa032409584b08b27086c1884141904606a423d860d0bc22934aab896112c6242446690ab071a4a4448c88c9017605040ae8755111e13fa2c5c501035e36343138e490ace) (ReplayFast.packedGroup 6 0x271446e4a75a70a220252fc2391f552946a3d8e46943f0524126494785324fb4422490b87ce06bc416904302120c5c32b824c904f004c413410185961e1c188816b02c64e14080824c91ef0eec13895831ae11de645781ba8d63251c6ed45dd91263cea2dac0f304a516ceac691f900ca47949c7453d98ca0de6412847b0e46437496584b90a7a0de447643f980fe04ea191c60b0c1a3712009c01312162f5452f832307ca1894416801312162f5410483f90b5a16cc2da85e50bbe296c5a58bf503ba21741e281ad0a222d9c5fd8baf079a0e7c1a595231552243448a817911ee24cc31b857324321e5c3e88bc3058e3a5c78f43f986460824009890b17aa0fe45a581ad03ba2d9c308947f0c6a03cc4b68917056e2e646dd85ff25ce2f0c8f68a3b175d0fe6009890b17aa0fe422dc2b717310fe6009832307f221745fd890b17aa18b466a8bf31786177484d43f980260c8c4858bd517fa2fcc84d84cf12c625b45cc88cd122e43941dd8baf27c628ec5088bf5178608ac5b3432380260c8c00d8b99150e242c15a8bd48647004c5ff83f90c1e242c5ea8a1f0bca177c5a58bf5078a14445d7839f08b61de48bf859517e61ba439182b706464e5c5cc86b1067a2944410445b80260fe450f85e51696177c5fa8511175e07745b3890b17aa18b45fd941f121a428422d91591785287e009890b143e2f521fcc01312162f5452d8a1e84ff0fe41d290c9063a09fc72c4a5f80362a1c15a8b98943f14545f947c5845e2e02230c7c507ba06b41de835b0d220b2c92a846104721ec4335819327124db49ce8025061609dc18249758e4626a2492c6b92051242e009890b17fe249400d8b9910c22ff42678bf2924b08240f48013124a2e6448581e316ce18445ff95431b4d2496009890b1b562d2c0f18b670c222ffc1da82090c6a258c8728da69217004c307890b00362a1c5cc84e526462d2c0ef8b6721662fca485c0131b26078c2f2801316ce1b664908bf282e343544d690a7276a05c4731458b9626258a10ad3770c6d02f65cc8a8726462d2a009c0bd1972242c15b8215121602f400985e10b16183458c8963125e1b640ef8a830df638f236cc60d0c5a396c6eb458b842a242c05e862d00262a245eb80b70db230240ef8e5a842b242c05e85e1124a085428a858a924b242c05e8013124a183458c8963119a25d40ef82b9150525d647482b914ed249600d8bd703be287a485c0bd0036004c2f08a7d1736426c306896112c6428487d90ab12162e9c49281df05822e52492c62d1cb632d2485c72327b60bc49fe8b928f072a0c4858be08b170ad454a4215856a2a2205ec20900260f8c0849359032e06440bc81dd03c64d3405e82150b16183458c896312da23348558917196a217413a87830fd60e8449247eb968256745c94783968e2bcc5ca458b97ae101e15b8b9a842b004c1f18109269a078c0ee935902f206440cb80bd0c5a09c406492e726fa477438d90cf0b161e0c306847b1632258487d84b908320854203813b010628e40448e890535101e3de83e302124d6497380c90322189c277859b24ea517453a84071c89085620c827101920f8c0849359032e4d349be90cf23ba20b431381e3035e21ec1e18c95052e436c59d8a39042a25d409d4783978a0c7c5d8458b84e2004c1f18109269a078c0ee935902f206440cb80bd01924df486792e70e362d1c5eb8bab0c1a11ec58c878312c2258c4b3885d078643ec466898917be214486d84b927c6210420c858b17b102f62f080bd0fd6287c28a8b5915e62e9a50fc5e1181631e4620492591d237c23f5c271222e4b8c9be871b219e537c5de831f17a102f62f08be3177e2d1c5eb80bd2afa2c6438d8963222e23344748b948d4b06bc9a6814185420132066c21904d102f6306860f1b35004e00980bd16c6033400d8a79056a2d72066c013019a02f45b1814110ba2da45b9860d06430e94aa34141819a004c05e8b6306d6050410fc2b716b905064168b630c5a087c66a8b6916be2d843068a1f1631033600980bd16c62dd42f0851516d102f600980bd019a006c53c8b5d028202dc26c86d8828321845b940cd817a218400980bd10ca07a459e8b6909b22dc429a8140817b02f4009801b16ba0ae453c40bd80262dd405e832100262d74009860f06e60332190c86b16ea2dc46948961214245645b08d8f01e636e43918b68819b07a459e40bd802602f45ba860f16e6178431a89f712c62d740f483b521ca2cf205ec4c516d1004e05e862d03ee02f400988610bc21364308863512ce262400d862d0e2a32cc066832113ee164e15c8a928643184431a8961214e006c53e8b9327022e6a066c8650fa235e4007871b09e61cf41fb822f20561fac1288b8a817b004c7068209019a1a9442e8e430642249442e8e430c0a1784308863512c624bc05e947f01e6164c393872929761ba415b8a5f1735164e302885d07ca18948b882ad0b261f341c8827906da4cc49e140bd90ba390c2f086110c6a259c4c48963125e258487d853513e62f7c5df8b9507a242d40bf817b0df60acc52c8b7d01e602f42c9c3c507ca18948b882ad266a1f1c3e6839104f208c42c9866a924b0f140d68d790546430a190c2091c1a1a9442e85e10c2218d44b6891712ce26244b1892f12c223dc87d86250a6a39444f98bdf1756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62e13f861717f230840c58ba11e4a2d4c0f482b9151d062e30b8c2117f209fc0c586b3151e056c5db941b135a17b461181df07de2dbc13894268bdb185c5fc86b3151e308437b815b176e506c4da89310bda1bfc0548e3b18091bfe30b818b04fe2fe43598a8f1842056c5db941b10ca307c15f8b89136623cc0d683b518421d841d580ef22860b1410082e9068208bc5e546b3831607a413f418b8c2e2d4c30b827f18422fe49ef8a8f03c62dbc1fb8ec3136e225c94889ad21f6429c37b916d017602bc05481a9104617b45008d59009230140798bb708f6131c30d81c90976054c48481cd00aa14fc1e8818a8c2f09fc30b86b310fa2e6437c81ef150e2c8437f487d84fe185c359871503de07b437b80ed0ef245b43238f9f14ed20364f3811103ca2d749da8e6325ca223a3bcc779016e02d45a0477994ee02fc53e46b38c2e1acc3bc81e716cd1de64338bff27de1bfe0f68b4a8dc7079c5ba46b38c2e07bc35983e903ce256c9ef8a788d6709c41ec86170d664fbca1389ad283607b472b8b428d6707bc30b8867152a4f7c0f68b588c2f219c6148bfd03de2a4c0f38b7309923022213c8d1126238ec5eb427f84fe185c5f08c2114da2f8463c8d2917c2109c33bc2b71749109e5f08c7903d62d5c1d18bcf079628245fe8c0908f6131c30d8863184a0d14ace8c8513922aa44868913015202ec057817b02fe429c87d898910fa220c0e6889d123a03cc973871b0972109c39e86e9057a203414d8267171a096412d83691ec5109e35986b9084d185e496861717f21b8c4dc89170cee0af41178b888cef1bdc1d28bcb27c228ec16082b724222edc5478ba104260eec1388cd9052e19dc5a94617925a09fc4168a030c2e1bfc4318bfb1b72116c0f58b4b0be22cd43bc8bae8aab04fc2aa47798776439454c890f067a3ad237fcdb908b607ac5a585f117860e944318bfb13222cd437f890e8c2f09fc4968a030ef2185c6e64de58ec20d2c5564dcd83ca0af46e646179406185c15b82bd1bbb08bc5bb461790c60f341d2882d0dee385400189ad13720af418b90a7122e0fb419e881f01e6073430b80fb147d1de613f892d140617b41d28e15136e26e444b89170ef207945b093e1056e0d0c8f08b5d16b60eec10981eb228646dc59e4779856e0af44dc89170ef2218c6f24779874a26e448b8eb5136e225c0f582711bba1f841a28c31168a1de45bd4ddd84e20e944dc89171d6a26dc44b8ddd037602a44318c31219e2e2a6eec86316a9280e5018cb48dff1bfc5d74af5835a0f040774a0394062bd41608ddb857a37661178a7a95eb366c15b8af51b8b0b0453e4af5874a38544dc89170dee09c40f083a505820af45408a7714f64f8457a88af22d9366e1608a7894070e9470a89b9122e20b415b8eb5058229f419e8a031502218c54c8a91069629fa501c9b9122e26444318a90925b2f744968b4717aa17b476189b512621bdc5eb84c7137524b60f58bd5150624b415f8dbc925b06d44ad8a83177e24b4853938117ad24b626e86f70bda24b44dd8bd684ff09fc5018c2317c60b040f58a94940709fc5018c2103d6366c0f08b729b372a4c509d0b31811280e13f81b51406284c5ee895b150642cc5eb4a139b8a280e13f8a0303d62f72501c27f140607ac5fc4a0383ba0f3c15b83a51c2a26b415e89b9122e0fb419e8a0303d62dbc5098bca9407366ca3281eb16dd09fe13f8a0317c6375e15e8dd4940709fc5018a6d17c134a60f28b7294db08bc5364a039a5237145018bd49b8b32d41d282c11c2a26b485093b7151134a66948bdd17aa2d1c7618f25135a2e548968dbb83ca2d8a694cd291b5536e60f28b669b5708bc6d3c2bd170134a61d283cf1c2a0adc4d689b9057a428448b93b707da0cf46948d9b83ca042440f8ba09a5351945b4442582f237aa13fc27f084a2fe45ea81e5196b0b04543442584fe10946118be30582079454a4425884a32d450186f7079e0b0415b8a77150229f415e916d132629ec05490f915e9109613f842503ca3082212c27f084a07945a94425884a07945e544259a523b0c4dc8917084a1bdc8b680a91e4a565c0f28ba121f24842212c4251a5307945ee442594763e3213fc42504fd33565f18cb985822a5265acbe118f30b045494a0395064f7c5a34425884a280a632cc2925462f3a501cb6316ea2cf45b986f7079e3c948b6899316ba0af405491e121f22d6a212c42514062d145df8bcf0dee3c948b68b93057a02a487c8b7a9407280c6148be116ae061c05480bf174a09c48678a6d857a2e32501ca0317c62d6415b86f7174e45b41388dd89407284c5eb8b4725ca437c7614425884a0f545018b45178a2efc5e78ba9282e4b92501c61d14062f845ab8bbb2a7e0e8c19f93969407284c5d58bd71406506a509c5ed074a432446046e3984255bc5ee442597c62d646148a6d1596380a13fcbf917fa2f545ff8b4b17862d9c2f8827f07620f3c30e92a3173243241fd8bf728be48245fd86e90ea61b8c5d78267084a02a45c0834326891b8ea0c833f14262fd220fc4d31cf5107620e841f13f50a369d987870dc60c2c1469128988317f43c393c296770eac08d4b19860a2c4e13b80248fc70d6c3f14af39f560712358c1e9040d0f7e1dd81af07be0d6c16592e1277a0c2c88790f7060a377435848dd91be) (q (ReplayFast.packedGroup 6 0x9a2468c3a92801220e1f094468ff30f0c4a340718d761fe2027c44f009e220c038472184e20f941e18d8f0256041cabc90db13ae286a38fc7210e3e266a451c8d71c351fc60bf8caf0fe107fe27d85790d2907f60fe81ff2499223e391944291131d841d58dec90fb2cf40c18b44901b1e945e643af87620ebc5a047ef8c2a186460147eb87560ec45a147e58f3a2f22384c613261d1c0e35c873c8df71d7c27d92f88d7f2f143d28c028cfb2d143d28b508ca32cfc1a48b4286872d141a18b3e8bdf237470d45b59bc227522c4d4c52b3913261d886be898f0d0c5e64491971a0d0c5e742e7a77a53920cfc213219e334c6f494b0831751bc80c412781ea2e6a08bd41f16e102fe9968b9c816f50dca0f4075831602dc43580b700ea2fe40c58c1f017e2a3c0ad8bb710c2308c173811709222dbc0938bcb07a6077c5a994210585049e03a818b17f202dc60f80bf151e218461182e7022e12445b7815b176e20ac0938c1728461e6c60290dd0e4626fc4e188cd112a0b0c0cf85b516a512461ec8271192a0b140ad8bb707aa509c46582c316a6109c5e5879d2571109e13883b90dfe00d411d8239046a288c87e42e780ea02fc9dd8a8e817f02dc0f18075031602dc5fc8b6f05ce2d4c60f83b9180a131c1ec80bf174209c44308c23214a03cc8ec8d8f21d243ac5e587e9130a3ea43ce9409026e3c1414c8bb71d46012205fc5ef0df602fc474907309210b9e0f480b780ea2f7405b82c1151d02de03a8bdd17f2062c21383c305ce13240ee8b530bde301442e80b7184513760a48c9489932f740fa80d9180a2174138876d18462f2c9db89c7057a245c5c48a3b22190b9e03a8bdd084e062c43c82e7035e0af45c48109045e238cacc824d179647b40bc831f176d0b9e03a887917ba109c0c581f50c0a145c06c815115ea1db466c82c51e4e2f2c7bf8201176e28ec1cf82e7121d109e03a829f97ba0adc5d040b7a76e26fc466959929ae43ac05487e880eb062c436818b00ea0a7c5ea8b950df6137454180b709922d1c2f7842711d1132614f84dd15062f540f0885f16c62f8c2648bd689bb0a7c5ea8b950df607ac5a385ef11d202fc468893109222f5a14fc869053d121619f8b44880b0cfc4e4429f853e07ac113429f90be116c14f8226857717bca6b429f856e0af45d18b41174e2ddc14f822f0fd50a7e1d1890d121e429c85088cd0bde23a462781bb005e2032113c2b71b8903a60f28b7080eb089c074807517aa2e0415d8a8680eb062c42f822701d201d40f0829f15062c2c5f143278c8e40a214fc2c104ff0af453d4227831621a40748227031609fc074829f03c20c9c1f7cb0b15050c9e14f81e110be08bc26e863f0c8a0e241938d9a87130b0454443278c3a11ec39192e5064e270c20c8ec0864f1c8c85989a902f201e48c942d3883212e214fc85f19a909fe0748075044f32d45ea40e981d207ac03a8da717a903a60f5818b10be01d45ea8bff16962fcc30c83a3045e1c8c9cb8bc3068a21a45fd40798ad215b4283934a80eb062c13f887d10d217dc31f86470c8a01e40f881af07c601d41f7926104e20f0c3628227071220fc202829e80eb09c40f881af078620ac03a889d01d220fc26e902f111d0a7e381870904e20f0c4158a231dae140ca1591c681d30f0c42280e9064e061e94e829e81d320ac20293b31112483c808829a80eb09c40d783e3192a0f0c41588e30712101403a8477030e03a454f8023029a36c2074c271035e0f8c64a83c3105650b4333934105a63c340a685da80eb09c41c4840507c606bc1e186af00ea09c41c483c31056211486d918711121214074407580ea288ca158a9e830f09c486d8651053101e632286470c7e09c40c5827f10fa21a41e185f71056079403c818707de4ccc93086c5044e1ba451180030a06176c4898325864a04ea1f7c3c30e1219f4422422784e2096c14c4187826602246bf926080f309c40c583c31056061c263822700f20e242028f39113a24b4603873b0e721cd4843907b207620fc3f9908a87130f0c99983270bcd01e622c811104e210e40c583c30482238c999850f080a3ce4496822f180e1cec39c8735210e41ec7be883f00f2422c45187e52266423447f8588844f09c41e1882b160e11dc0978133011201fc1138d8f21b60a5c961889d26fa20fc1c4830d02a22f5c5a68c0b07de17bc3c941878316247422c8187111e09c41e1882b13221ccc3f7499184e20f0c4158ef31eda22748179029107e1a2412795a927664cca3f7c6bb167e2e3c5be8b5b074618749cb87f50f2a0d147768dc316f5061e22c82710872062c1e1882b11c64ccc3f78bdf184e2d545b8822f179a4a8c0c38c190152140486d951b0276244e0818db08fdf143c120811107861fbc779905f1eda01e445191330b1214d44968d51045e20fc3ec89128fdf26446a8883f0e6641d43f7906293231cdc001892d8d4e20ac39580750dca2224422491d84e20f0c4158b0708ee04bc099808900fe089c6c790db052e4b0c44e937d107e0e24817830d17be309c5aa8b8b179a05442f783430f25244e83787e520d9238e1e187091bc522761b78dc306d9223e5ef82bd171521f61e1827111c51bfe13883dd13b51ace1608a8489bb131c26e8a888c2f2d1c2f6cbd902b22eaa1f7cbc517ae0d14603427f90be) (ReplayFast.packedGroup 6 0x10e416c83e326b206bc5838477096203c413b93351d0647441198a3900662c2c30784e52a5a18cc2688cde8067419c002915720be3f0c34980330ce6083a2a9c3e326b2180441581af0aa6120c20184b088bf18b427a846915c63aa41d981df10561a9422f83f707c64d640cb84731dba11acac54edd8c0220ac1f181af043212c413b8fbd0736128c76cc2f529dd11ce1ff937d0722100c9df445f8c5a13d41ff8ea91056218457184730766077c53086a507ee117a530cb2d1a8228ac9928ea688bf189c086862d09ea042c9098a611db23404a678dc108be0b3c9a5856c9db3189c086862d09ea298408583e3035e01e422f8ed784d20a8410c948a80f3189c03c4a619af644dc23aca610ad111ce1d9882b0c5a13d423a84730c020f8c0d782ab0542260c76b839b29de52ec17a823315ee340266fccdf12c13b5e4c186011056189c0d78707092a176c283866b0466340476ac2bf1da70acc53e4d019a0229ea570c2b315c13b3615c8b40988b05440218af7188a2cfc0dc83ad16ed3b2e1f181af04e20eecacc80dd1d061fa275bcda1273d34ee13883bb1a753aa6316887b0c5a21e475b8ea912163b265ed8ec7856e2e7a762c60129de388c3c28775266239148e54ec180ce390a75fc0f106220c3458d826504c611da75bc62d0026264443c4eb389a2302a755c2771f793aa6316890700263a8c0fc4ea7a9262d52585c4e516153a8e1f18ee120063c349d484b09b1714d417c85af0bc2362c0bb8bc29d33198c32f87de92bf182c5ff8db912be2e9a3ccc79916b93a5e4bc8679169d3a2ea9088ef17f5285631986370bc63a2a37dcb7114f22dcc37d8b6b16ce2854a984d9b9b362daa745ce8b15253a5652d8e952a4224fa6a6cc251a9a2a4274ac60b255218d42f18c248df7182c5b88a7916e613942be85e31bf218dc5ae89631c323ae449e86fb16d53a265df92a317c53a162f08c7c93a70ef44e94e8196c6386c5df4e7d856e2e7273dc62d172a2f84aa184e509b2178c3ee8a8317aa26dcaa589332b4e18ca737cbc325462ffa6f6c5df0aea33126cdcbc7254630526cbc8ef17e93316a4d818319472efc64fc2b71725320e99388e8986b0ebc3ee8dec956f0ffc5f24ab58bc61844ac3863295574d7c52c84d11455196e55b8aab156a070432d4ab39566365c651479996d2133c5b947578fba327a3a1c5e30bca2d5a27ec5e30bbe304a1a8c5e50bbe30d2164c75709fa1e64164874282fb366c64140bb89a2137c6624017874617941e6861111de13644b0896312da51fc85388cd122e0af431c8e1b05760fb4028817d06a2026405d80169cdb1cd439c94428aab01442aa81b89cd7552c0fb4e5ba76612a472348bb9176176a728c66725b135ae3cd87a51ad50b5e3a782d69c87005489e8e489c7f258c4bc4e3daa8e2e626e7c21b295d29365268ba51b9e2d5a526cd4d1c0638342728a4c9c1b382c5ce4e039b2e2d026a6cba31c162d5268dc9632156346a63bcc7726523532580c7a3160131f62be8c7c9a1f343c5f94df183a23eb257ec7dd14f92a9e3cd87a515f92a5e55387dd152d37b65ce925d17450f7e1ef8de9910a2efa6f1c7dd172937865d293111731373e272928f265537367058a949b7315d460a4db187fe2fc26d3c2850c1653049948a92909315f43cd8848820b04149e3414b9f5a058c0a5929a8997132ca7d4d9b8afa2d426b9c8e9173d35669d98501038534a6499909b1699342615b8ba299a70adc5a04cb594de163493a48ad8c1622b2657c18f1f593256314882d035e0036006914a946f1204204891b081628da139c2731f792c463c0850502c62c4494d4c858bf634e2227c41b089d315e2f185e518ad144659685111d0d31f63cd84ae98f317942ef8c7c989f1e9425647b98f724fca57ccb2f110a2be25fcc2b7174d2c2e2688b2895331ba48544a2181ee01442444a03a2c2102451049e7878e0e6a220cf6d294611047b249db810a01fc0124143828646d20c3d49f030d01c603883c300ea03744d1c70d21b5267e8748ea0930f040c99a492786ce26f248ec3570596533493047f18a023632381c3bf0f0e4ecc24d852d02120a7a296c9a329ce391214fc3bf123901c603881e3053d01c65d08b6f053e21ac14f83d913b6279c501807503d22f2c60f8b53075a4c0c4658927130e267c602872300e24ecc1ff86e90e062faa038cc1f0f3a263407b88a1138a237c9da80f3075a303c2f5950f037202a405c852d17120d1c038452d82f6307c500811104821fc45118beb275a13342964a23811213a409d49db93ce0a7c4ed8c23176e2f2ca04886b183d280e4ed8c228e07133438149e7845e0acc5c449db90c20a7a4eac6271d7d2726205948a928b1804a778a650f0a1ca48c44941aa5e21e2496c785125923466b9894111a1244e2bf8944907f18a4380870712264624722883f229126d6255840b090600924c8c9910e021c1c527891b0eea24d24c8c60129de388c53287850e5234224a3c5010c0214cc2048773149d24c638394ba925b1dd4722898304764cc248ec49b07ca20ac4c182ad07220e5c1198e9b230e140c4918dc710a6070a489c7010e0e38fa47fc70714c9221e2df81da82031a1c08047f991e2221c13587f891c70e4446ec2cf2681005e8a7801691af20fc9b447b58f6a373a10bc6c9042e))) (q (ReplayFast.packedGroup 6 0x39fc563446b80f214d4316803310f621e402581af07c60efc117824d02921ec421a8c4b048a03c412b8310848b18b4019887b10f2012c31483bf25ee01e429a83e3035e09141268109021604340fc8fab20062894a5a8edb29161e1c4be88c5054a169c17c92d708d311a4397873320f111a6840873720f5091603c85350c5a00cc43d8879009608bc1df83e3035e05243d88435061a09143818f22848b01e429a862d006621ec43c804b045e0f8c0a483bf035e1ec421a8e791896091403294b4886b08cc9984245877e03c48df8ec4809718b401988790c5221ec1df92f7035e012c122836d113a09e415289450e0e4622122c10d021604240fc900319fe104c76d8d2482d71804165892d2785012e316803310f218a443d83bf25ee01e429a81af049a012c1b6832d113a0c5c165818f032a392413b8279004a1ca44a29003266220fc4a880c382860c42025c62d10f2093443d860100961e1c9d98a29278620fc0a4404b8c5a21e4126887b077e169c17c804b03ba3b2c76286930596235a025c24d0c520efc1f181f9200633fc51390950292349431886a4806700cc02583b30c5a4bdc03c8535035e030c1af82451f5a3c340b58219062632fca5883090eee1e1c4388e450e9a3922122c03301860d7c0ef8049021201e4305853505f2091403c85350c5a00cc06181d9035e4bdc1d983e310e218041508e83073634542408233126219aa061c033035e18b497b804b0282030c7d6840b1e19062668082bf15c222141598ad0826b2afc4428ace818700cc23983f700f214d43ec862d05f2169c019810d0212012c0248d0124ca3a3c35194cf203a04d4304404b83a200ce0f183b300f214d41f1862d0312030c12681db045e21c43ec85c900661e1c9d9849b1dfe1c04106403385b20f8c06181db0b7e01e429a818906be08bc12687d90c5a21c41d985a705f20bcc2e68391059e0ab4119823121d24d04a7782f505ee012c2938435241610e423580328097562c367843908d2012a2e6c3e303b617342df85c900f214d4117824d0fb218b443881af0f620e6c11994bb191a1c1c88e4435a22211ac27a40c383120d7c0ef8049076601e429a83e3035e18b41178c4b1cf205244d880e70f62373c49188610e2251142e88a371c92030c3568435061928de4d594ff1c89248e6e783e3035e21c43ec882b0f0e0e6c4918233223926c603c853505f206240bc835f03be012430589b1048b218463f82450c6526c603c853505f2182c179863712c2337c4a18a3713622a2c548930d152928de29a82f90c6e25844a190a10c1628dc4428b58946f316c630930d18b926c629a82f90c6e25844a1860b264a2e745d3930d174523161f181af0f624cc4186418987ee06241d983e30c5a0124462824d10e231049d9849b11c523160248189076606bc31689b10596310443890c30546231472449b180f214d402483b30312536c32b4631a99a4b7a183cc4d1886133c61d418987ee01e429a83e30c5a01244d8824d03b621c42df818907c626c40ed85cd0b7e093431880790a6a0be431685a70fb20bcc8338fe1060e150c8929044936301241d989b103be063c8da895122d526c603c8535130301241d981df0d2518c61fb84c300f214d41f1862d0092260412681db09ea21c42df85cd060e0626165958d278608ec0c4430788060c1c045c05b01150c1e0ef862d10e2012403c853505f2169c1f1830707220ab49be90d729ee1a92183c1df00920ecc1f181af0f620e6c9e188d7271e52ec13b875302a20c1c35180e70c622bdc7a68ac4930301e4024853505f218b42d383b303be1a4c165891d04724efc6e093c90d4b533c7a68a7a8d27312c0a493be8ce72334995889f174901ae1af83b300d612da23ac38d2a1e2b7a22fc95115ed01e675481e300f2004c1474079851e2b8c754862d00f2117c23a810b10e2154e28081af0bf628dc6c6445f80f218b422f88710bf614041f181af1b1a120c20584b089773914724445f9d5201e40ef8ae308bd11d60ef845f94c20bcc22f44738556472c747445f8c6e09164b190ab041f29345498d4d15160ebc92e413d890612c203cc1af0c4e3aa4571845f041e154c41586a510c20ecc0ef8a6105e618dc4b08cdf21f604f41fb824503a2449403c424583a2189c300882b048a35ec17d8474848b409c0e8810d021603cc313905f04a2340403c84b70832021c52a802508f20d9a09ec1af0c4e154c31685ab0ae63aa4571845f041e20ac352860110c20ecc179863712c2337c87d860d048a0fdc239846d0872043408580f30c4e071c25b8087004a04f41b38479097612fc34c89810e663f8a25bc10d02160f8c0d78ed688e74f9c680895104a909165718ea908be0744107c1af0c4e20ac1f193590d4a21840ef862d07ee083c1228553102a01ec7d9863719be11cc92c9045096e26c4831447380f64494239455390563562239c8151f6618dc7758eef208a258466f84b30c1a12dc83190eb23a2159c8ab84f918f22422122c82b0c4e06bc6ac85aa841f0fdc1f19359032e20ac35288610766077c1ff855308e619cc107852714c210e41f19359035e100c25882771f7a12a456c82f300973ecc7b5800520c2012c12246738c4e0fdc1f193590c02218441581af0aba10a42ed8483090212c4395933104323c448e4420f94c2) (q (ReplayFast.packedGroup 6 0x4d402945cd8a6a15d4a608b4f1c1a2a2a025c2bf0095157e932869a8a5b1dec1de94b50462127611488d71e22237209ac80710120d841d9853507c6499409a931d24be0e44566405383f221ac1b083b30ca614d41f1898103b649942df85cb093a3cc40298135263a497c1c893ae80a7172440786c11dfe3bec689911d21e64df4a7b8053222104d6a678477026a12847a6449d90221274a7b93c51dee0c3c6d0938c893b4df42b2839104ee00749b480e71ded0bd6019862d15c60a3c75181f906c20bd408681d1093a14b42af8801100e01ac12c923c8abf04341b0855f00d6449412c808d006e52e42b6455f90323332296c62d03f234040498e8f0d46117a24ec10d021618b475181f906c20ecc1f181af093a1f044008807047e01ac0438edb0f62157a24ec59b12de100c78642f5806618b41478ea303f20d841f181af26b2065c352852d093a000417a88010c1218b4019828f0d4a14b41f19359032e127475181f9035e000417a88070cad0bd61b082f5104224140a1830e893b18b4019828f0d4a14b41f1935903223a8c0fc83610c4e06bc366849d051e0bcc316803315c61a9429686cd07c63a8c0fc886b18fe0d841d992551e6220842e6808709624cd438d86310c1e55f45c99543179d18c66148ba71b9a2d62296c3e326b206440cb8ea303f20d841d985650c62200429646a587c64d640c88197006618b475181f906c20ecc2cd88111032159430486579d4618b40fc808f2b150bd61d992550efe203c1198e9b05ea4a14ac54631a6fa15941c88e4f02860c22304c08d007248e22b2d37d09460e449de455fa6ca279224ec8010aca157c24e808702de0964187449dab1611dc014849d248117361f181af2b1608cc01491311d3514b62cd896f07c64d640cb8403094514366878c088a07474c4068c2689472c4c9be44759fc2150c822447396962fec5e1959d17a911ae9be839104ee3494a3c445b8722373c88e443580b640749be928329610cb6801948c86372cfc5c088e916ed0a7e1d685e5037106561798637032a258a146c45b17a9091636286cb0cd5088e12283af04450946612954717f5091652d82090c6a258c85582231a1e38542678b988447296c6148c090a2a2f82107d3bd197e3a7a0cac07b00f205067018b5680f742ac466952d08ea2a5a03cc963119a258485085e526260e346a288851ac9012e54a8885150100ce03d80330c5a4bdc03c85350096077c43d8879144a07740a0810b021a104c02080ea8283077451283bd07c606bc1268263073609dc1178d2100ca104a025c07b006618b497b80790a6a012c43d88792ada0efc1f181af049a098c3d8839b086a04041ac82571316195a080c3bf051a2bb2025c07b006618b497b80790a6a06bc1af804903c603b4278804b03a213cc0a0810110c23a5438a8d4d12c615f446690ab041e3eb47868219000a534c5a08de114f9040631684f309e221c43ec81010f0e3eb41898f0c820303b431685a705f2409c7cd90671fc21de418d8bc2809700cc03d835f03c613c402483b300f214d4316804b10c23a5438a8d4d12c615f4855820f04c6373c117824d189606bc27980c3046235440d18ad92419030e7228503146d012e316887103c60f8c1af8049076618b4279804b2766368456d87130e56373c1c891c8809703b431685a705f2012a03dc62d018621ec1fb807b0212030c316887b076621c40248245059611ca061c03300f60424316810d02164bdc0d783bf01862184a478fab082604041b6831705963a7475880ea82033abc3c3897f23b5030e3168879006601ec97b807907ee042431684f3041214d40d780491a0207440a087d901864ecc56d8e8e818714d431685a705f2409c7f0906704a2150c9328e8f0d46414203dc07b049a18b497b80790a6a0f8c0d78263053e21ec1df87b1073609dc235836d065a06549c28e490e524cc40618fab1d62104a061c1af07c601e429a807b04c618b414f887b077e1ec4126846b065a3924394933106da4bdc1cd827703f2030c9d981010a59030e03d824d053e11ac1968e490e520f8c03c853504c606bc31692f710f60efc1cd827706da4e140c780330f62121c6b8862901862104389850d0bb5030e0d783e3077e1ec499894bb0b82323474d8223018511ae03d81af07c601e429a82630c5a0a7c43d83bf25ee0e6c6b8862911ae18c462085a705f20a8c234429f8c5a4bdc03c853500f6098c6b883b303c621841fb824484c70b2c50f4245806618b427982090e2a18a497b83e3035e0e6c31882a31aa101ee316887907ee18b4438887900660f8c024807b276631046d08adb0e260e44165899e80f7012401981e303be03b403c85350c5a169c17c84f109e6012e5258f9b0ef22a1a019c62d00660a7c084804b03a23eb40fc90031e19012e316803310f201e429a829f021a390c0858109048a21ec025822f0c5218041df92f707c606bc2d382f903a207e48018a2528f23eac4408edb2916053c152850b1c921f6c96b846b29de0c44251826308ee01ec82f873320c511ae29a82f90c5a169c4be8468853f18b4019887b10f2012c1178601077e01e429a83e3035e09340a487b1086a53bc383846b0a5a0a7a235c62d006621ec43c804b035e0f8c1df80790a6a08bc12681490f6210d423585cd00ca45422e6c60129de) (ReplayFast.packedGroup 6 0xcc00f836300a6012c2788013115a062401c806b00b618b42798219021604a4a5a80bd0ef2387407581f88433007c01983e300a606241b1804b09e2004c456803900d618b41568ef121d643a412c80eb26820c3c43b83bf1a1634d40b74039803e012c01987530ef6296c31a896112c64284855822f00710626025801f00660d8c2788013115a0624788825900a5062613c804b00661d4c3bd938914b618d44b08963214242ac01cc2950096004c1428a5b03f600e4a8881df07e103ae02584f1002600cc0d781df10d6013414780bd0b9a1de40ca40538066012c00f836300a61b348b74053a53a09a201cc013120e182c52d863512c642aca888a93056a2f8200fc04b002600cc31684f100720d84483805309ee024c2d28189003e3dac086881b0862528c953905e80a7012c009803300720d841ad862d00a613cc075935b054a207440d8b0681d749e41f1925f03b60e0c2df81f900b64de2029c04b002600cc01c862d003e13cc152881b103a11da00fc03300720d6c1b0804b00260f8c0d7862d09e6204c02980eb055a0bbc9be93830d52007c12681db03f21cac77885bf077a44e452b93a681d709c413b80eb00de05961138a8280a70f8c00c8c4b26fa076c1c883830b7e07e40b29459062100e602594d1009613c4009862d0072042c08684f3115a014c9ad8edb2a0e52d48e688f71a0202f43bc8f93049e3d12029c04b00a60862152c6af248d086694e91d480a7012c01c862d09e613c4019877b0ee2014c152880f04310a96024931f03f1086638a82ab1aa1014e1388279054a1c545388d508073014c045804b002600cc1f181af00322c7c01c8037043252c43bf877b0ee222b4156925f070e39148b5804d077a088a029c04b00660f8c33995070d220ab402986c7082d014e31684f309e24a7420b82550d0a43a45c08b83213a219442e8b7700a61e0a348d29d1e2119ce025803307c606bc316801909e619cc24f937f26fa01bc6888ed314f519ce02580130c5a00cc45684f309e20f8c0d7877f0ef61dc452d82850c6a258485086731a220b2c3489389223a20c43d882ad009a0ef439382228ce71dec00c83e318964df41268391070609c40fd93c91d6e534c94e8004887f10fc82846578bc6224441a46319ef23d442a18f668b83170496a4609a23a3a822afc7b1271114c65f09291168d12ee08483e326b2065c0c884b1019b26f475540838106033224fc39107064ef21f8cda716ad0a563bf8771100212ea10cd01d2471012e01981af0c5a012c08481dd03c63b2c10c826f06b61a4411c82950c5235bc3df8883031e08bc39382a3137a4e248618fbd073a4e141f8813b12a248e21f8c85d18fe18b426184e90b4a208436993a502a222b431a8963119a06e4720429586b60b2c7658877077e18044a0822f11ad086614a804b02120864019885d1d960f8c6d095b4852b0864711804b021209340ee803307e20a5440786c30d92127c33592550abd0a56084824d0a620a547248e450ee24954a19855f8462068a298c36323c6384401b80f08a5b4ef49df43f187c6012c0848219049a4e0c1c181dd00663b2c1f88c4b04c603c4349881309eb2544188440d856e2e5a1f8c24d07c6495413e81970322391420684a285eb42844428bc6843318b402581e310ee18044a0870700661dec1df8ecb02120f8c471821924ca0bd419e881d06c6206c40583f112a24b740228310896f312c078822906210fc676581e303ba0f8c0d7862d09d21a6c5838ebf12a20c440a883f12b4e13d42ba8db9096e2d3a1f8c3f11d6614b474b896112c64284466814129d6425c33e452d96a246045ed43f19fc20fc482290670a862e7a27acc1d16a212de2f2879285eb012c31681e310ee18041f189410e0e042447180330ef60efc76588d7277a0bd496e449f900e1b0ca19866a85eb12a4511421987c618b402581e310ee20ac0d783bf0c022504383810911c60e6c13b84b101ae00ec24f813a809700cc316804b043221946b781f903a2400c51342198432077c461877b10ed08661ad82cb035e34441f181f907661ec49c4830b045e25420fdcb93110a2e9a0a0cde917c5012e019862d009620b443281f91d4607ec1318d71028107ee80183bd105a0f8c085810d1f560cb476d8acd054a39220a0c62d0066012c43281f91d460a3c305885d010f089c73d405396ee0ad453d404b80660f8c31682f50a6a014c2d2804b03be180c80188770ef654bc0fd8707010e4ea40c4814106c608c4a5a414191c60ef4049849d04520cf418881bd028106262ba857b17cd05067a68a83152a29f45458a81074214c2025c053000218b417a85350b4a182c01981f90ca60ecc1b0886b0b9a28540ca896112c602a48508135059a05040e88f0d224a0bcc27a90451fc2150c02590671a022004403806b096d05061c883e302920ab40ed90e921e64502035c2192471014e17a80330c5a014c0ef8603200621dc3bd952f03f61c1c035808782160434a5a951706c608a2035c62d03be21dc01986032a5e1c1c0fd877b200614d41f193a90a5a20741b1881b0452545c02d855e80a70bd430580330c5a07e432983b306c221ac2e68a15032a25844b180a9214204d416680531e1a0624366808700d5014e75580530462100c76d4135826a29dc44f8a92826b19cc0a0405383f2)))) (q (q (ReplayFast.packedGroup 6 0x1ec316801903ee218476a81948447196c55c41a3956633420cac019158618dc4b08963214e42ac086861114f606540e683d119ce1f74681419581ea33ac55a8d1c821b1d5c648407b803218b403d81f68203429c8508a5d02024374111407b803218b4438810d032a006403d862d021a06b497b900322ce068c07982f30c6e258485390a114ba04041118e6316d62dc4a658b6084472dd49c08bd083470ecc0308b131b850656a428511146a42cc5154189992e324c650414ba84e2e3a03dc3d90766006431688710c0201ec165835703e6393480193a90f6208bc0a5407b8c5a21c40869003275201ec8e48983072206241af823104664cc4a5a41898c5a21c44c193a9200618041d983f70297235c9c794bb047a3eaa03dc10d2752400c31692f707b2014c3168871021a1c6c0a5900300f5052e00c94850a2228d498389c51456237c75d407b8c5a21c430083d907660fdc03d8dc727861c1c471407b87ee18b443883d900321e1442b822905e618dc4b090a72142297403d843515ed043600c90b6820329e49728a9480f72d6c53d8ebb171d014e1518231291900e68e4823d223900ce1658dc300520c2a00cc0330072006408080130c5a01ec084890b2b3206bc68882710ca6014a03dc653035e09c43c083e30c5a01ec085810d02960bbc0fc88b32a2d052e086810b03f222cca5a407b835e09c41f182ad0d5201ec1b18d1f044a0934893407b8026194c31681f912fe01ec9b74101806600e432980190c5a386476581f8819b42ac26c80ea80f317942f08b4a807301e4019803903c60774025860b019a0824080836310ba296c31a8963119a0c6c09ec2bd05662e52080c079035e0f8c01980190f0200e40ee8109019a093400982630202296c0f1804b0c16082431a8963125e42ac28680eb196626ea080c82b077e04041cd40cd80f200e40f1801903ba012c305810907c6088c9d98da10d0a1c4a04bd3d712c501e601980791016006401c80cd00f2078c316809718f652ac2048e44819b00e431681e310ee025e019807906c60d6c00c803902120f8c1df93b309361c041c3880b0816128ca55823d0cd5021e307832280f300cc00c803900f204243c083e30c5a102c0668087049a39e409e8629105a1e04084840b00f206bc11880250a0a058c0a5926b07fe478c67d8097027504f69c189511e21021e04381e310ed03360848caf047202460668024810f0f8c3c08109081606bc41583bf2766126c1c388e3093a08641cd4079881612ea01cc18900f2004c2788a5b050a182c31a89632156021c01c850c810f01e40c48013050a182c0ef808680f3006403c9003012237c47864091806618b400c818900f204f41b1936b02d2077c1de87810122098c27a413da0064dac0ef87810c9e4dbc786807b84c621da03cc62d03f200cc00c878107660d841c38311006600641d98361070e18b4205813d051e182c0d1886503120c4c1c183910b962a7c87490f3288a02a41798743032a18d42bd896300f60ffc03c8b48870f0b34588438388160c4c0a488808627102c3c083e3035e0c3418582a5860a086613b8231004904f63c083e3035e189c2ca83ff02960004786813d2295068e316803300320d8420583e3076621943c094db0622068c1c882a504310c461d983e3035e0b2c11c934706164ef458c42a59e1a2a7c87488e284330b3c1c894db07c6102c7868a9f0aca43a48d994f728a5068e019801906c20ecc3c084091df5062600c803310ba4ecc3c081891c8e05a40d18adb29d2449c10c8363062637ec13c8a9e8433344c58e41a382d233ca0c4c62d006604a643581f880d706bc4ea404b80263b2201cca5b0c6a258c49780bd0ef232cc4e6401f80722e9a00cc01f009600cc00c81af04e20424acc8d110026242c329862d00a701ac43b4019803e042402990890096004c0198019045e08c40f1806b03ba004c45681af0c5a181c111882d0c5209343938e790346121c9f2406b87c61aa40d7882b077e0e6c0a4826303b601ac39540198096004c456801f00a6422408483e30d5200cc0ee801906c2089412681db0e56088c035c5bf1b4254ba00cc01f00a60774025908902120f8c0358209002622b40d781e30032296c31a8963119a42ac111831b105a098c1cd839d01d6551c5d282af17c103ae5cc8bfd12b22d2a00cd08902120f8c0d7882b077e387c1cd937d059a098c00c81dd02de43a4a81406b80661dfc3bd87711c8a01aa029c27907060e4400f8109009600cc1f1862d00a60d8c075849f1e220c3410d8713025201ac0ee80f1049904a61c881af2a5e342c2df810103b503ae0f1877b052a21da029c27704f2012c243839907060e4400f8109002600cc0d7862d01d604a41ad80530c52077412684b70cc62174303852e80a700cc00f812906c2012c0758013115a014c0ee835b02120f8c0c4865f047e089400c93c503b652442df93052a5d062613c8383072204241f187132a5e16fc25b81da8253012c0758383072204241f1812900d60774296824c82530e0c1c893691a164f0c296888681d700cc3bd829500d7078c00988ad00a70774111403997fe27dc614401f803e00e41388213219e39fc84e403980a6012c00988ad0c5a13c4019801f06c6016c01c806b01d6219404b810b296a07e204bc22f049a096404b830e81d7) (q (ReplayFast.packedGroup 6 0x3c420c4d4cf05dd052e1f292f710c207d41b690030296040c08382a12919052e06d9003034211ac02d813b09d218ba040c62d10e2180443c83f700da0064040822f05964f0c3ba80cf04761f52067c2cb076616ca040c0cf010201b43ec862d10e2065443c83f7005a07a41ec83b325ee04c411986ce8263065430081010466260c3359331059e3234173830c819f020403687d90c5a21c40ca860110f20fdc01683d907664bdc04180cf01121052067c08304d208c4119934f019e261c0a540818c5a21c40ca9261010201b43ec862d10f20fdc01683d9076621c42d38131299e04bc92f83910546235c2344131970a177c0e984d10601020603687d90c5a21c40ca887907ee00b40f483d907664bdc26184e9026e04e40988eab010208c400481c10297020c0128edb291608cc3d8911d0a163232040c63712c623344b090a10c5a21e41fb83d90032169c36b94cf0312052c0478415188a52c2036c62d25ee00b4036899110f60ecc1318d7904960a8c0c9819b0102370a131c06d0c5a264443d824507ee00b497b801904c60c4c2d58d3f048a07a41d986251322020c17b812f00fa04cc94c8eab1db6009428485670ad22a74a39431384c601b4316899110f6091401681e918fe0fdc97b801901120bdc365832307220b3c8fe8e450cd6096c8e4924f061e03cc3748151062618449af863306e20f444b188cd215606e441d8c5e862731fc1898b7307623142191c263005a18b497b806d132221ec1fb808905ee1b2c12283b30c4a0f9418887c70a0e0c8c22b85668647098c016862d25ee01b44c8887b07ee022423682f6862730e461684cf18650c463c58e9b1f82402418542f787660f940418e1104624d3c17b82cf1db639144c342f7848a0f9474d839b0f8e0a8c9ca426380da18b44c8887b048a0fdc01681e90032098c2d586d705de496ca6742ef98fe2d6c3088d1b0c65098e20080190c5a01b44c8887b07660f9401681e907ee01ec122862505264e5472285070ad6098c2d5429387ca21443e3860884c700641d983e507ee01ec31293951c8a141c2b584550ae1091639487cd272901b6316887110f200b497b806d044708bc16581950c020fdc1ec83b3278609143ba82230fa63a6c11c91aa848b0b2c0ca860103d20f641d988d727861dd411187d31d3606c42ec84ab236a13b2111c2cb07b20eccac6823b0472064c74d8081937a0022036c62d10e20654040806d03831a8c367406d8c5a21e41ec802d07ee01b404081c110e206540418414838300b400c86d70382533c097895124be205ca5841c1aa1a2e142ab8961214206243da8b8e810301b43168871032a180443c83f7005a0f641d992f709d2020404482330202260ca5d93310cd61ba449a82cf0a0e068e001830b04b611dc2b081c2820308cc27490eb224e1cac88e84810956100c0658231269e522a067d0eb224e3b6474d408180da18b4438819510f20fdc01681e907b20ecc00c807b019e442c2b692772246533a036c02d0c5a16ac2748871032a180443c83f703d20f641d992f700320404044823300da260ca5d93310cd61ba416787510006154473a87cb0f2e0c9407980810346263460a41a386a232dc66b40818bbe02044c6935f033b0f445e84081994e155c4b08cdf21420204a8a90dd1981020686e8ce080db022411990eb224e1cac88e84811dee01b420180cb04d208c4040948a820318b42d58871032a180443c83f707664bdc01681010596235c0ce8983047652ea0cec2cb03d20ecc20193bf271e563456b82a30661065632f866111fd040631688790b56033c8d3846d08bd033e00c862d10f20ecc1ec83f710e21804a868b850aae25844b190a1127a06240a5839127861d4c2018a170a3501ee0ce93bf072236249c1405582022582016c02d0c5a006472681f31c8e4bdc72d887100aa033c801807b046200947d6822f034101ee016862d003207dc72681f31c8e4bdc1ec83f71cb621c402a83d72722102406140558a02189493540539c8a4e52016c195045e00b4018cd4105722cb2016c019005a0684147862d0b4e06540f9807b03ee21841d98e4d07ca014c07981a304660a841559343084200c402a86308347175c111919326290156092863712c2429c1318e1b05722e4a029c019005a06840ca862d03e6400c03d81f707ee21841d993a904623b6c0128fab296a053c3a38fc0805b01ec3128535032a18b400c81f30c0607dc1fb8861076639341f2882d05de014c07988bf04620a84155864922063a0c1cd81c50ab60c1417b8293005a00c613080310382175c111863326be29f44b183d121561f7457f403180620bcc308863712c2429c0e6837107a211a415c86e925da3512018c1a30dd211a2016c269048210e4122924f0dd200c401681c10bae088c319935f12c60dc41e890ab10762bfa018cf611eea3d447b38f471eb23ddc34c80550062345c92b402d823e3e547d18f87005a3e3a0d1c1a30c1a0ae46568cab194a1d7c32b42ef80f618940ca862d003207cc3018e4d00a608c4155910322e215346c6405380f618940ca862d003207cc80181f707ee21841d983e5105a4ea411880531f563b6ca39917085630ae45ae41958c5a00640f9900303ee0ecc1fb8e4d00f60bbc0ca8b2d1b060ac46a042ef8596430c9c7827714bd098e00c86fa832b) (ReplayFast.packedGroup 6 0x26b4855801126062f12086c74301ff248460440cd8b2a457a016c019003e21ac066802d10ba03fc0099509021a01f207fc77b1a160efc165835b06161a1c07f410d8026028408188ef12c2428415b81fb173d040e0098e6f17ed03fe1ad82cb0ef60efc1178efa819b007c42e886b005a03fc06641018d7e212a07fc62d003239ac07f8bf9056e033e5ce80cf173503fe5f180eb97b22f5c067c5df1241033600c807c81433a245ed403992422f5a016c01f10d6006487a401f803200b4009803914b601b4305804b12c642ac066801f1cf60adc5d288c11731007e016803914b60064036804b12c642ac4b090a70196386c07f82cb07ba182c1ab8fd10142007c26c8bfe814300b401c8a5b003201b402589632156258485380cb1c3603fc1ab80cd077a06b41658013218608bc1eb80cf014251ca066c0190c5a07d401c802d14b60064036804b12c6033430590ab0196258485088cd01d609d4a92801f0afa32cc8538e1b01fe0b2c38a801307660d5c1178135019e247418d88511aa21aec09c8f7b049e40e207fcbc317264bd45e740cb99ca2d9a036c01316da2fdc5cf8aa31835012e3058e8a8073006401c804b0c5a07d40368359010302045bb82bd1729020615b82b316f901b641583bf035a370c13b82cb0472104c1178d24809700640168013034200e431681f703ea012c95f806c8097004c17c804a80db4ecc72381690f0e3eb409580d31b421c4c343830f04620db2025c04b00fa362c036407d843e2d8a036ccc500ab0f341e88bbe807300b4009801900aa0d5c4309509007207a403c8de7002654244b08963119a01b4a328bff16b20dcc5d3403980aa00b44158013003218b40f98e4d009a09dc117860506ae0b2c0678d252786104c3c2877501fe018401c4055805a004c00c88612a1201540f4807d11de2fdc7378b6680fb25844b190a721422334036807b0a0639bc70d88a1191d01ee0098bf71ae62d42036cb67167a23a45ae4055805a004c00c862d03e6015450e851080ab00b400c88270a0613c402a863680a713a41fc402d805a01b4aa5862d25ee00640fa805300f601f41fb822f0101030e083957881030b2c1ec83b3014e536c06787c90f9e08e44de8009004a32fc74d407d8c5a00b403680192a9607d402982cb07ee21c41178c4080f70b2c1fb83d90766029c0408d7904960914393820f19b5014e3168019005a01b4aa581f500f622dc1fb83d907664bdc040840900a604c403e40a784ee040c24180cb014d024608388e280f700b4036954b003218b40fa83b307b20fdc08081a11f5a01ec086814b018632fc11882ab0121052e4c38231219504360368409021904de3058954821b18b400c802d00da552c0fa83b307b20fdc08081a100f62184061898707fe16a436b810d1df6102c689823d1db5043600c81a11f5a18b4aa581f507b217ec3a98777021a533c0978133027200e475b89b4821b28bc1838cbd0c6625844b190a7215604344648d2b1c36340a03dcfad25ee21c49d9878700f61ba462093bd061a0c2c00182a4820318b400c802d00da552c0fa83f707b20ecc2fd92f70a020204122810100fa04c43318cbf1b9e116c1c982312916120c6c64131848a0ffc367407d848a0f641d9808305ee04bc03e8133269e3aaca4580251a1a116a080c62d003200b4036954b03ea0ecc1ec83f701021024029c245052652ac0294081a5ee21c49d987870dd2000c03d8c41277a0c341cd8163043101ee9d986e90006126c1c888e30206041c4e4406d805a01b403d82cb102a0be431692f7010226446bc87d110f608bcac683b303d20fdc6c1891d05464efc6e1808522ed020617c862d25ee21e4111887080f7006403694851a82205417c862d25ee00b403d808901022644515887b076607a41fb824518fe0bdc365813107a204041c882cf1c8a47240798aaa82030be431283e5003252142b9831102021f1c28388fc8263133c5e7410198fe134485a4081902a022427482f90ae618b497b887910e20ecc1ec81e907ee18040ca8233020204c44c194070fae1d2c53282cf0dd2068a03dc81505f215cc3168d8300f60f944c8862510f6091420092df24b6117a03dc87910e20ecc1ec81e907ee065403d86d108be442c92d86ad0ad901b609b822f026e0b2c04083e50c5a01b497b8019029621ec1d983f7019e1f243e7831112a206320a5c137005a020431692f700320efc430819502d607d40d690032a6a370c114830304ee08e4a8b4137805a020403680190c5a06840a5818910f60ecc0f483f718fe064c4b188cd215604dc10d82310336020c70881330d1204bc7558edb0615066e9d28151033630d45ab419b98fe4a440dc83ad174904de3168019005a01b404081a10296062443d83f703d20ecc1f292f7046208cc09b80090382040c150948b0106100c3674137846608c400c8c7f0326258c49e802d034218b42d380a901ae032c09b8133137a4d3c76d8e9b0336142c0a78151082a4d0c63f847704b60c2c3a9851d169d070611982310c5a169c5118eab00121b3c041948b04f20a8c38884688337233444f950f1749064e74b89550c6506261f283bf10c206540fa81ad2006036c4728e451d0609dc1188412829700b404083e50c5a01b42d38019029621ec0f483f70326486c0c44193825e497c92d8951290e))) (q (q (ReplayFast.packedGroup 6 0x2d32213c4d109be36920bbc963119a425c4b090a70c7242ac1e683a30c22179420f88c902ee144c0cd41778bca05da210c5fb014e03748728b1709920a4428291cf0462453220fc3a912c638cc4b6441390a215aa0d1c1a3121d0fe600384b501f203dc484888d0a821d0427f43f1867a0c32183c3a50bc6184418385bd023506262f88188826b166c09a41a780262f6a0c3c1a7030d0f5e0d68426864b554c19243bf89e201d21d6c01317ed08261048074873b20549d640d581aa34ea1c3ca6700e90e0e0d886fe86e306bc38e42d794b601d20a6c14d05ad09ce068827280430aac01043619d4a02521a8c5e50c990c961c8874c8647182c20f431389b64c849884171a50e05c2175c313166d0a7e1a082c705d64e02136c7dd04da0a7a027c04f08a1093e2c384df0c162694127430187520c02189d3251b910c462ef860b247e4332180c5df02b2025a164c2c9050e5522164cfa1202909b616789ac812f184404b8632840b18442f08c8281830564060417f8c1e0c020bdc4d10eca160c2ef83a70c222594449896311e22584853893307a20d0485a82c9039a50d43fd817f02f603dc3cb87a122e2081438d826d0dde11f436e43078bc639b2181d1eb12f10c061e78c9c82bf36740af8d4884d3136c13441cf858e0d040e742f78e8a258a177c6b900a10a7e30885e5027e18ca05cc6bb069a1ff43ff879f0e3e266c376873c80a31794308863312c6233414f81532a1e02b405c89651126259c4c483d1216a0d0452c80510fee1ff44ca888b0ec61d643d0871f12ae1bbc39e42e789be13446c8418181f2060498a413f92c2429c9da8963119a17941d6829f2a1e02e409f8131a14e06ac41283d503fa04c2169c8cb059f429c85089392769036619f80d885770b4c2b642a5895204ea149c8010efa39220b5cad302d62c22134ce710c69098ea56860b18e65624638421989ca0862127c3410f46244a125d321037109167f290670a72413a11ed1552199005e00b863684534f8c46689630b0616dc34a420f8eca083a111c88511a628ea10dd2f1135908662688ae8841f0d04a2541d3858e074a060c5750181074e1a088d0838315ec5ed419d935a26dc85388970339068e466819a833b072c0cdd0a7104606ac0e681fd0aa9049e2be8126832b0f5463e4189876223348559237037105de1e683b1104618440d58633262e526c4b18051119a3c740dd8099091105ae2678b0282bf133c6cc4135a4aa1ef413e8f311c8904c649093b5000e398a093c3d1030605dc2d7949a81ff134c07a8a5881b3060c55440cf85822af2050c611194d00662f185e51915005e2698c768023004404880190c5a005c4ef81f507ba09c40d6846280db30643f28c1c802f005c036801101220eec1388019014200b40098a5b041222b431a896112c6429c06780d9091a2bd486786650e4e344a067d0ab14b6004c09a80ff026218e470d815f10f90286316801700da21da00bc01105b202441388c9900da006431680cf0fc2217400b81ad01b2294464490cf158e299c18283c90142366c2ba897912c2429c8508e81024e386c5e892cb178902860098bdb057a2e1a00bc01300f205ac0c481030142005c0c9c18309b242d20c4c16b00f22d9c5ba8b6316c213641e78c4e82d7004ca848b6d17ee2f6c5e48c1d16a2377c47740cf802202441388c99002601b45228209115a033c06c8af51e4e2b1a067c16b00da0044138801900f218d44b0896312da429c46689171d0211cc0678e1b168a0af415d88af16f505ae009806d00220244138801916da2fdc60c8bdb17920d14477896d122e467c15e8b512a322e1a0afcbc31d862f3a09acc1b21ca2d42098cb6711822dca093cb751c6a2d8200bc9ef002e2d1207fce81168e2f8487288d8819f2dc44fa8b608123006431681f700db395c008402d905a0f9482183bb01ba00b4a8d80ee805b0eec13880dd014e34ec14e85e70122009200fcb6d0af62d92008c019005a033c008818900da182c009801f1cf60e9415b8e3c803f0ebcaa3828c8023007c432801f005a033c00c806d0c16049c07f801114b6004c09a81e9115613c40b590b5026104d600f802d019e0064036860b024e03fc1ec836112be4a8c09882cb1fa225844bc8d968263182c73786df172503fe30583d917fa03fc1ba412796ce2dcc36f8b5c819f04d4308802d0262033c0938e7b0c5a006473583cd1cfa274c0af9003056e0b045cf8a7d1bda063605395aa824f04c40678135003e118402a802d026a033c3168019026206244e9815f2006049c0538025031a2e5415e823116ed06362678dd2824f178c30882f32a8629640938a7c83132e9415b8be082d3134460440cf803e00b40988135019e05a435881e9200600640c483d906c20ef40d682cb0f624e240198277047252d20c4c5e30c2205ac1799543216a2e4a0b5c6110306464c6fc8b9282d31ac40f483d90c2203fc4b08a1502c753042bd83ff17dd03fe1b090a71c362f3c16588651fa230a2067c13103d204d4016801f10ca4dac06780fe82970f540ce40cf8bc6184417995430c6a2e9c4b190ab0fba033a07fcc131852177c07f4135805a00643cc4131803218b40fa8011805a006400f88650e861e640088ba7021b24845cd401180321e640088c29099e302a008c74307b2248408683af0fba) (ReplayFast.packedGroup 6 0x2e7420f83cb178e0ca415e881e8527182c05c82db06062ccc013822102120934053829305e22f141ff83cb17ca107c62342f1845e0af45c1429381720eac2f1860b004e134484d811b12ce107c49583cb0e6e0ffc205938505e22f02110c109049a009c05383e70756178c5a68b4f16aa1344267909b0526046c5a0896d0dd2037488b8917053628ec5a287bf270a45241108e4485e315ec22742db83ba0b6c0f180b90756178c16c860b004e2f8c5eb872309a2133c08d957d172a1ba45df80dd045e372a16dc0b90bc620cc30582db06e6302c178873506a10dce2f185152136107c1e58dd717a10b6e5ac8515169902e60ee80b9049e1d0c604909b12da245c16782d383c62f82167c2bd14760abe5c6822f179d093e42e80270a6a093c146c8b705f1093e0138861055e2d1c5ef85e504522f641468bbf049e0652146c109049a029c14642af804e09d433c896312da233448b93e31476042412680a707ce06bc29a82b7086a2e4c5ce828d88164e1213ac2b71682082606e870d0786436a05cc1dd03c6291405c8be118521d0c0c0c515181102e601380b917c62d640c081a78af636c46dc4181804e19e44b1896d119a245c9f18a3b182a2f44a0e8ba7055e375205cc0270a6a06042bd80b9298606561ff8bd28173088c08480b90bca14545e28d8f080d06060c08b470cf2258485081090282363c725418184460f3c1cf8825021202e40d485e50cf24604967896312661c6c46690892a3a09ac16d837c81732d1415b8d8f168102be5b98127184902665e68b33179d009e00980990c22009c0ca81a7015e364c057802717fa0b5c0d380990c22082431a954312c6465c5cc40af8022009c0d380990c2202bc5dd954703d21faa057c193034e21940d381e90132184444d8027184a049c5e784d90afa0b5c02589651126259c4c48963119a28245ab8a072a3a02bc6048181045e265405c8b8c840b301c5998c08832702640c980270c22004c0cac01108c62ed20c9c011004e0b5c0d380990c220f640ca8baf177a064c1ea8c7d11de2ea45dc896106ba4fc20cac0270132184423481a703d2069c0138099022206545fe8b4b04da4fbc5cc41958c22065444d8b5706e62e920cac3d90c2209c4a138374820730a45998c26804f069c43081a710d6069c04c8013004e0eb460e8c190bc20f5426c8523095a2e7c3ce82b300f32f241178b86804f0264013814b020617840c9828c804f069c04c8079184e06545ff80990c2223bc4b2889312ce26244b188cd0afa13642f08011177a28340d381e91b1e0e0c5ac8c0b15ca5474503822f0302009c0a980af171e223405c4079834e01e404c81a700962584896819480f307a403c419583d201e40ca8205184e2d545d182d304e906565ff819517f508162be952112c24284a928b59040a2e9a146cbd118fa2f320d3c011059e0a345ea8bab0132184444d8be1038e069c4778961214e3a043908e4a851b004404c8611051a1184190cbaf06422eea230c28d013218441cf846301b2118404c8611073e0a3423180d908d6226c5e7446b851a0264308839f05ae08bc104863512da245c9a9834911362e32146c099079a00443088013051a2ebc5da85e109b223bc15b8a5912c22e4407990a71b1e386c5d4428d81320b3c3088013073e11ac5fb80d917861c84146446b8412178404c82cf00220e7c308863512da245c9a9834908d62174618446b8e4208bc67842cf813218440098011059e2ffc60e8be3177a17841e6839f01b22f4426c889b056e296461485c7174d0b3e04c82cf17aa178401c42cf80220264009848705ae11ac5d78bf702060e7c167890d26a60d243e2449d860e3192167c2cf28ca0cf40bf4487813211ac081828d0eda01e436c446b813200442f0846b08e724845d8446b81321844009839f08d623bc15b8961198e2e7c8968bc888db4a8c167817f056e36b2235c099073e082495185e107aa209430881ab0c6a12b44b090a7059e18e40bf8541067a247ca32847b17890b4e16982048133004c008809908d62d9c5b68b5f0c16226c5b9846d10c22dd2236c46b16ce004c5b6860b11de258c4b090fb214213642f0837916d111ae0f1809888d310c45ff44638026118c1d640998022004c04c846916ce2db45b18b5f0c16226c4778b7312da245c51d8b610eda087a234c1dd0131117e5ec831b86062f8204cc62d03ea01e40088013035e0f8c084809917562d0c5d78bb50746136415b860b1722551cacc8bbb0e3610d4a6f824d17790266084801301322f540d38b470c16226c477837317c225845ca8d8f06e242840a4824d0281026600980991d8e02641468cd30c1623bc1b9896312da233448b8a3b17260af4117831a813304241f181af0026026412688ad02f210d418f845f08c1118e44d8c1a88c336ac5e1445f91360d4e5368bce8133566438d839f06a60262218c89b18510d4eacc83e302121aa438d81af00f2004c31683c31b1e10d443c81db0412449c2df94df22fe21143a98352813301e4218809905e213145ff8a2d17f90bc66058a2d1811026600988ad0c6a537c4b0896317fe30745068c29181643ec46690ab08f60bc40dd81b91076232425c8099005e054c37886fd0eba1072218c07916b210c4a6f445b8c52220c43d44518afa2d5221ac2711b1e1372218cb4b098a)) (q (ReplayFast.packedGroup 6 0x24cc64a823d16a222b4ac9420f83ba093c0138a3b056e083c11582091725083e5e48721173d05ee0568127004e013c05781dd0c5206bc00c882d049e00345ed4127813202bc093822702f62b8c1df92a912da245c51d82c1057a3764540412780322a0c06f80af07d6006416c812716460d346de4127815e013c00c8bd50bc22a0c2728ae3255225944498963125e15f4056801b17ae049c0548a331c75049e1e281af01de22cc3148ac702c2196444040ad809e02bc00c80ad004e07740938209056e2d041148b9c824f2f641148b46815b0264057812702f602b20c6cae3044d05ee1f58226824f02b400c8a8328ee2f640938ae301bd049e00c84e50622054475c80df85722e52056c2d9003218b400983bf05f2169c056834b09e6409c1b7822f06d102b600c8013120e0e1c230896511260be45ec8765041e27b46de8bbe809f006431681f5024e013c10280ad043e009c0bd80df09a2063206fc0af078a009c0bd849b01be2454499834b0c220e7c55481790c6e15cc763862524321f1c527417b8c22037c48a8933162a39f2056c0af078a02b41024127809e0814057832b043e08140278127015e15f4305834b004e0f344a48274824f081402780af004e0f14a9a812702f6087c06f891512664aa411ec4d1004e063626f8ab682f7182c0a8823d1cf9049e1e280ad804e036c4d1404f815e0814013811100322d8c4f9832b172a0e9c0938bdb02f62d1c2f2822917b22f5c268909b12c6259c466892b2a3a06ec0a8815702a602b41ff894717a615cc35c82b3009d05ee3128027015e0b6400c882d035a0f145eb84d102f6452c24d8481149e246c33387731a160ffc8a4849513ba2f4c1b48c31124905ee00c8027015e0f14a9a8bd709a2054406d86250c2227cc316947717b218dc2ef876502f625844b182ed177e43ec49e8b7d0fa235e428c871b0b7613e425f84b901e6106451185ab0acd049e00c8205015e18b40fa801916c6049c5df8611004e0f14a9a8151047a2f641e2953502c222940c6423d8bbe08f458a432b8412009a191cb9526522d1a175c42d16090b0e28b81670bfd03fe0d5860b01ea03fc191847b14a60dec29f88ec840b006419540af8c5a006443d40998032523a028d0f50033006401381e303d201441da80dd04e200b4430829d0dd2219404c8b5f17762ec430887eb1161026600c802700a20374161951b076a0f6c416827107360b1414b8201053a1ba443081e90e8602645aa8b57168a0d041d587611079026600c802703d2014443081e301ba09c41da829d0dd20b0c04c951b07b620b41cd802d029a0ea40578625038502be09b8c1b1162300a04cc60b040a0eb404c8e67015d0b0e1ed82af8476113a028c86110ca014410cc01117222eec2678bb080a3006401381e900a2137c2688be5180e2d341ff822918010816268820480a300640f187990c2211fc00c802703c61e640f48421174a28246128c0916ae0ffc5f785870d720acc02882ae81232e7c60d84cf1805006616188611cae02440ef80190586006c142860b04320ed462b863512c62eec8728b42812302444308019058609c453f82eb17762d7c5d880f50b8a1ba437b8e27175d0bae00c82c3043229fc00d82850c16315c31a896112c6429c5dd83b521ca30bc70d8c53045e0afc61e42c390c20b0c00c83b700222eec5c88e0b03be2d0a161c861003200445dd8b9114fe38045af401990c20062131c2d114e909461758d628033219412881df08c62b8c305825100360ed42088019295a13c42308963119a0b0c61283ab2a8e439413142c396660b0c1d640198c160ed4234801909ca18d44b18c2521ca2d52234c27123ba06bc1da80ef0c520b641ed882d0c5a2ccc27292a912c623343a183ad0842547450385fb02a202a42f3844f0e92053445d4463882209440ef874307e610d42318c07264a2e8a231d0d50ec226dc7f9893321362e6a21acba5264a3022208c86110ca10d41dbca7d08d22a4a128c86110ca118c571860b076e104423583ab16660942235c0af179e08bc15f8b8c876f42dc1db82d907b620b4231801b15c63ae40728271026e34d487e829705e60d8437488bd10ca08cc2278099167602ba231c86508c611ac272847f0c221e6223fc5e32a8618d42c58ba288d729f4234c4cf1511118e2c98ba485870b0c5fe44618c16548449f8634889f09c41da90fd2a362caa21ac01b08220a12210cb57184a08a4609441195262ccc54843f38e8629dc5ab8b5513f22d321d6cb5716662d521c1c09114fd0e0698993e31aa90df64668a0686eb2c0459c4373825e0fca178cb3f03fe2e12149c5bb097102e60ee80b900220bc405c8011176202e40088b4305262eec3f588230bca06a44f581090c1614d4013862d09a2133c84d851502362e444b08963177a1ba437586f52b32250c46690ab049a0e34948920902f200bc1b98bb302aa1c24294875b08fe10721b9d0e50702388c210840907fe147c8d994310b510a4e05c801105260bc60f18baa852702e40088bb10bca426c28a896d177a245c42e8bb92b3a2ea439080c1856e2e4205cc1dd05b618a441680b90bc606bc01382930212078c5eb8b4701822ccc267909b17b22f7c5ca896301ba108458b85a10822124c09d429385b602e42f1860b021209341818b3304420a4c60084cf2136) (ReplayFast.packedGroup 6 0x60206dc0c1031a05940f48be10bc6077401cc03916c5030606082b702ca009c08180db158e029c88c80c1002208240c6860f17220bb45cd839f067e3af2081c0c102ca009c10481030bbe39f2081c18d01820594013820901d7145420340c182ca009c0ee83c50182040c0c6860f03d22d8c5ed83d501d62f5c8bf85951242134496587230e0216c44e189a914d222540bc82ba820706340b280270c0600440f480b9032e05a45af8b6316e6088c0818b61056e0b0c5ae4169832e05940c680270c06004400c816904d2127416181a507fe0be42bd824f0bc619da17cc30717dd09a60cb8165031a07a45f085e3007105a60cb8165031a009c301801103d2006427e82cf093a0f740b481a504d239f20b4ccd9005205a2167c01108be2eaa0cbc1650172009c0f4820900fa059401380db031a065c0f492a3014e2b1c88c82cf004e082415b82ed84722e4a167c239177d093e12787ac832f06340b28027041207a40cb85df1cfa2f620cbc011032e39f413482b7073e2e42134c979049f11b44b04197817203aa0c6c16503d200645f1818d18522fe400c81dd16ea18440088bbd03d22f8c1cf802704e2389c3748eb3023506360b2801903d22f8c013820917f1059600c8a9502ca077c53c818d1526178c4908a88831b030443581659506063400c8a9515060e0c1118a811bb62a0a060c0c1032e07a41b540c182ca065c01381e9002208240608baa832f0e0c0b2c165003207a452240eb81d62d8a0b2c165009e065c544824f151a004c0ef8a7905e64b944e289330c6e0ffca59424f952208f63cd8a8905e63414954419795162a240ef85df124229e20b2c19715c605920cbc04f032e2a0a110c7530de508665ab93e31825083e6ca8e7718cd08165ea8e8517bd065ea068a9083272b8c59841858032064c4198013050a182c2f18db5081e0c4c640417b82f64f8a0bbc1770032064c0098b5917fe2a54043826882ef00642f285e118e905ae9a493e282cf00645ac415f8afa2dc2081cb6b06062d7a06cc01918522ef49858c26813300640814091803217942ef8c8080cb00645ba4051919a0ea4a8e8f1d1329013e54a80198022006200dc3bb042608cc3858ce88033026402782190122013c04c805107ca0064084824d17760e94138810900ca009c05c8bb1176a183426884bb0332046c488937c8033024413d8111009e026400c8c5700a22eec5af8b43176205dc84d4019809e026400c802700f2086200cc099009e086404c805107ca013c00c882d0c5a006c57182710782182c1908eb91a6a07dc17c83608133014404880270412013c060409180a2013c1608a7e80f30f94416860302ce05a2028c0191756013e028804f02be03642f18099004e02e40538109049a0244a0c816b2136258c20f88cd21560af41e581850bf634e403c4185981a06645e3416b9806154c6004091813203642f1815f00a2024402787e1169a183484d91eb044103660af804f10ba036204cc0910131057e04880190c5a07e40488019168e0144314804f004e02e45ed87bd1c0a21745f0941917b211142ca83ff0a02065c66141378f4e06144fd41278bc6009c84d8ab718010366048874318123ebc167405180a202460af81dd026e20cc0af8027009e0b6406c812702d6059c048412781b204dc2f1883302be009c30180db024e013c16c882d07ca029c0b48799012218441e686250f7a09f473e872912e626b44db90a71266072c7158afb0c6a05e4079857309864c642b6813b06ce276c94c40d9826e20cc0af8027024e0e7c16c860b040a059c1ff8799079a036415b860b024e2e4c5cb822f0af62ddc1a489e282cf0f9430180db0782145c4598cd921b6059c961802125cd081609b83030c16057c0138603024e0b64416823d07c239f40b4c3c1041e145a09bc15f004e049c1cf804f02d221740ee816b16e6306c09b80d906a505a60af81dd024e093c102815f004e180c06d8127009e0b641e0851710ba0a2c5b9816909fa306ca3f86250f7a0af40799171171a0f946ad4205824e0814127c2ed0ced08f61cf8b6b01b22f1a102c15f0172182c093839f009e21745b9816909fa0364a3f8bcf01e617fa0afc15f044e049a0afc1270582057c11e8ae30c16006c102889b05f22a1a11ec20515c6182c0af8303049e0b6411e424f91362fd20afc15f0582049a0afc04f10ba2a4a093c12703ba057a0b5c7bd0c4a06b44168501229616542b38481090629bc3b791190d4e52a4a9a415f80320bb40af816b049d057e00c8127004e036c1e0875506220eac0af42ed90ba013a0b5cbd7099e2e520afcbd709a2438c08d4127835a013c41682050c52049c3de8e050026057c8a584450b2a120c93a89cf0915057e027885d024e006c00c816b298e057c1888973136e27fc5eb4127824e0064483860b040a013c42e80af05da0be4188831b9bf22e52188c04f10ba093a17cc6291d722bd445981611e1a2204513814885db0064027885d120e182c0578b0902d62c0c1d584d11202046a127c01917c1049e00c8907009e081442e80190c160b640578127047b0f9c41683c11d72083e1388d3506c1049e18d815e815f2f5444d8be0809f013c0578019024e2f7c1958d0882f7233471f4127809e0064056cbdf05822a42027c0af009e02b4093817b004e0774127820f122a))))) (q (q (q (ReplayFast.packedGroup 6 0x233450380a915e24ca473b852515c643f4442870d178505ee435817b00d62d145aa91591d9e27120bdc06b2a5a2a92098ca8314762a02017c1610c1e005c0c6817f0bca0ea43198963119a281ca8e802f02a604c473b860f26521794319896121f6428443585fd105601ac316819709ca06945cf85011c9a07cc313934d173605ec2ed41a597461e6c86e8b9a832f1794035862d15c6032c1df8bfb10921c8c5f9413190d62a44307863312c243ec2fe882b026229e40d7823d151a1404313934d0bb60bcc0bd8a8882ff005c0c6886b040a058430785fd105601ac5aa84e50c6e258485090fb02fe2d4428080ff035e189c9a685db169a05ee079847902f505fe035879b21ba2d320bdc723097d05de0cb8b4682c306140b0818d10d605ec035801915c619e4281817717a2309c4b2864b068217720b0c185031a05840bdc5e500322a545d384e504290586035862d019605da071c0190c162a549948ba6819720ac386809181c607ca00bc06b002e31fc048860f0c66258c4b688cd122e032c1d48a072a3a4f8c0548219025a031c9ea8e0f0dd2565c5ce90fd0c2d032e03580170122032c5a740e3835e0f7413883b521fa0e6c07180d105a256aa065c06b18fe183c3198963119a21fc10c4091802e0614081809111aa26e400c8a731851005e03581610c1e032c0bd8ae3044606941cf84851bfa05fc48a85df2a5a24cc00b41a582c2183c065817b04462b8c03581a50bbe54b462d83d32b36258485092cb18ed06960b080cb02f6183c111806b168a2d1c997820e82f706940bd867905ea25820d2c06b034a2584134d0a1049f22145a241a580d625e4acd8aa08197058430780cb034a088e571806b0bca18cc4b188cd2a3a4f8c09693291739083e4358b54840b01ac53b4197873e01ac0bf822f0ca1032e0b0860f019606940bd8a8b2652065c5ce41a58196065c0358a7700d63b320cbc27111c1040e00c810282c300640b088cd12c62c2c31b418d80d6523a0b0c161030a0246571806b012200641c08a94830b01ac0b3416180d600645ac810382f63052065c06b002631b406582850c1618cc4b188cd0206004c142806b04320c0c5a78a8b1cee2fd2081c06b00321cc41818184819701ac63680c10c1e18cc4b0896321422334065839f02fe0d2403d888500d6006408182c115f205ec54d4103845e0b0453d40cb818201ac636860f0c66258c46680cb00f701ac571807a819701ac63680c10c1e18cc4b090a1110a032c5a28a811cee2f0a065c0c1019621ac03580130c5a169c1df809509e63f0c09682bf045e0bc45c540ff80d642da065c06b18da183c3198963119a258487d90a105d6083c4f8817b0a7a318a060c17700d703041608103019603fc30780c109ca01ac2f18df9172655f43918b9a80d703fc03580c10c1e040c0b081df0301040e065806b01fe0044060811115c613940818bbb1752178c1e98c4e820703040888ae300d603fc307801909ca040c072818d0bc60eac08d86350dd2258487e90a102810636060811115c601ac00c8be118ca351a081c60f05ae18d44b090a1110a2f3c44d8bc28197040c06080ff0c1e01ac065816103be1e648598b9b1bf230220c0ca1316e5058618d8be08197032c008816502c22eaa0b2c3dd01ca0aba0b0c0cb1d720394060811115c60f7403580ff0c1e18b41678be103ee22cc0b083ab09ca3c3408d93a90dd24e1494a944481970304160806b05ae03fc30780c102220efc31a8963215605940658de317c1032e0b2806b05ae03fc30780c102220efc31a89632156032c16b860f02220efc31a8963215642cc2864165818204441df806b05ae03fc00881651756148c102416584e201ac16b80ff0c1e030408883bf0c6a25841ee80af284e077c5b9889b16cd032e0ef80ca80d70304160806a81b714545d8406b8182044406d83c501fe13940cb81650302077c5df83d3034a081c0358bd90bbe06344cb41a5977e0f4c00c81410f4a271425689330bbe25ec0ca8bd8830306040b2c19701b6059406080ff0022088c0d28b5e844703041f580ff05722d748598bc52812301a102c1df16bd06968598bb0832f036c06083eb057e0ae46ee418d8e462f5a0afcb6325462efa06dc0c102220efc0af80c10222004c10380ff0c1e077c5ea8bd70bc2036c72f415f82be059643592330181057e0b280c10222004c10383bf01fe0064316887903be057c9518cf51799057e5b38b7102be52fc5b0416582ca06060ef8169803229120b2c0c10222004c10383bf01fe05941588cf5174608bc1598b8a82cb03040888013040e03fc0b283d716c505961ea8cf5040a25dc5fd40ff803203fc5ba8e9102070b0406040ff818218440818019185203fc6fc8ba681ff00640088bbd020630a41d580ff018209c471386e909ca4bb2081c0c1003203fc1f582b9174d03fe308801900222ef45ff8431003203040888013040e2ffc2f0861109b618d44b0896321f6071c088862d03ee178400c886b184e03fc60540db92c2258c85090fb06f103060b280c10206036c2f181dd16e5036e0b2810302d2036c28a818c82d307745b4410382d2063406d83cf0182183c0b28011004e040c2d885e317760e7c1ff84271812290415b872301e62e949cb85ff13f9040e06d80c1020606320b4c18d01b6030427e8103860e) (q (ReplayFast.packedGroup 6 0x25bc35592ba812f006429a857d0a063a1c5e684e52a7901ee035845100f601967538b550b0e0ffc5a44039802e0ee441580070ae600e4307806515c602640598601017600c424d809681772a3471794748167004c1df8a8d26462e7a04cc065002e0ee441580070ae601ac75385fd00f6126c0be80978a0203fc0d781990c4e176c90c84810fa6332203dc01316a1019601c860f002e001c035862d0a6a15f47438b551cee38bc5fd80cb174500e6003802f803228d47c283ff0181005e00b818d004e08240178065031a0264017c18d004e00bc00b860f00d62d1c2f283a902d200e403d8bdb0b9e0ffc0a882e7049501ee2f2806b0c2e06e446590a1177e4f6c5eb40398172057a017c039005e005c0c68027041201962f280ea807306340178017000e01942f28039004e001c2bd819480732f6cac0803880cb01ac31681312b4d00be0c68027041201ac5a3806b19a5005e0c68027041200645fc8be2800f005c017800700f620943078065035217941d4863312c2025c05d80b307a60b1c967924d0e3609ac84480c68177183c2f2863312c623349f190ab004e0064073816d12324f5416d918117b22f6c6428bde812f01942f2807b0c1e18cc4b188cd27c6281c4b3898912c20ea40d48825000e00bc00b80270412025c05983d3058e4b3c926871b04d6422443580ba8167078c5b0409780ca179403d860f0c66258c466951d02a24f8c4b6891712c242840178017012e4cbc4428a3b17be2f642e78bda812f009c1048ca280cb001c00b8065002e00bc003807b012e183c06c83d300d62d5c0598b4681b3183c0358c5f18b20f3c059c48513c5025e035806501322d1a03dc017005e001c0c283a90bca00645e88b751816078c3068be3159624ea003c02f002e0444003809700f6044404b83d50c2201ac5a2874316ae18cc967935f07562584663871b01e60c745a3826b2391025e30881ab0bca0ea418080970c66055c0a9896112c6040c1be407b802e001c017806b168a02645a39409041d001e308802f002e009c0358019000e059c2f283010c66258c6148c15215601ec2fd80d90e8a3072003c611004e044400c8209030a17941d48301012e18cc0a8815702a625844b18bd1141a052c5d38c15214e23349af949b1c36281c0038c1d0b9e0ffc7598c2705de2fc2017c017022200bc30780b3035217941d4863312c2258c4668a072a3a4f8c0ab81530206045c0bb81e3018f009c5b980c70dd2038c3cc41778222183c0d485e5075225844b188cd140e4f8ca8e815702a6040c00c816d05b656045ed8a0f183505b65b18a0f16e5045e00b8111005e183c05981a90bca0ea4319896112c6233450393e32a3a055c0a98103004e082408b886b003201f416d95811d91045e00b802704120444017860f016606a42f283a90c6625844b188cd140e4f8ca8e815702a6040c4b38989022e078c05dc02716d62d745b883ff16d22d9405d87230d720a1c39e4117802e0444017860f016606a42f283a90c6625844b188cd140e4f8ca8e815702a6040c4b689170032045c16d958117b628fc8c04117822e2d8a081d0a1214e20941ea8e63276a4c1c45081fd07f102ce00b810301660192071c0dd21f9019603580648167040c059802f0c1e01ac0b6802f0166038a0b6c35d28ca25843a18632826356040fa4103816600bc035874302ed02ce00b806b004e08245a0822f05662cfa04cc06b04ea009a032c1e3167900be00b818500ca00bc01385fb0bca0064614807b183a0ffcac08c0b17e20284703863305ee309a03dc5e5003219e405c896316ea23348558559140e39644ac8be301521ba487e8ba6805f0614017801680cb005c013820900322e9c1598dd4805f040c00c8c15183a0c04ac08b74802f005c01780650132183c05985e50c6625844b190a1119a42ac098816d044624640bd828500f617ec3a28215152105ee00c888503f64cac540416d8c1e1794319896121422a4c5e79329110a2b8c5d241318c1e1794319896312da245c4b090a100d6006409880e727aa4604191814115c5039e5f08bcf067e4602059c0990c1e005c017806b02c2178c1d580c70c661ba44b188cd215620e43a980b315c60a1403d85fb01c616549ae894b008a05b401180e700d60b245a040e38c1e05842f1817e816700bc032809902c2178c307863312c24284035824e8133005c0178019031a06142f281970132088c0718285002614042ca85fb0992258c247863280cb00bc00b806b0c5a06340bd85e500ca183c3198963119a42ac50380b3044634b43bc81a526522e641ff894b172e13849f441a5a1562bf2059c5e50c1e18cc4b188cd140e02a41ee8a931cee4ca40d24065802e00bc0c6817b016617940cb822301c60a1400985010b2a17ec47c84c923420192111cae3076a1f9c33c40b38752179405980990c1e031c31986e912c623348558a07123202a454890fd042b4ca45d1409981322b8c00c8a95184e4f745d340b38bca0f740cb860f0c66258c4668a07152602a405980b5034b2e941578bfc832f0064614417b831a05ec1d58185018e0244102806b1c050246374806b0c5a024437b8b4a82ff18cc4b190ab123201ac5aa417b805e05860358b56806b09c41da803504761c2c048d571012100be0b0860f005e0634435817b0bca18cc4b089632142) (ReplayFast.packedGroup 6 0x168a482cf020a163416d9021208e413439b82e12092569400242db859e18a441681af05af124c27742d3800e05820a4c76b0f55032612683e7105a06bc13890c12706433c0648148859f078c003887685871c8c05741c1a7b6070215dc1e502b5086e4318bec832f086c4ac41578e7241da0a9d2d719d9033e067815310d22e920a9c013027e001c0ab40cf85762d040678833108e0fa40f08876819f2d7415d8b41019e0af40a981eb045e03aa0a9c1eb032e4a8c0a940cf87d2241c95182c1019e08bc56842bb85760b0c5ae835b045e519446589ad25220e344648e5902a202a43a986e9239e0c3a161cb9f17264a8c5ae42bb9b8a07940fd40cf857a033a101c14d0bb505ee08b820302f5039e05c81df01cd0ac61ec83b30596157c1854299802602ca108c65f270d0186061806100124d5c1cb838500061ba414c8210855f0e540148308851b16b49644275827e1d7c08b426d857207ea134c2b703f5094606e819e849f004c0bf40db81b60adc075424b843a01d211ec5f1111108a65778d510e6a1cec8434079811e54e2038c02d00f1001e00380708447001c6bb4215800e30da107c007197508160038b6e83f7001c5d041cf800e163a0e0c0071b09069e0038dae834b001c60741a3800e37420cbc0071aad06560038d9e8327001c658418d800e2f720c2c0071a7905fe0038bb682fb001c6b6417b800e35f20bbc0071b0105b60038a0082d7001c60b4169800e2f2a0b3c0071845058e0038b5282c3001c610415f800e307a0adc00717d5055e0038adc82a7001c6a1413f800e357a098c0071951049e0038d4e8237001c6a94117800e3572086c0071711040e0038d2681ff001c67c40eb800e33ba073c0071935036e0038d0681b3001c69840c7800e31a2062c00718dd03060038c54817b001c64340bb800e348a05cc007189102d60038d2e8167001c54740af800e3012050c007199d026e0038d6081330f5430e84d7137e236445081cb0f2e109204bc271289e436a048c613109e27044e19101112a0a4c2a240878ad2210c2b5407b905e20c43354075800e01d2035c66d05060a1c7c4404f8be20e94411919f268a2ab44c9890d121e1bac37b88cd2522055c16e924d0136031447588a8809728840e5403f82d64eda01cd0df276d00be1e685f10746467c55481a31219009e0138d8712d640f43f6908e804f1d4c4b4896b20fe1fcc81f401f9ad204740928f4880331894209401781ea073a009c00702b500465538374800f004400f800703c6005a003c013000e2d7c00380190bca11ca00bc0070032005c2f280db1755007e0138019003e00bc0038e0b1721009e0098019003e00bc505818d000e2b8c1118099175d007e0038bbb0026183c00c8007005e007c017818d077221ac009860f00321794003806b0c5a2b8c01380cb0e1a025c6b590db0c6612bc054856e804f1794003804b175e2ee44b180b5004d00be0038382804f2334aca8c7c803f38bc5c84019800e01ac5a1401780322ef2009c019177a001e0178039283217940098027002e001c2b9803f0bf60ffc00f85010992258c093804f0c1e137c31a404f8032426c605401f804e0064043804f003e15ec26f866f1cce0d445cf86e901c6070200fc04f02222fa405c801f05f209b45e993ef172d013e00c8b7e807f00bc01c94190026300400c8c150c1e179401384d1099e14547338b9d00622f6201cc02f0026005c2f2801918523024490851505a62dca018c6e901c500be00b801302c200640358b590c1e0eac2f18027005e00c45a484df0cde046c5a086e9169a038c28a8b4680630ffc013402f8bc601ac5a789731a5226da009c017000e004c017860f006200e42f2804f012201ec14280a10bf60ffc3a289631bfe00fc31a40a180f62b8ca0c8b9d264a300203dc57b0c1e026403d83ff1c162e5a04cc57b0bca183c05083ff0582139404c8bd2814314d42f2860f0c5a0b0427295a70133201431a40918072001c00b8013005e00c402794190c1e024414285e5151617ec1ff8745150a132c54440918a6a5354032c3ff1515013e549804f15c610d2027c53502c500e6017860f002e0584102803915c601ac6fc8b4080730eac2f1860f00d637e427282c102362d0431a8b4712c202441344031805e005c018804f1cee00e416b860f00d60efc05e86350582258c8cb80ae809f005c01780310072183c44d8a8680732ff473b8a928063183c0358b5711362d2a017c007003203040c2804f032600640d34013802e001c2b980650bca00bc3078013007202645718285006217ec280825107fe1324a5989630c6a37fc2708da2813314d4146403980ca00bc00982290afa161c571803901320ffc3b094b31fe62e5a04cc435152500e6035842115162e7444c8ff28027004c01c828480cb01ac1f940399d0e15f473b8bfa802f005c4358007002e00e4013806501321794104801903c6028405980bb07fe332c2f28111027e248431a84df17c902ee0868b5c816700641ff8f848133179400c8a3503c652144908a2a80cb01ac003803900ca009a01cc01710d600e203dc575173a38bc5454039802e0f64003803900f61794017809715c600c43078ae30176140405986010bca20ac2b980ff035e189c2ed82f30902120c31a8963119a54740a885330816461c2588f0d2676))) (q (q (ReplayFast.packedGroup 6 0x7c22a94890872090412480ed1a6e1fd408e84170a1e073c4a9890305821cdc1aa8d191edd047622984a90e6e3dba076c0470d5e08dc124811d0e763d3a01ec1bd248a00f41ff8dbf01d908f61388c9900e9086e434800682ef086c0bb832684371cec399902c8413001c14c4033806617dc14c40db800e21dc01680da83c703240fa41d5883603fa0dfc1e9016503ae15c82bf01d500460088a8c8247048c7c582831f31048e14082871ffd047e08f8f5f02463d0a08fc125023e3e4a0ddd4950376131c5ef41bb869e0d1c5df4115822a04740918f80833706340c9c169067e05fa050c477014203fa0c2c1e3000e21d20bec1f902f702cc03a818d07d60ad40fd4171877a2bca0adc5fb0be20ec446690ab099206ec72c85d1153103fe07f8bd302b6079c0ad8b6502f605c466e8a8482f7219c5f8417183de056a0acc2b7121a243c853804a81ff0adc16080ff02b605640f58a8482b3056c42f8b4902b205c44878bef0be205ec56a8ab104e20af4560817d15ce16d4867417d82b62cd410d417b82b22d945a483a326a610340ad802d2176086a0b8cb4917de05640b881a916ca05f41e6817a82fb10340168bac82f74f540274171a15623243a98e590dd2274456a8ab1161a012c853890d057a3ad45088ac1067a51c4573404b8c360f340258e2a82b30b040ad81e5150903fe07f8bf082af0d643d9413f88164cea07fc6b300ea0aec5b280ff03520e8c41283cf17ca4edc4df8f1d0e460adc08890a5135203e407b848917de08245cb40ff81fe056a09cc3a5079e0fb4486861d1552243c46694830be237940cd413182c605fc0ac81a480a3014432e4117829a279a07fc1eb169103c625988ec81cf0f944d340d983ca0322063c0c703f6081408881af006a01d2063c11105c5031611e8170801300249a640c380c644f2016c02d00e90306061817d07460302061c39f0752031a05dc161016b001c059406b800e07e2030c13103be2d02004c3b900c200241ee82a113ae01ac0658a1b0b8501ae1ee882b077201841fb82a107360b141178dc301e2030c11783b900c220ac1508dc3016a0aac1dc882b00120f746e189d707360b1411d806a816b0ee497d860100e901ae1fb81fb01e207cc0e383b900ea260c084866b00d6126c9bd8af701ce03fc05a88cf0175030e0048fc9047649848b4867b1b8e211407685fd00d62d0408b8185119e046a05ec985004d028616d82e705c20bac7b34037801e1cbc0ab401d83de00260f4803702ce00244df81e3003a1e5c45090dd0141002606183b504e20f6411c8c3f13ae0b4c00e80092156036406083ab2836031407186e90e1620dc3e18761017903661da90e505a5030e0f1801d006e0b4c3cb813f040900de00e885310a21f443df882d045e00dc00483d907ea036409c827125ce030c198413992a204341fb8af702720dcc12a817b0d7605de39a903a81b34b7c33d93f501b104fe0b181fb02ce394c4ac4037801208bc01b80f182fe04341a6815e806f00240f1820505a600743cb87bf02fe07a40b1816727aa5012019c5f7000d00761fb81ef003a08bc06c823b07ba4764095844f00e9007611c83f50066007401b822f03de036608680b9856607ea01bc3dd04e230fc97189d70fd100ce01982d1004a029c03a4033a69e07bc00381e30e360f740f48009067608bc15582a302f21e3c1cd89d7105a00a46d4803705ca239c019927315ee043201bc193135205da019c1bf1c2607ea004c3dd07660b2c1ab81e903de001c06c8151027e56341178239049a0a8c019875303aa215c05c8af7026600dc00480f10f62275c3c491b2849b04fc11c81e301b21eecac681ef000e0d5c16583b307ba261c9ca8cdb10e24f240218009056104fe06c815103de001c0f181e906ae0b2c1d989df07ba08e419c82af130e093409f8b41026240d4233875301364ef4432802504ea3eb408d42af81b207bc0038357076621441518033100221c2019c23905960c2c72e803281b3036435683b305960364566835703de001c11c82ce81b30ecc1ab82cb061a45ac15781ef000e078c4ef83dd2b1a08bc11c938f26ae47e43d8804d27120a8c9ca88708173036481a80b8859f0b2c1ee82af22d60c349b6947326ae1ddc74d424d845e07bc159810c8497164422e83332575063e1e0945682131c1c732410583f20326167800582120014082818f019207ea0c7c00502d20bc40bf8109049a05e418f4105856e0bc2002c2f104d2001c0f18109049a063c08292e310f60014179813b010a092a179c4e900e90bc60f1818c85df38dc72c42ed8dca12aa175c2e7087a3dca173c2db05c2111c21d8f6885c3112c224843e85bb246c21742db8882528c2268443208d0b5e72a9024852b2f845d5876917b10a3629b85391fd507762f89442832b0f3c8d641738a0214240b941498ec20e9475a8aa9051a243a081d3d3233d00160578005059e0f9c31492d7020a0424117824d0da6063c06d92e31afd0016167800502120ca412640db8206036a002c005059e1efc410800708b620b40d7810903ba0a8c14a824d066a0f1c40f8103857a0632002d581059e207440c8811057613343df800708b61f842d280050836065415e822f0205001628782cf020a163418a8629105a211c15d81af000a0b5c8279047209a1cfc35a86b70291) (ReplayFast.packedGroup 6 0x8f40f5804f184a167c10c88cb2142218c60493b71851013e03a81eb009e054c2d180790dd205745a785e9126e1da44d68c2b168a218c06c8b59225a2cf20aed4191cb226b44dc891714762f1c06c886316d644b460a415396aa5064608404f83d609ec088859f0b222d5460c81e516e210145e683cd03520b64027822f0f2905160a28bdf02ba36ea0a2c64500ea037411e8be103d62d1c3b0903502a250645ec83ff000243544d98893135a429c3f089f32a3607945b18409018a2f8c310814517b642b48a58a631ca249d45378432828b01d406e83ff00ee188427581e50fc23a0408c83e1028a1ffc0a9833d22ae04d45eb415d83d62d1c11e8be1038e01d4275941917b2167c0ad8863137e23645f193071cc6026438d80f317b6445c1ee8e80828b037431084eb10a21f243e78d6723121c2c2008a0300f101b6281806c80df0514037414f84ba097c050414980ee417a048c11903aa04d41ea879b0e4602420a2c1451fd242120a2c5390a6e3fba07fc6bd01fd04d626680fe824b161407f411f89c603fa08ec44901fd04662bf80fe821f15dc07f410b888603fa084c44d01fd03f622580fe81db111c07f40778d7203fa023c077008d036e1a293a281a70d2c0a440cd87b2113a061c61f049503061c98324806700cca5d40bd8be20672010c3e50041020e43180bd01060b0405940a5898216e425e408390ca0634041822f0149020e43280830186030416980c9022206340c982151046083c1f6890d03fa0814057815902c5030e13e872710ca001c0c6826900e21232052c2bd0219020e052808306b6218c06180cd26d60324107820902c20e9419e83ed121e42ac069945f056e1ba40fd82ff00e9034e2f481a4819b219443181e30149030e43180bd90ca0632052c8630531020e431829910c6020c92a886504fa39148f180da810704d4431808301920a62041c863053209f492a8e4510ca218c05e827d0556219443191250c4a1ef40528083045e036a041c0db010608c488f85710ba21424a72802501a638e205ec6c901b502962ca80cd014748642808144813f1edc33a4077851a3f9c2a1907e80df41748298fdf0ada14ec483886d0509013634f8422808f3f74828853b20b100f6711820c804f191c050401394921f2c8c593190906336a005c00b008e00a489284530026009c03a86af046e01a42548497094a04ec75580b300de0092013c013001600a40238f39224a114c357823700d2092401382a3055200f405980c9027601d402680dd014e07d44a583b3291500f603a8047224a0924009802705520a8c034803d009b00a471393a9065a252a01ec6af00d210dc00f868d008e475c0148f39224a114c12480fd0016004c1178027055208dc01e804d0956176c1b3855d0a0e26f44408e4503e22a245408a7d14ee2a5443681971525013624c8481090604ec39584b110ce07c201ec273043a12c41b38499027643f40f8402788a608a2009c047224a114c12482ab04521abc923803d253a129424b8e7f01fa08bc15082a70556002c01480471e721a34357804d23f6009c2e4801300ee08b4148862a80ef0b341829308804f129424b80470052176c1b391710a0e2b9438581091296009c53b8a93150229f454a8197151101be21b801f06cd017e2e09111095615ac2408cc8809b15742b181c280273ce4034802515ca0294059801f0bb5002e03a80471e721abc11b912508a6002c03780690026180c026817101460a9c013404d802600a4023912507fe1a34357823708a603f412b800b023e08b402f90131d71009e1de83050389004e014868d008e3ce43578237224a114c005806f022201a403b894b0026475c00f80270bb610dc2408483220619ac01281d703a20b541508304804f00a4023912508a61a343578237001601dc4a5801323ae007c03785d1004e0d9c9234027808e1abc11b912508a6002c0378069004a042c01480471e721abc11b912508a6002c0378069004a028c2e080771296004c22a83ff022203f412b824903e20ecc1ec804d10de21b44338e8312fa1f5c0138bcd180e2e8c5aa8c25032e309a03bc029008e3ce4892868d0d5e08dc22980fd04ae002c08f806f0222084c02f80230146029403b85c10e160a443a7839b07b20f8c0f8407788a601bc088806900ee076400f81f280ef070c2ed912f0bea0ed40fc405f9e721abc11b845300de044422a8069004a01dc02f917b021e070c4b782ab045e43f46b389e51861017e229924700dd002e08880471e721abc034868d0052002c04f802500ea017c749807724da45ec21b40778a12142c0618a3c80bf011c0058075093212a4034809f004a1abc34680e51462252c76d805f2612053c061850b05421b9a00fc6af00d23822005c0fd0d1a011c79c86af046e449422a801f08a6095c12482c1057208a401e800b1b7e095c01481fb172a0a8c154822f076621b41cd8e8310de44c405e8ba28017002c023868d0d5e00f494e8499094e01a4116821d01ca148403b89e1086d01de08884370c3e190201ed12500570ffc03a401f895201d2005c0fd04ae011c3578237224a114c00f84552912044421c8241049203b408c81251f6a1fd401e8fa70016143c73f8fb6801700ac0e7894d12a622e4453807700163edc68c815c81db03f412b80470d1a1abc11b912508a6)) (q (ReplayFast.packedGroup 6 0x5f443b403582360324082803502f5046e0b280c9020a00d40bd8876820b041401ac1df0192058c0d7813110d600d40b58160806b02cc0d193df1c16069c01a811a8263077c0648163053204c40de8031001205820dec833044640d2035c1d520a10016002816502f601aa0d5c82d0c52176a0cfc5f50631064e253892683030c3c575882882a71d846db414ba28e494a07eceed01fa3c1a094c1eb1699032e0f58b40815b253c217885a81370e8c1d08b4080d7026c03581608137026c42381630be202b40c68071040a05fc59a815e815b20cc0b2409b841205940fa406183ee02b40658061056606aa030c861036a02cc04d806081972184435820902fe08140a5815f281205a2056c3eb00e9001e003815f02c605a40d288c702fd001e0038163034a05fca0c8160800f001c09440159d8227a4721400d80ea0ffc0b281e7030201d4314882d035e00540068906802b06040a9884700e205940f3819303aa02b429a8015023201dc32380ca83270e245eb418183ca05920b8c03b1ce5059642380710c5220b40d7807510f6005c0068165108e01c4064887b03be058c0d2816b853250640bf416582c205940f28a9282cb05840f382c117c1005600a894f1c91032e8228fbf208d019671081f08063005c0f681e700622d345b48065173621b4604886701234fbc0664065802e064c00b8031180607b45a68065181225642f889ad136e428444b888526262f1400e8a8880cb21b400b4031802e00c403281e703da02440c986f904f60ebc39182b914f2077453b4091802e219c00b806503ce0334436818080cb07bc00b4031802e07bc00b81e703da01d401880cb10da0a14437816514f229dc5488a93212601940484165802e079c0f6886f10da0a141da872321662cf45b88b7312ba43944df40cb94fa42cc5ae40318326005e06581690062058400b81fb02d61be40b2820504da02cc0f48163114639620b2c6f903be03640b18b210165032e00b81fb003a05c2018c01703f6001c0b84017815e05ac03a801702c20824300800710c21c34435817f02ce057c391882502ca25740ef89bf02c606a41d4803102d20f4c16383410ff100c603a816110c2059c003816503be032a00bc16b002e067c018801d02d100c603a81e902c6059c44289bf215600c472c419f8166067c11782bf0219067e00b8167015e05940ef8163133205a20b2c0b32166081200bc27b02d602bc03a81bd01660a6400b819f02ca058a00bc84700e2057c0b487a3016601d40bf87610682005c10281df02c6074c4d081a507fe04620dec84700e2057c0b581e90192058c102801d02d200b40bf90d511f633da0cfc1b5018d064e43380cc803709c41dd8e83003506060c08a9280e303344318070817f02fc5ed8bbf16c655a45ec40bf843e015415b8b9f017e2e4a038c0cd00e22194134818c80e303340cf956b00ea21740b0820502da0444038802d10ca058c0c680af02b2467c15e8193035708bc086419f819a218c06680d9016621940cec2c1031905c615c80b2819b03345f18cb902bb052c5ba81e502cd052e0668be302ce052c5d3815d047a30a408882bd171e08bc0ab415d819a33520a5c0cd056e2f8a066c0cd174e067415c8a94819b0574374817116ea01d40b3886d185207b45ac8e59135a429c0f78a951816186c07a81cd22da052c054823b019906760f7816682e3079c0b3415d82ce21b461481ed16b20ed487e90e5015223641c688d5137223240ae86e300ea038c54a814b1cc2302a0aec16710da30a443789df184e1d845de415784e22a540f781eb17c62d646058075152a03745068159057a3ad45c790cf1595054e08f8135151105161d28839136626e4479891705d20ddc1f640df844e037c54141399d7201d2093c24508ea14ec29b8fda820703940f840f985820afc5be40d581ca01d205bcf9b1e8a04247ce409b813642cc093409d80ba49ca03cc61f2295014612380512046150c81b40518a720b5a027c05105b2013c03c81ef028a44b4465890d135a040c948407980a2013c16c81eb03de051411782bd167d01460f58079016e07ac03c8b4300ea0374028822f013901e603c805101aa08bc15e8b7881ab055c06a40f78d1626fa06ac07501ba027616583bb2a3609c406a826707ba2c6c14b40798be20ec40f7807501ba2eac5eb82670dd2223a027c61d108e052c0e3807509d607ac16c807913de2d140629419179a2f1c5e281ef0b3e056c04c8145137e23640d081cd01f2013a03cc3ab05b218740d5882304f601e42f881ef028a28ec864833f1856243472c939715761d743b390a703fa0c7436d8697013a073203cc1eb00f202de0f78b4680f307ac51d890d21424b945a6405180ea037427581eb00a201e495180b716a22d545a1859904e2433c1a187b5121a3ad205bc3a521924a8ca8d80750bea396437485c122220a6c535868d016e2ee45da859913ca002c2b340b7874a432472c86e911921d4c1dd829d04d60e4418e88cb121a4a4475a815107e101e60f58b4517520eec5e290e5137e4b92028c61d07d21f841fd8b45175204e419e819f0375013e0f5804f018a02dc5a2404fa60e22841e7807509d607ac0278051121e28ec9728bc480a31a5c0d58823215625cc03c8c01169e03dc39285f100a2232203cc79700ea056c6f5867c809f) (ReplayFast.packedGroup 6 0xaf403e8b5b01ba288a019c00503de02bc06c807501e610040198055009a45c40ae80c516c60af45ad40558c7e0012019c0050c7e001406a80af0d9a07bc03a8033130621cc11793a122e100ce002807501aa02bc20086c500f6100c57283ff020e55e407981ef03d60364335850b038600cc066885f22e246243cb81a11d1a054404a802d017e01f402a8ec91c6223644668531056e2d045d28189173900ce00280d5015e1b143668075018e0ffc05c812b01e607bc0f580d9108e21cc11e803300fa252c05d898d214a0b2409185371805035600280af00ea031c05c84010d8a01ec366840315ca03cc0f780d90bea187c28483670ace12043cb891b02ba21cc4c6823d00f9031e22b80ae818b4a4c060c00503de0302057c005018a1a7469f871b03de02bc42380b901b201d427585f521061cac89386e50956035c06e94c900fa08bc1ea861d109a271446f80c71d9217bc64f8e80818f001430f880701450316062800503de02bc06c80c0815f001406680710c4202ba062c00503de18fc05c80d900ea13ac0889125018a04d45b48bd7056e0af45cd8b83047a03746bf822f18122b24027917102ad0316831904b02163dc433f86d4818300143918b6917ae0adc5cd823d009e302205dcb9f173a2d045d181ff172102ce0f78004815f0f9401740438cf60134351852724c21c5c1ee821b1b42010a04bd18f000901860f580048087025c38840218272001401081eb003207841e0827124e20a5c0218060812f19ec341882080430014119822f078217e40d68097015e008405987df1d3219a406a91a52286007c31e863b04b6096405040b3800a0f042fc81ad105a188410180ee804300140f0822f03d602bc0d08097046600841188019016608d443192711ead02ce002802110d20f0413890db0bce1b8424b870e815f001404b8233004221a41188a43078209c43db80b3015e035486d85e70e16338a059c23300f61a14ab840af800a187c1e085f9035a176c1b38173046a54da04bc00504660084118822f1486078404b859900ea001430f85f9035a3ae42c0911f02e64c642ed4097800a00841188a4303d602cc04b859f0b46023410b8414812f02cc04b8021046609c405d8217018201ec03a80af1c4d02ee00280b3012e00841198869078217e40d6826104b220848a18ce90d060394387807b0dc202ea060c3c100ea03948a1926504b60282059c005012e008443483c104e217e40d68257228633a407280b30182053c00f8b0e8183001407285f9035a18f45874097845e08c452183c104e206b42e885d3029a0e6c1538b27028e04e2010c01904e2008403a898f10e50086002822f03d60f040f081ad105a0f94077814d065e0084a9b80970182031c88b86450189031e0028621105a34ca04bc0050c4220b469991708043001401081ad078203bc1f2862110be20b4118822f04e234d497f8235012e45c2010c005035a0f040778621045e008475c92ff22e10316002861f0bf206b48c181210bb502ee31f85da8173191400240b58e76049a059c0050b3e168c0c340af800a17e40d684952065020e0028645004d018613892c521b5009e0138004803307b4002401780ba016416f4005800a02d409b8165000a02d40b081630106057c06380b902fe43544d690a7002e17c41d8882300ea0184102816d042a02cca0c80c5034a059c1ff850100ee02bc30d801d02d20b1c1a083d1249a054c0e581cd04d615cc0bc80f30032472205cc005016a020c43882d902c6001405a81610762020c0af807500c2081405980b906be09440fd89590df226b44d9916d214e224c054801d02d202bc1e8861b0396073405e80f30a1e1d7c511839d00ee1fda05cc10d000a02cc01680b88107020c00280b3003a031a041c08300e200c442380ba8107058c038816901c6020c0fd40e3800a02d40b08197015d020e00280b502c217c41d8807100c2081404186e90586510a041c075000a02cc04180e3017500f657294330079059600281be81d70e941e783ed272e243c2d69090819305e490c40bb831a02ec1d280af000a02cc15e82b702ce043430c80eb0e4626fc4e3891703f609c40648c890426066c9cb40c982c64394acb83bb033502ee00280ba818f07d4030c005019202ca003c273096100160ce80af000a0814003816110c20182003c0af000a08140038061a166059a003c26d033a21940af827b000e05a406380610339001e0028075049e1d841d58205015e4e0414f88d902a242ac75c90d502c500160ce800510c20592002c19d002e077c12782d9000a001c28080750bf6058c1d481a902d2189c0d780af02ce20941e993db137e42ac15c81fb14d605ac00280070a0201d42fd816302c221c446485950442272a0b5c2c700ea21ac38687f90682057a09bc87710f604c6423807081f7184c20e8547026e1512075d3b70381018600b806110e24bdc07d822f04a603aa090c06322050186436811103be018208ec509230503f633f90ec81db03f40768ef3021237ba076c11d01da37da07ec0fd1be5041625585c1263212040909182806b0f2c77c402f8cfe17ca004c61b005d001601a8009045600c40028009820a21c409881df020a00240184131831a04c40b5817b02624d8a0b5c10510e904c60c28105806a291c01881048237482c71441058192)))) (q (q (ReplayFast.packedGroup 6 0x81a063c089018d035600984aa810f026c04340d380a6076a024c0710f4a2a02014c3b504e20a5c01490fd0dd20f64734804881971404a7240c98cca197c7249189223d031e04d8cfc818b004c0d990d88187026c69f80fd0d4103067da81091e9500160828004817f067c002406f80de001205ed183000901e603c8004803f007c00240bb8186001204cc099000902ce22e8004815f256c002409b8c3e0012044c591000902162ce80048103165c002407f8c420012036c85f0009014e3118004809f0784002404d90da0012025c8670009010e0f380048073139c002403390d20012016c86f000900762fc8004802717d400240098c8e0012001c0050006004c42381ef00e2002400e80770099007600280090026211c03881ef009a0014004801d00ea004c0f78003006613ac0168bd7026a0014779827b00ea17d442f864517c2417c37c8125023241a46fa8bd917b608444b881510fe214047168532805b0adc004c005003a004c423807103de000c004813517ae301c5cd823d181217c406c8b69166a00b45d84009800a004c42380710006002403b80ff17462e2c07480050026211c038823d184a07bc5028bdf180e007408880388013001400e8013108e01c40f7811103ca00246038ba317be2dc4502823d057a30945c5803982b200b475a822f18610026002803300ea13ac0f2801d002607bc001803916ba2e6c5ca885f0c8a2e9482f8125001100e6002803300ea13ac0f28ef3002607bc31080030bea08f4322905f024a046401c8be117b22f6c3f8802d07ca2eac3b0906d1c4a32d442d4039800604640928013047a007415e803916d230241e6802d1bca2ec201cc02d000a01d406e823d0bea00e45b98b5f16d62db42f8834b0ec21fc40a28497040254e201cc0050746188403a861b00122eec6098c1b171a0d2ca1f8aa914c60322004c3cd0c360e8c2f88de5001202f495e401d800a004c423807100ea07bc001803309d617d401c8135003a01845a38b4116aa08f406e951b00ee2d5c15e81e50c8a2cfc59e905f005a50fc092811916862d3c5a880d30fe2298c45a401d800a07bc0254013800a07bc002801d01b205740098043009707ac70b4013800a07ac0094043800a007406540398252001200ec00501b2057400e80b300722da45eb804f080d00e600280b3003a0ec40ae81a901b22094001803300ea13ac088813500721be402183cf276e1cdc4df89c51e3a237c322804b20be056c0c48b6a808700145b1804f172900e639183b10be2510c72c803916c5007600281ef01b2007403e823d16e50076002807509d600cc001815d003a06d4040804317c208bc0028bd70e4604d45df886917be01dc3ce906b21de41ba021c09b0cee101c00282b7045e2e4c06d8869174500760ae861d00ea08f406e827118122f8439190a507464e5c07982bd067a2e3440f90cf179e0cfc5dd4013800a08f459e804f16ad000e0028645000a00cc03a84eb00260214044807f003a08a40978003047e029c3568497004a18fc002803d02ba00cc03a84eb03de07ac11486e903ca17d402188690422445c1c783c906ce01b44e289c711be245c05d80c100a6565c0758b5680a70cf41fe805280db1fbc965810080a726fc4e290ab11be02ec8ce8490808700140dd836d02ed00f607380048007001403a84eb006600741148013025e01fc04280a707ba08ec01282ad000a0e64374800300ea100488e850b0c7e070a00ec0050026022403f87af010a01d4053802505a206c400e82a905461aa4275840108b2119403d839b007a014c099804280a700140d890eb0f92142ca1988630c42001403a803309d6070c17e953900a6455c39c873b027a003c82a90790a6e2e1a029cba3009b0adc5ef4043800a1aa42fa8fa905da19aa01ec00519b60472009c005006601d427585f50142100c200801f0d5e49940348f3929ea00f4021850700260aac9368a230f5d010e00284eb0bea19c433586e5032612aa01ec00524ca007c019807509d617d411484a9092e04ec1b38ae48067001403a84eb0bea00cc34e804301ba00f4395912705d900f60028043015e01d406e84012a3600cca26862110c60f948f68e4525be288c428803d080600143108ae50a16070a01ec0dd1446100411e941507fe1c6401e404380660aac00280330e3602bc05c807501b213ac0f780430d9a19fc5118457095201340ae807d21d626a4983822f02f227144c2856d11be01b4007805301773a045ed40538ada0adc39c8127173d01360028075015e010c51180330cfe126431f944d1c8a08c400280d70bea03144de4043815e115c00280330d3a1c6c05780b901b201d427585f503d607bc20089af009a01c443188690e5601f489386e5135212ac0bc80a90ada3b24093813d0e722cfc8b68b8c806702bc03a80330d46010c06e91171446014c1ee823e8087001403a80b9015e00cc05f840103de02ec00284eb130609e4439924f0d9a010c15240bb800a00cc351807b0c7e02bc03a80a70bea19ac05d821b24c2288c11880d709320094062d34f051102ee002863f017601d405c80af018e00cc05f815d03de029c439880f100e5174a198ec9080600949518239194502fe002863f0d4613ac2fa917107ca0ab41cb8279080211c48d28499027502ee00280d903de2d8c01980af00ea) (q (ReplayFast.packedGroup 6 0x2f7a013c09d004e00b45b84027805a301c00ac007009642cc0664011835a0042003c00700e9004618b8020801f000c02a8131081220b4280914b018e031493684810142391c16e8a6f0119001e001809901de001c892800f02620044003800f01320fa400a80fd0f1a392400194c9008a03740f840158172009c00180350022001c0098ead0d0200540728eb90782046c04980e9051500560078007007602641f48014806b026400783e90022001c05c8009000600d4050808f1d5a0a6c0b88102806b015436b802f04ca0dfc1c594d9052d004602a8007001e00dc01a86d7005e0dfc1c5801104ca0a5c2548642802301540078007006e00d4008878d1c9201fc05c80a30caa000c54680b901320fa410581a100a100de007813100aa02641f480b9001e001c0088037007e009c1f280ac807f000c54680b91fe200242059195024e011c09a8077164900de02a80030166486453784330b1a032472480d8806b04c400740118012001c00780b9026203f442a88511ace102c20482dd002100560018e7303e1004600180a12032445a003c3ff00aa003c0038d67080246240368010800f003c416806d0262001c4288859002a10047224015a866410c38c4007801e100401a8037000e00547248048800f00d40038497001e004c0708048806f000c04c800f006a001c24b83e9002600dc07081f0806f000c200800f1c8a02e4428806d026217543a3850723da2a342959265006e26740374035800e1c14200800f00da06b475c915d23da015400791890023026400781310006004200aca632601001e02a80030802003c098806d0132001c6b3918900232a2c5498a91006a2a02003c003001e216420180390022001c00a812100c6192406a40158022100c10e842b24c9001e00a8f0d000d004620180371e1a004201bc00f0172100c0988039043a016c1188d748023000c04c83e900c9003e0668037009e000c0078a89013200440018723074a276419e82b7276e0f3c53e8a770136505c53f401180062a4a007c00f07fe00dc0858099056e4edc4e188951382440430c8723105606bc007803f01e600cc0018037001e29f4139840b01a6000c0bc933b270a2a340088104807f000c09a83cf07d20294083890708f201e201bc049001e000c04c80371c3203ba01bc0210115003e001809907d2033400780df013200840018a8b151229dc01f8a7e801f000c04c808b001e039487c827e801f000c0078036811703fc04c400f8006003c066808b01322a24001804f14ee0e8c54893b70e46186415b80db137e4e5c53e8a8121560d2c138810901d629fa045c033000602640278a7715162a4ca0c82b714fe29f492a808b06c62a2404dc0f7276d003e00780cd013604040858003035a02641f482b712ea464c53e83eb00423444439409b801e01260018037a52e0262007c003001e2a3405c83e30136012401b8b2f1652043c09a81d50012411201bc037013102960ea93b70e46270c44a80a4806f000c544805500062a3430a83a3036a0f8c09a81d5276e1c8c15b89bf1382270c4669101112a029425c80f30b6216ec0ed865929ae06e40bc80a9025a151c47b80cf006d0126001804f14ed003e0018a8d0132013c0078033009229dc00183e90746033430a92eb032a26fc19e88cd15162a4c06f93e30d1629fa024c00300920af40018dd8806f000c802400f801e02641f488730006015441581af01320adc53e870d07860c5c1b890db0a9e0344131400f800602641f48873007206bc10587d900220adc53e864b0e1a003c01b873921d643a481883e304e2347c3c8410b80062a22035c05500ee00bc08c80ad00d5026600180991505021602a882d010a01dc01780ad03aa04d47688493208d02660258003005a2a44018800300860334026801914ee2a4c53c8a8925ca26fc85580990213000c53b8a8b24a62a4a083c1351481041609a81d50526152a080c00314f103fe001822681df0adc53e40eb905631aa069c0551251015e02b805901a5032e2e980ca800b004c00240538a02014a074c2130301006e1f2801a81cf02049d540e1835e06aa06ec01d031d032e2ea811680f7015405c85d3066e01ea05ec00920bd027e5e38bd90b122d3a04dcfbb0d1e034a046c3ff223210cc728929a80a7014c062813e80d3000c04d801705be01d40db8509017200b404f842b0852100c200806901ba037a034c00301c222040f840178006206c89280b9001202840498365002e241c01d808d00b2202c03440178006206c89280b90012028401d8017011902d60018aae814f000c6a5409d800607c2045c00300ea002c53d405f80260c642558cdb00be1f4c98c405d819602f200fc7191f8d002e15f8003003e002c33f8241005a4982005c05d0016020a03fc07f29410176001805c80d302d4023405d80760904045401f857a2a0a005d1250802007c22b800b00721abc33580dd0902090402e845515ee00e400984010806499407180a701bd010602a81c2803f44940748003224a00e493f800b013a116424c8401008209041218013003e499403486af29ea08940718367110219249d481f0813b090404e80e681d3020493240e7a4fe002c57b40e381364eac215807b1b650376009866b0e16550206cceb903e1017602e87a881af01ec200800080cf019c050406180c2) (ReplayFast.packedGroup 5 0x1e5c4168023008e186c0e488db220200bc01d84f90a9200ac08c402f88f200bc0118047005a05d2017c02300560752010c04900a2006401780a500ea06b42008a63004247b401e402f8016002405c802f024a014e01a8bd8805f005c01983e5005d0146024807507fe003e00b806d0a0202240d680c3001d012601180650199011600580a300ee02e405e400f8012003a011c023169a006401fc03517ad008e01f8c090046018c5cd403f809a009a011c023004d00ce00580a30291009e0da81c70139008e025804d0122302200bc7e10017009c021803517be00d4013804317ae00d4013804f008601240288075002e0ffc01f802300a617b492a8059001600cc3668b7c806700cc01c80b9004a01a403340238802100c01c801301720254022816f24aa10a422b80230cd61204071405380660ffc013804300a640d494888cb214201c4033829527b60d6c5df40538066014a01fc027006a012403a80170802100c01983ff002601440278043035e02d4022803f0a120f8c786808d00ae4d3410e84b100b609dc065836300cd014e013804317c1005e03a81af0002005c03c848100a6272a00bc01700ea014405c804f008600cc02e806797b22f84a0c806317562e54137925500ce002c1098b7c80cf01c45ec8be1177e50649ed8bab137e3e44187405da78a050c8da8509010d01660c88509201d011605c8143008a0172028c1c7015d012601a8027038e02bc0198049004e010c01a8be1008601fc03a800d00a226fc0a087b9001636f2028c0b900b101260138035038e02bc0138043006a01240198be08093009c021807f006a06bc033838d2522012402885ed0be2018c41181a90c2627cc5ca8bd9077613ec0aa8073137e270485587e311da06248808e5911922efc23e86f50eb603ea039c071108e34440a0406780c620cc013804300fe00d446588d5214226e4464875300e22e541ef829480b300240ad4027806a009a020c1270ada01fa01fc0b9012e01ec4f284810075009601c803f0142039c201855d01ae02c4012403f80b2019a001c0ed01460154020806f0902000c05b808b018200fc039872c80ab015450c400380060482062c003051d02c602a80c4815b000c0634007822a001a017c055005d02ae07c8006814b000c06f40a3823e001a04dc05501450266001818a8127292c003408f800651ba046c0551101022e9e0800680ff000c483406f80aa49b2032d0b3000d018e705800680b7000c84a40518156001a024c0b1000d011e07a8006807f044c003403b80aa176a01bc2b9000d00d61608006805b13540034027804e0064016800307de01c2016c0270032))) (q (q (ReplayFast.packedGroup 4 0x1d405280ab006a013c036801b001a0a5430b8095003d00560038011006a2d8a003c043002a023c01880070112492c0188007010215cc0224015802e00c400380810ae600543c68044802b00441ec8043222e00dc5ae40078022002c03a8019002a00740218b3d004200e4025804d07ee2da40668b73000e00b41ff809316d606243f688f48043002c008804316d201dc0518019167a00540268b7300960334391803705de2d7437490fc803b010c00e808f0132005c0188009224a028407e809b29910076008801500ea0fa40268043015e2dcc1ff806316d62d74a0c802916bd0056008804300ea2da40168015003a2dac1ff800b002e175403a803100ee030c2508ef2802b0044021801516d6007605480110016006459e804d02962dca00ac07507fe00c428080750026126402a4005814e00e40408403000a0344037933b0a120232002c005017e4cea008c015004e004200ac0150045004601a80490022012c5a340118092008400e800b00c2006401180470c36071c00881a10076072446d8053007a44043cb92f28023006441680110149007600b800b004201840248023003a0f8403a808507fe01aa00ec02100c2012400c81ad003a071c0d0803b005600f60058023005a00d45df87a300123f9201dc183005f00d45df402b8016) (ReplayFast.packedGroup 3 0xe00880028027000c00a801192de005c03a800105f602d420180250119000e001800f800e00fa001c017000e211c43980410006003c0038011000201d404e807d16c2100c07284010e1a017a007c007033200ba001c011000e002c30c809709f202cc0208825062a0f4c3ce884b1e06413c4df8035015e06d400181d1013e3ee42f580f0800700440038b628003005c00086a31a7d00060058011000e006405c800100ea00cc009812502322dac062809d0a0202b40078003010500660058017000e02e405180190066049408c80c510e6001c03a80a5015600d4892870d06e22f6423780ba803306bc006c007002e)) (q (ReplayFast.packedGroup 2 0x8a2000c017000e005400588730c961c34aac80050001002e0098015001e00b400640038172004c00a800f005a0044006800b000e005401680cd0f36000c03f4011800e0044016803e802302e40084013835e0052008d067001600442bc800100ea0ffc0038052802300540d78011001a0332008c0130189) (ReplayFast.packedGroup 0 0x750012001c0528017000e000c00588730c961c3400089ab1006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44473 : (runProg 6 (evenMask 217) (s44473,get4 s44473 0) p44473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h83 h87 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s44473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3079 128),Z7535,(R u1 Z3 1)⟩,⟨Z883,(R (R Z4101 u12 12) u76 76),Z883,Z883⟩,⟨(R u98 Z1750 98),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u109 Z2363 109),Z6018,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z177,Z3319,Z7823,Z177⟩,⟨(R u24 Z1107 24),(R (R Z4739 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),Z5177,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),Z6360,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3586,Z328,Z328⟩,⟨Z1348,Z4848,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z5360,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z6620,Z2768,Z2768⟩⟩,⟨⟨Z530,Z3800,Z530,Z530⟩,⟨(R u93 Z1485 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z5646,Z2253,Z2253⟩,⟨Z2988,Z6890,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3102,Z7697,(R u65 Z25 65)⟩,⟨Z928,Z4219,Z928,Z928⟩,⟨Z1786,(R (R Z5049 u12 12) u76 76),Z1786,Z1786⟩,⟨(R u109 Z2411 109),Z6076,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3353,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 (R u83 Z1186 83) 87),Z4761,(R u87 (R u83 Z1186 83) 87),(R u87 (R u83 Z1186 83) 87)⟩,⟨(R u98 Z1963 98),Z5207,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2604 113),Z6394,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3647,Z366,Z366⟩,⟨(R Z1382 u19 19),(R Z4877 u103 103),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u98 Z2170 98),Z5397,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u56 Z2793 56),Z6656,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z561 u76 76),Z3860,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2282,(R Z5762 u103 103),Z2282,Z2282⟩,⟨Z3008,Z7017,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u128 Z3198 128),Z7725,(R u98 (R u65 Z68 65) 98)⟩,⟨Z989,(R Z4523 u103 103),Z989,Z989⟩,⟨Z1826,Z5078,Z1826,Z1826⟩,⟨(R u128 Z2478 128),Z6146,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z268,Z3422,Z268,Z268⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4789,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2002,Z5257,Z2002,Z2002⟩,⟨Z2662,Z6526,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z415 1),Z3715,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1417,(R (R Z4906 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2205,Z5448,Z2205,Z2205⟩,⟨(R u49 Z2907 49),Z6713,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z712 80),Z3883,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1534 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2314 109),(R Z5823 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3033,Z7209,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R u128 Z3294 128),Z7798,(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1025 83),(R Z4627 u103 103),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1852,Z5137,Z1852,Z1852⟩,⟨(R u113 Z2507 113),Z6214,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3467,Z291,Z291⟩,⟨Z1322,Z4812,Z1322,Z1322⟩,⟨Z2048,Z5311,Z2048,Z2048⟩,⟨(R u113 Z2713 113),Z6590,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z3758,Z492,Z492⟩,⟨Z1452,(R (R Z4925 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2232,Z5502,Z2232,Z2232⟩,⟨Z2959,Z6832,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4055 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1592 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),Z5964,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z7370,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3084 128),Z7540,(R u1 Z8 1)⟩,⟨Z904,(R (R Z4113 u12 12) u76 76),Z904,Z904⟩,⟨(R u98 Z1755 98),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2382,Z6030,Z2382,Z2382⟩⟩,⟨⟨Z186,Z3324,Z7835,Z186⟩,⟨Z1114,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1114,Z1114⟩,⟨Z1924,Z5186,Z1924,Z1924⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6370,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3595,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1354,Z4857,Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R Z5374 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z6631,Z2778,Z2778⟩⟩,⟨⟨(R Z534 u12 12),Z3829,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2264 u12 12),Z5669,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2992,Z6948,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 (R u29 Z3125 29) 45),Z7706,(R u1 Z36 1)⟩,⟨(R Z932 u81 81),Z4247,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1799,(R (R Z5056 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u109 Z2424 109),Z6084,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3372,Z247,Z247⟩,⟨(R u87 (R u83 Z1192 83) 87),Z4767,(R u87 (R u83 Z1192 83) 87),(R u87 (R u83 Z1192 83) 87)⟩,⟨(R u98 Z1969 98),Z5217,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6502,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z380,Z3654,Z380,Z380⟩,⟨(R u83 Z1394 83),(R Z4882 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u98 Z2177 98),Z5405,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u87 Z2831 87),Z6664,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3866,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2293 u76 76),Z5776,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3020,Z7084,Z3020,Z3020⟩⟩⟩,⟨⟨⟨Z88,(R Z3232 u64 64),Z7771,Z88⟩,⟨Z1003,Z4543,Z1003,Z1003⟩,⟨Z1836,Z5083,Z1836,Z1836⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3430,Z276,Z276⟩,⟨(R u29 Z1267 29),Z4794,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2034,Z5283,Z2034,Z2034⟩,⟨Z2669,Z6572,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R (R Z4911 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2212,Z5457,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z6737,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z3975 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R (R Z4996 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2318 109),(R Z5835 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z7285,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R u128 Z3302 128),Z7803,(R u83 (R u65 Z130 65) 83)⟩,⟨(R Z1041 u88 88),Z4655,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1856 98),Z5143,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z3495,Z295,Z295⟩,⟨Z1329,(R Z4830 u103 103),Z1329,Z1329⟩,⟨Z2069,Z5317,Z2069,Z2069⟩,⟨Z2734,Z6595,Z2734,Z2734⟩⟩,⟨⟨Z504,Z3762,Z504,Z504⟩,⟨(R Z1462 u76 76),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2237,Z5592,Z2237,Z2237⟩,⟨Z2965,Z6850,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4063 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1606,(R (R Z5015 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2335 45),Z5988,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3060,Z7380,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3090 128),Z7544,(R u1 Z14 1)⟩,⟨Z908,Z4123,Z908,Z908⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5039 u12 12) u76 76),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u45 Z2386 45),Z6046,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3331,Z7844,(R Z191 u76 76)⟩,⟨Z1139,(R (R Z4748 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1948,Z5193,Z1948,Z1948⟩,⟨(R u49 Z2576 49),Z6376,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z3616,Z353,Z353⟩,⟨Z1358,Z4865,Z1358,Z1358⟩,⟨Z2149,Z5380,Z2149,Z2149⟩,⟨(R Z2782 u120 120),Z6638,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z551,Z3843,Z551,Z551⟩,⟨(R u93 Z1493 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2269,(R Z5709 u103 103),Z2269,Z2269⟩,⟨Z2996,Z6953,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3151 93) 109),Z7710,(R u1 Z41 1)⟩,⟨(R u87 (R u83 Z968 83) 87),Z4265,(R u87 (R u83 Z968 83) 87),(R u87 (R u83 Z968 83) 87)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5061,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2457 u16 16),Z6094,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z258,Z3384,Z258,Z258⟩,⟨(R u24 Z1213 24),Z4774,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1987,Z5242,Z1987,Z1987⟩,⟨Z2628,Z6510,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z388 80),Z3675,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u83 Z1401 83),Z4892,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u98 Z2182 98),Z5410,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u56 Z2846 56),Z6678,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3875,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),Z5799,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3024,Z7120,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3242 128),Z7776,(R u1 Z99 1)⟩,⟨(R u24 Z1007 24),Z4583,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1844 u34 34),Z5092,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2496 49),Z6180,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z283,Z3455,Z283,Z283⟩,⟨(R u93 Z1292 93),Z4801,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2038 56),(R Z5290 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2676 u120 120),Z6578,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z459,Z3730,Z459,Z459⟩,⟨(R Z1437 u12 12),(R (R Z4915 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2221,Z5488,Z2221,Z2221⟩,⟨Z2942,Z6772,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),Z4009,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z5845,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,Z7314,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u128 (R Z3311 u120 120) 128),Z7808,(R Z162 u12 12)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4703,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u98 Z1860 98),Z5162,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2524 49),Z6262,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z299,Z3564,Z299,Z299⟩,⟨Z1336,Z4837,Z1336,Z1336⟩,⟨(R Z2078 u103 103),Z5324,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2742,Z6604,Z2742,Z2742⟩⟩,⟨⟨(R Z508 u76 76),Z3767,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z4934 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z5614,Z2241,Z2241⟩,⟨Z2976,Z6859,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5020 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2339 45),Z6000,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3067,Z7513,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3095 128),Z7553,(R u65 Z19 65)⟩,⟨Z923,Z4183,Z923,Z923⟩,⟨Z1765,(R (R Z5044 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u45 Z2396 45),Z6066,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3339,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),Z4755,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1957 98),Z5202,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2587 49),Z6384,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3620,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1367,Z4869,Z1367,Z1367⟩,⟨Z2159,(R Z5392 u103 103),Z2159,Z2159⟩,⟨(R Z2786 u120 120),Z6646,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,⟨(R u93 Z1497 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2274,(R Z5725 u103 103),Z2274,Z2274⟩,⟨Z3003,Z7004,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3181 u64 64),Z7718,(R u65 Z64 65)⟩,⟨(R u87 (R u83 Z979 83) 87),Z4429,(R u87 (R u83 Z979 83) 87),(R u87 (R u83 Z979 83) 87)⟩,⟨Z1818,Z5071,Z1818,Z1818⟩,⟨(R (R Z2461 u16 16) u64 64),Z6126,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z264,Z3413,Z264,Z264⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4782,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1998,Z5252,Z1998,Z1998⟩,⟨(R u56 Z2645 56),Z6518,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u80 Z397 80),Z3684,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u83 Z1406 83),Z4902,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2198,Z5433,Z2198,Z2198⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6690,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z694 u16 16),Z3879,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z5804,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3029,Z7150,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3246 128),Z7785,(R u65 Z116 65)⟩,⟨(R u83 Z1018 83),Z4611,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u98 Z1848 98),Z5127,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2502 49),Z6202,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z287,Z3462,Z287,Z287⟩,⟨Z1307,(R Z4805 u103 103),Z1307,Z1307⟩,⟨(R u56 Z2044 56),Z5298,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2680 u120 120),Z6584,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z478,Z3737,Z478,Z478⟩,⟨Z1441,(R (R Z4920 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2225,Z5496,Z2225,Z2225⟩,⟨Z2950,Z6799,Z2950,Z2950⟩⟩,⟨⟨(R u80 Z759 80),Z4023,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z5005 u12 12) u76 76),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u109 Z2326 109),Z5868,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3048,Z7351,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R u128 (R Z3315 u120 120) 128),Z7818,(R Z166 u12 12)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z4734 u12 12) u76 76),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1871,(R Z5170 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2531 49),Z6278,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z318,Z3575,Z318,Z318⟩,⟨Z1344,Z4842,Z1344,Z1344⟩,⟨Z2083,Z5347,Z2083,Z2083⟩,⟨(R u56 Z2749 56),Z6612,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z512,Z3793,Z512,Z512⟩,⟨(R u29 Z1475 29),(R (R Z4939 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2245,Z5640,Z2245,Z2245⟩,⟨Z2984,Z6867,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5024 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6008,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3074 u64 64),Z7531,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3080,Z7536,(R u1 Z4 1)⟩,⟨Z894,(R (R Z4103 u12 12) u76 76),Z894,Z894⟩,⟨(R u98 Z1751 98),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 Z2364 109),Z6020,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z179,Z3320,Z7825,Z179⟩,⟨(R u24 Z1108 24),(R (R Z4740 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z5180,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3587,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1349,(R Z4851 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z5361,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,Z6621,Z2769,Z2769⟩⟩,⟨⟨Z531,Z3803,Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2254,Z5652,Z2254,Z2254⟩,⟨Z2989,Z6893,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3115 29) 45),Z7698,(R u65 Z28 65)⟩,⟨Z929,(R Z4223 u103 103),Z929,Z929⟩,⟨Z1787,(R (R Z5050 u12 12) u76 76),Z1787,Z1787⟩,⟨(R u109 Z2412 109),Z6078,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3355,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 (R u83 Z1187 83) 87),Z4763,(R u87 (R u83 Z1187 83) 87),(R u87 (R u83 Z1187 83) 87)⟩,⟨Z1966,(R Z5214 u103 103),Z1966,Z1966⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6396,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3649,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1383,(R Z4878 u103 103),Z1383,Z1383⟩,⟨(R u98 Z2171 98),Z5398,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u56 Z2795 56),Z6658,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z562 u76 76),Z3861,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2285,(R Z5765 u103 103),Z2285,Z2285⟩,⟨Z3009,Z7019,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3199 128),Z7730,(R u65 Z69 65)⟩,⟨(R u24 Z1000 24),Z4527,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1827,(R Z5080 u103 103),Z1827,Z1827⟩,⟨(R u80 Z2479 80),Z6148,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z269,Z3424,Z269,Z269⟩,⟨(R u24 (R Z1222 u23 23) 24),(R Z4791 u103 103),(R u24 (R Z1222 u23 23) 24),(R u24 (R Z1222 u23 23) 24)⟩,⟨Z2030,(R Z5260 u103 103),Z2030,Z2030⟩,⟨Z2663,Z6528,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R (R Z4908 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2209,Z5449,Z2209,Z2209⟩,⟨Z2916,Z6720,Z2916,Z2916⟩⟩,⟨⟨Z715,Z3884,Z715,Z715⟩,⟨(R u93 Z1535 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2315 109),(R Z5826 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3034,Z7265,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3296 128),Z7799,(R u65 Z127 65)⟩,⟨Z1029,(R Z4639 u103 103),Z1029,Z1029⟩,⟨Z1853,Z5139,Z1853,Z1853⟩,⟨(R u113 Z2508 113),Z6218,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3488,Z292,Z292⟩,⟨Z1323,Z4826,Z1323,Z1323⟩,⟨(R u56 Z2049 56),Z5312,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2714 113),Z6591,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z3759,Z495,Z495⟩,⟨Z1454,(R (R Z4926 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2233,Z5506,Z2233,Z2233⟩,⟨Z2961,Z6833,Z2961,Z2961⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4057 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z5011 u12 12) u76 76),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u45 Z2332 45),Z5966,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3054,Z7371,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3085 128),Z7541,(R u1 Z9 1)⟩,⟨Z905,(R (R Z4115 u12 12) u76 76),Z905,Z905⟩,⟨(R u98 Z1756 98),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u45 Z2383 45),Z6034,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3325,Z7837,(R Z188 u76 76)⟩,⟨Z1127,(R (R Z4744 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1940,Z5190,Z1940,Z1940⟩,⟨(R u113 Z2557 113),Z6371,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3613,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1355,Z4859,Z1355,Z1355⟩,⟨(R u109 Z2128 109),Z5376,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2779,Z6632,Z2779,Z2779⟩⟩,⟨⟨(R Z536 u12 12),Z3830,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z4949 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u12 12),Z5674,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2993,Z6950,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3141 93) 109),Z7707,(R u1 Z37 1)⟩,⟨(R Z933 u81 81),Z4251,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1800,Z5057,Z1800,Z1800⟩,⟨(R Z2433 u103 103),Z6086,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z249,Z3373,Z249,Z249⟩,⟨(R u87 (R u83 Z1193 83) 87),Z4769,(R u87 (R u83 Z1193 83) 87),(R u87 (R u83 Z1193 83) 87)⟩,⟨Z1974,Z5219,Z1974,Z1974⟩,⟨(R u113 Z2615 113),Z6504,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3656,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u83 Z1395 83),Z4886,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2178,Z5406,Z2178,Z2178⟩,⟨(R (R Z2834 u103 103) u120 120),Z6666,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3868,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2294 u76 76),Z5787,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3021,Z7086,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3234 u64 64),Z7772,(R u1 Z89 1)⟩,⟨Z1004,Z4547,Z1004,Z1004⟩,⟨Z1837,Z5085,Z1837,Z1837⟩,⟨(R u49 Z2492 49),Z6158,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z277,Z3451,Z277,Z277⟩,⟨(R u93 Z1281 93),Z4796,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z5284,Z2035,Z2035⟩,⟨Z2670,Z6574,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z447 65),Z3725,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1426,(R (R Z4912 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2215,Z5466,Z2215,Z2215⟩,⟨(R u113 Z2933 113),Z6740,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3983,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),(R Z5836 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z7311,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3303 128),Z7804,Z141⟩,⟨Z1042,Z4667,Z1042,Z1042⟩,⟨(R u98 Z1857 98),Z5156,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6240,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z296,Z3517,Z296,Z296⟩,⟨Z1330,Z4831,Z1330,Z1330⟩,⟨Z2071,(R Z5319 u103 103),Z2071,Z2071⟩,⟨(R u56 Z2736 56),Z6601,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z505,Z3763,Z505,Z505⟩,⟨(R Z1463 u76 76),(R (R Z4930 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2238,Z5595,Z2238,Z2238⟩,⟨Z2970,Z6856,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4069 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u24 Z1611 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2336 45),Z5994,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3061,Z7386,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3091 128),Z7546,(R u1 Z15 1)⟩,⟨Z920,Z4151,Z920,Z920⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5040 u12 12) u76 76),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u45 Z2393 45),Z6048,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3333,Z7846,(R Z192 u76 76)⟩,⟨Z1140,(R (R Z4749 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u98 Z1951 98),Z5196,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2577 49),Z6378,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z354,Z3617,Z354,Z354⟩,⟨Z1359,Z4866,Z1359,Z1359⟩,⟨Z2152,Z5381,Z2152,Z2152⟩,⟨(R Z2783 u120 120),Z6639,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z554,Z3845,Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2270,(R Z5717 u103 103),Z2270,Z2270⟩,⟨Z2997,Z6984,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3158,Z7712,(R u1 Z43 1)⟩,⟨(R u87 (R u83 Z969 83) 87),Z4343,(R u87 (R u83 Z969 83) 87),(R u87 (R u83 Z969 83) 87)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5065 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6106,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3385,Z261,Z261⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4776 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1990,Z5246,Z1990,Z1990⟩,⟨(R u56 Z2633 56),Z6512,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u80 Z390 80),Z3677,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1402,Z4896,Z1402,Z1402⟩,⟨Z2185,Z5415,Z2185,Z2185⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6680,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3876,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2300 45),Z5800,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3025,Z7145,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3243 128),Z7779,(R u1 Z101 1)⟩,⟨(R u24 Z1008 24),(R Z4591 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1845 98),Z5115,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2497 49),Z6192,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z284,Z3456,Z284,Z284⟩,⟨(R u93 Z1293 93),Z4802,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2039,(R Z5291 u103 103),Z2039,Z2039⟩,⟨(R Z2677 u120 120),Z6579,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z465,Z3732,Z465,Z465⟩,⟨(R Z1438 u12 12),(R (R Z4916 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2222,Z5489,Z2222,Z2222⟩,⟨Z2946,Z6773,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),Z4011,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),Z5852,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z7318,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u128 (R Z3312 u120 120) 128),Z7810,(R Z163 u12 12)⟩,⟨(R u93 Z1076 93),Z4723,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,Z5163,Z1861,Z1861⟩,⟨(R u49 Z2526 49),Z6270,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3566,Z300,Z300⟩,⟨Z1341,Z4839,Z1341,Z1341⟩,⟨(R (R Z2080 u103 103) u120 120),Z5325,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2743,Z6606,Z2743,Z2743⟩⟩,⟨⟨(R Z509 u76 76),Z3769,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,Z5615,Z2242,Z2242⟩,⟨Z2978,Z6863,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4077 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u128 Z1645 128),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2356 109),Z6002,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3068,Z7514,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3096 128),Z7554,(R u65 Z20 65)⟩,⟨Z924,Z4187,Z924,Z924⟩,⟨Z1770,(R (R Z5045 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u45 Z2397 45),Z6070,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3341,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),Z4756,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,Z5203,Z1960,Z1960⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z3642,Z360,Z360⟩,⟨Z1370,Z4873,Z1370,Z1370⟩,⟨(R Z2160 u34 34),(R Z5394 u103 103),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2787,Z6647,Z2787,Z2787⟩⟩,⟨⟨Z558,Z3856,Z558,Z558⟩,⟨(R u93 Z1499 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2276,(R Z5731 u103 103),Z2276,Z2276⟩,⟨Z3005,Z7009,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z3182 u64 64),Z7719,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u87 (R u83 Z980 83) 87),(R Z4483 u103 103),(R u87 (R u83 Z980 83) 87),(R u87 (R u83 Z980 83) 87)⟩,⟨Z1823,Z5073,Z1823,Z1823⟩,⟨(R u80 Z2468 80),Z6134,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z265,Z3415,Z265,Z265⟩,⟨(R u24 Z1218 24),Z4783,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1999,Z5253,Z1999,Z1999⟩,⟨(R u56 Z2646 56),Z6520,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z402 u88 88),Z3706,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1409,Z4903,Z1409,Z1409⟩,⟨Z2199,Z5436,Z2199,Z2199⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6694,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z695 u16 16),Z3880,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),Z5806,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3030,Z7165,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3263,Z7789,(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1019 83),Z4615,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1849,Z5131,Z1849,Z1849⟩,⟨(R u49 Z2504 49),Z6208,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z288,Z3463,Z288,Z288⟩,⟨Z1310,Z4806,Z1310,Z1310⟩,⟨Z2045,Z5300,Z2045,Z2045⟩,⟨(R u49 Z2682 49),Z6586,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3739,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1443,(R (R Z4921 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2229,Z5498,Z2229,Z2229⟩,⟨Z2952,Z6800,Z2952,Z2952⟩⟩,⟨⟨Z776,Z4027,Z776,Z776⟩,⟨(R u93 Z1583 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2328 109),Z5954,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3049,Z7362,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R u128 (R Z3316 u120 120) 128),Z7819,(R Z167 u12 12)⟩,⟨Z1095,(R (R Z4735 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u45 Z1873 45),Z5173,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3579,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1345,Z4844,Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z5349,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2750 56),Z6614,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z524,Z3794,Z524,Z524⟩,⟨(R u29 Z1476 29),(R (R Z4940 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2247,Z5642,Z2247,Z2247⟩,⟨Z2985,Z6869,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5026 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z6010,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3075 u64 64),Z7532,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3082,Z7537,(R u1 Z5 1)⟩,⟨Z900,(R (R Z4109 u12 12) u76 76),Z900,Z900⟩,⟨(R u98 Z1753 98),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u109 Z2365 109),Z6022,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z180,Z3321,Z7830,Z180⟩,⟨(R u24 Z1109 24),(R (R Z4741 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u109 Z1917 109),Z5182,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6368,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z331,Z3589,Z331,Z331⟩,⟨Z1350,Z4852,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5362,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,Z6622,Z2770,Z2770⟩⟩,⟨⟨Z532,Z3823,Z532,Z532⟩,⟨(R u93 Z1487 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2256,Z5658,Z2256,Z2256⟩,⟨Z2990,Z6894,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u45 (R u29 Z3121 29) 45),Z7703,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z930 u81 81),Z4231,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1788,(R (R Z5054 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3357,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1190 87),Z4765,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u98 Z1967 98),Z5215,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2612 113),Z6498,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3651,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1386 u19 19),(R Z4880 u103 103),(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u98 Z2173 98),Z5400,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2801,Z6660,Z2801,Z2801⟩⟩,⟨⟨(R Z563 u76 76),Z3863,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2290 u76 76),(R Z5766 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3209,Z7769,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1001 24),Z4531,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,Z5081,Z1828,Z1828⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6150,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z270,Z3427,Z270,Z270⟩,⟨Z1254,Z4792,Z1254,Z1254⟩,⟨Z2032,(R Z5269 u103 103),Z2032,Z2032⟩,⟨Z2664,Z6570,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,(R (R Z4909 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2210,Z5452,Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z6723,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z722,Z3885,Z722,Z722⟩,⟨(R u93 Z1536 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2316 109),(R Z5827 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3035,Z7268,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R u128 Z3297 128),Z7800,(R u83 (R u65 Z128 65) 83)⟩,⟨Z1030,(R Z4643 u103 103),Z1030,Z1030⟩,⟨Z1854,(R Z5140 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3489,Z293,Z293⟩,⟨Z1327,Z4827,Z1327,Z1327⟩,⟨(R u56 Z2050 56),Z5314,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2719 113),Z6592,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z3760,Z502,Z502⟩,⟨Z1457,(R (R Z4927 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2235,Z5508,Z2235,Z2235⟩,⟨Z2962,Z6848,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4059 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u45 Z2333 45),Z5974,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3055,Z7375,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3086,Z7542,(R u1 Z11 1)⟩,⟨Z906,(R (R Z4117 u12 12) u76 76),Z906,Z906⟩,⟨(R u98 Z1757 98),(R (R Z5036 u12 12) u76 76),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u45 Z2384 45),Z6036,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3327,Z7838,(R Z189 u76 76)⟩,⟨Z1128,(R (R Z4745 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1945 u34 34),Z5191,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6372,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3614,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1356,(R Z4860 u103 103),Z1356,Z1356⟩,⟨(R Z2133 u97 97),Z5377,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2780,Z6634,Z2780,Z2780⟩⟩,⟨⟨(R Z537 u12 12),Z3840,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2267 u12 12),Z5697,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2994,Z6951,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3147 93) 109),Z7708,(R u1 Z38 1)⟩,⟨(R Z934 u81 81),Z4261,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1811,Z5058,Z1811,Z1811⟩,⟨Z2435,Z6090,Z2435,Z2435⟩⟩,⟨⟨Z255,Z3375,Z255,Z255⟩,⟨(R (R u87 Z1198 87) u88 88),Z4771,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1983,Z5220,Z1983,Z1983⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6506,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z383,Z3671,Z383,Z383⟩,⟨Z1396,Z4887,Z1396,Z1396⟩,⟨(R u98 Z2179 98),Z5407,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u56 Z2841 56),Z6668,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3873,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),(R Z5793 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3022,Z7087,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3235 u64 64),Z7773,(R u1 Z90 1)⟩,⟨Z1005,Z4555,Z1005,Z1005⟩,⟨Z1838,Z5086,Z1838,Z1838⟩,⟨(R u49 Z2493 49),Z6162,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z281,Z3452,Z281,Z281⟩,⟨(R u93 Z1286 93),Z4797,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2036 56),(R Z5286 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2674,Z6575,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z452 65),Z3726,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1428,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1428,Z1428⟩,⟨Z2218,(R Z5481 u103 103),Z2218,Z2218⟩,⟨(R u113 Z2934 113),Z6741,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),Z3991,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),(R Z5837 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z7312,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z147,(R u128 Z3306 128),Z7805,Z147⟩,⟨(R u29 Z1051 29),Z4671,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u98 Z1858 98),Z5158,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2522,Z6252,Z2522,Z2522⟩⟩,⟨⟨Z297,Z3521,Z297,Z297⟩,⟨Z1333,Z4835,Z1333,Z1333⟩,⟨Z2074,Z5321,Z2074,Z2074⟩,⟨(R u56 Z2737 56),Z6602,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z506 u76 76),Z3764,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1464 u76 76),(R (R Z4931 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2239,Z5603,Z2239,Z2239⟩,⟨Z2973,Z6857,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4071 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5018 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),Z5996,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3062,Z7390,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3092,Z7547,(R u1 Z16 1)⟩,⟨Z921,Z4155,Z921,Z921⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5041 u12 12) u76 76),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u45 Z2394 45),Z6058,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3335,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1141,(R (R Z4750 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1953,Z5198,Z1953,Z1953⟩,⟨(R u49 Z2578 49),Z6380,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3618,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1360,Z4867,Z1360,Z1360⟩,⟨(R Z2157 u34 34),Z5385,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2784 u120 120),Z6643,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z555,Z3850,Z555,Z555⟩,⟨(R u93 Z1495 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2271,Z5718,Z2271,Z2271⟩,⟨Z2998,Z6985,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3179 u64 64),Z7715,(R u65 Z62 65)⟩,⟨(R u83 Z970 83),Z4359,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R Z1815 u97 97),Z5066,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6114,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3395,Z262,Z262⟩,⟨(R u24 Z1215 24),Z4777,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1993,Z5249,Z1993,Z1993⟩,⟨(R u56 Z2634 56),Z6514,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z392,Z3680,Z392,Z392⟩,⟨(R u83 Z1403 83),Z4897,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2189,Z5416,Z2189,Z2189⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6682,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z671,Z3877,Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),Z5801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3026,Z7146,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 Z3244 128),Z7782,(R u1 Z103 1)⟩,⟨Z1009,Z4595,Z1009,Z1009⟩,⟨(R u98 Z1846 98),Z5122,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2498 49),Z6198,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z285,Z3458,Z285,Z285⟩,⟨(R u93 Z1299 93),Z4803,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2040 56),Z5295,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2678,Z6580,Z2678,Z2678⟩⟩,⟨⟨Z466,Z3733,Z466,Z466⟩,⟨(R Z1439 u12 12),(R (R Z4918 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2223,Z5493,Z2223,Z2223⟩,⟨Z2947,Z6795,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z757 80),Z4015,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2324 109),Z5860,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3046,Z7344,Z3046,Z3046⟩⟩⟩,⟨⟨⟨Z164,(R u128 Z3313 128),Z7812,Z164⟩,⟨(R u93 Z1077 93),Z4731,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,Z5164,Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z6274,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z309,Z3570,Z309,Z309⟩,⟨Z1342,Z4840,Z1342,Z1342⟩,⟨(R (R Z2081 u103 103) u120 120),Z5326,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2745 56),Z6608,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z510,Z3773,Z510,Z510⟩,⟨(R u29 Z1472 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z5616,Z2243,Z2243⟩,⟨Z2979,Z6865,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4079 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5022 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2357 109),Z6004,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3072,Z7516,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3097 128),Z7555,(R u65 Z21 65)⟩,⟨Z926,Z4211,Z926,Z926⟩,⟨Z1782,(R (R Z5046 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u45 Z2398 45),Z6072,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3351,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z4757,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1961 98),Z5205,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2602 113),Z6390,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3644,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1376,Z4874,Z1376,Z1376⟩,⟨(R Z2162 u34 34),(R Z5395 u103 103),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u56 Z2789 56),Z6648,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z559 u76 76),Z3857,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R (R Z4959 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2279,Z5736,Z2279,Z2279⟩,⟨Z3006,Z7010,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3183,Z7720,(R u65 Z66 65)⟩,⟨(R u87 (R u83 Z981 83) 87),Z4515,(R u87 (R u83 Z981 83) 87),(R u87 (R u83 Z981 83) 87)⟩,⟨Z1824,Z5075,Z1824,Z1824⟩,⟨(R u80 Z2470 80),Z6138,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z266,Z3417,Z266,Z266⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4784,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2000,Z5255,Z2000,Z2000⟩,⟨(R u56 Z2647 56),Z6522,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z406,Z3708,Z406,Z406⟩,⟨Z1413,(R (R Z4904 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2203,Z5438,Z2203,Z2203⟩,⟨(R (R u56 Z2861 56) u64 64),Z6696,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z3881,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z5810,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3031,Z7206,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3291 128),Z7794,(R u65 Z118 65)⟩,⟨(R u83 Z1023 83),Z4619,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1850,Z5135,Z1850,Z1850⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3464,Z289,Z289⟩,⟨Z1317,Z4808,Z1317,Z1317⟩,⟨(R u56 Z2046 56),Z5301,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2705,Z6587,Z2705,Z2705⟩⟩,⟨⟨(R Z483 u12 12),Z3741,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1446,(R (R Z4922 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2230,Z5500,Z2230,Z2230⟩,⟨Z2953,Z6830,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z805 80),Z4047,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z5007 u12 12) u76 76),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨Z2329,Z5958,Z2329,Z2329⟩,⟨Z3050,Z7364,Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z173,Z3317,Z7820,Z173⟩,⟨(R u24 Z1098 24),(R (R Z4736 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1885 45),Z5175,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2550 113),Z6286,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3581,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1346,Z4846,Z1346,Z1346⟩,⟨(R u45 Z2089 45),(R Z5355 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2751,Z6616,Z2751,Z2751⟩⟩,⟨⟨Z525,Z3797,Z525,Z525⟩,⟨(R u29 Z1483 29),(R (R Z4941 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2248,Z5644,Z2248,Z2248⟩,⟨Z2986,Z6870,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4095 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5027 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),Z6012,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3077 u64 64),Z7533,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3083 128),Z7539,(R u1 Z7 1)⟩,⟨Z901,(R (R Z4111 u12 12) u76 76),Z901,Z901⟩,⟨(R u98 Z1754 98),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2381,Z6024,Z2381,Z2381⟩⟩,⟨⟨Z183,Z3323,Z7833,Z183⟩,⟨(R u24 Z1111 24),(R (R Z4742 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5184,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z6369,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3591,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1353,Z4856,Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z5368,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,Z6630,Z2777,Z2777⟩⟩,⟨⟨(R Z533 u12 12),Z3826,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2259,(R Z5664 u103 103),Z2259,Z2259⟩,⟨Z2991,Z6925,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z35,(R u45 (R u29 Z3124 29) 45),Z7705,Z35⟩,⟨(R Z931 u81 81),Z4243,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1789,(R (R Z5055 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3359,Z244,Z244⟩,⟨(R u87 (R u83 Z1191 83) 87),Z4766,(R u87 (R u83 Z1191 83) 87),(R u87 (R u83 Z1191 83) 87)⟩,⟨(R u98 Z1968 98),Z5216,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3652,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u83 Z1391 83),(R Z4881 u103 103),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u98 Z2176 98),Z5403,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u87 Z2828 87),Z6662,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z564,Z3864,Z564,Z564⟩,⟨(R u29 Z1505 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2291 u76 76),(R Z5767 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3019,Z7045,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3211,Z7770,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1002 24),Z4535,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1835,Z5082,Z1835,Z1835⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6154,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z275,Z3428,Z275,Z275⟩,⟨(R u29 Z1255 29),Z4793,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2033 56),Z5279,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2668,Z6571,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1422,(R (R Z4910 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2211,Z5453,Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6724,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨Z1552,(R (R Z4995 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2317 109),(R Z5831 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,Z7269,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u128 Z3300 128),Z7801,(R u65 Z129 65)⟩,⟨Z1031,(R Z4647 u103 103),Z1031,Z1031⟩,⟨(R u98 Z1855 98),Z5141,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2512 113),Z6228,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3491,Z294,Z294⟩,⟨Z1328,Z4828,Z1328,Z1328⟩,⟨Z2067,Z5315,Z2067,Z2067⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨Z503,Z3761,Z503,Z503⟩,⟨(R Z1460 u76 76),(R (R Z4928 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2236,Z5588,Z2236,Z2236⟩,⟨Z2964,Z6849,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4061 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2334 45),Z5986,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3056,Z7377,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3089 128),Z7543,(R u1 Z12 1)⟩,⟨Z907,(R (R Z4119 u12 12) u76 76),Z907,Z907⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5037 u12 12) u76 76),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u45 Z2385 45),Z6038,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z190,Z3328,Z7840,Z190⟩,⟨Z1131,(R (R Z4746 u12 12) u76 76),Z1131,Z1131⟩,⟨(R Z1946 u34 34),Z5192,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2575,Z6374,Z2575,Z2575⟩⟩,⟨⟨(R Z348 u103 103),Z3615,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1357,Z4862,Z1357,Z1357⟩,⟨Z2136,Z5379,Z2136,Z2136⟩,⟨(R Z2781 u120 120),Z6636,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z550,Z3842,Z550,Z550⟩,⟨(R u93 Z1492 93),(R (R Z4951 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2268 u12 12),Z5707,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2995,Z6952,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 (R u93 Z3150 93) 109),Z7709,(R u1 Z40 1)⟩,⟨(R u87 (R u83 Z967 83) 87),Z4263,(R u87 (R u83 Z967 83) 87),(R u87 (R u83 Z967 83) 87)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5060,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2456 u64 64),Z6092,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z256,Z3382,Z256,Z256⟩,⟨(R u24 Z1212 24),Z4772,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1984,Z5241,Z1984,Z1984⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6508,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3672,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u83 Z1400 83),Z4888,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u98 Z2180 98),Z5409,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6674,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3874,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z5797,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3023,Z7089,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3237,Z7774,(R u1 Z92 1)⟩,⟨(R u24 Z1006 24),(R Z4559 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1839 u34 34),Z5087,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2494 49),Z6178,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z282,Z3454,Z282,Z282⟩,⟨(R u93 Z1287 93),Z4798,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2037,(R Z5287 u103 103),Z2037,Z2037⟩,⟨(R Z2675 u120 120),Z6576,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z455,Z3729,Z455,Z455⟩,⟨Z1431,(R (R Z4914 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2219,(R Z5483 u103 103),Z2219,Z2219⟩,⟨(R u113 Z2939 113),Z6742,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z750,Z4007,Z750,Z750⟩,⟨(R u29 Z1557 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),Z5844,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,Z7313,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z160,(R u128 Z3309 128),Z7806,Z160⟩,⟨(R Z1065 u23 23),Z4687,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u98 Z1859 98),Z5160,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2523 49),Z6258,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3547,Z298,Z298⟩,⟨Z1335,Z4836,Z1335,Z1335⟩,⟨(R (R Z2077 u103 103) u120 120),Z5322,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2738 56),Z6603,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z507 u76 76),Z3765,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1465 u76 76),(R (R Z4932 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2240,Z5611,Z2240,Z2240⟩,⟨Z2975,Z6858,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4073 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5019 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2338 45),Z5998,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3066,Z7395,Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3093,Z7550,(R u1 Z18 1)⟩,⟨Z922,(R Z4159 u103 103),Z922,Z922⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5042 u12 12) u76 76),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u45 Z2395 45),Z6060,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z194,Z3337,Z194,Z194⟩,⟨(R Z1142 u88 88),Z4753,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1956 98),(R Z5200 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2586 49),Z6382,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨Z1364,(R Z4868 u103 103),Z1364,Z1364⟩,⟨(R Z2158 u34 34),(R Z5391 u103 103),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2785,Z6644,Z2785,Z2785⟩⟩,⟨⟨Z556,Z3852,Z556,Z556⟩,⟨(R u93 Z1496 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,Z5724,Z2273,Z2273⟩,⟨Z2999,Z6987,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3180 u64 64),Z7716,(R u65 Z63 65)⟩,⟨(R u83 Z971 83),Z4427,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5068,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6116,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3412,Z263,Z263⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4781,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1996,Z5251,Z1996,Z1996⟩,⟨(R u56 Z2640 56),Z6516,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u80 Z394 80),Z3682,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u83 Z1404 83),Z4901,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2197,Z5417,Z2197,Z2197⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6684,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z693 u16 16),Z3878,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),Z5802,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3028,Z7147,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3245 128),Z7783,(R u65 Z115 65)⟩,⟨(R u83 Z1017 83),Z4603,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u98 Z1847 98),Z5125,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2500 49),Z6200,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z286,Z3460,Z286,Z286⟩,⟨(R Z1304 u81 81),Z4804,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2042 56),Z5297,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2679 u120 120),Z6582,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z476,Z3735,Z476,Z476⟩,⟨Z1440,(R (R Z4919 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2224,Z5494,Z2224,Z2224⟩,⟨Z2949,Z6798,Z2949,Z2949⟩⟩,⟨⟨(R u80 Z758 80),(R Z4019 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2325 109),Z5866,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,Z7346,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R u128 (R Z3314 u120 120) 128),Z7813,(R Z165 u12 12)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z4733 u12 12) u76 76),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1869,(R Z5165 u103 103),Z1869,Z1869⟩,⟨(R u49 Z2529 49),Z6276,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z315,Z3572,Z315,Z315⟩,⟨Z1343,(R Z4841 u103 103),Z1343,Z1343⟩,⟨(R Z2082 u120 120),Z5342,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2748 56),Z6610,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z511 u76 76),Z3774,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z5633,Z2244,Z2244⟩,⟨Z2982,Z6866,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5023 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2358 109),Z6006,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),Z7517,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3098,Z7559,(R u65 Z24 65)⟩,⟨Z927,Z4215,Z927,Z927⟩,⟨Z1783,(R (R Z5048 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u109 Z2409 109),Z6074,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R Z4760 u103 103),Z1146,Z1146⟩,⟨(R u98 Z1962 98),Z5206,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3645,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1381 u19 19),(R Z4876 u103 103),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u98 Z2164 98),(R Z5396 u103 103),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u56 Z2790 56),Z6654,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z560 u76 76),Z3858,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2280,Z5738,Z2280,Z2280⟩,⟨Z3007,Z7011,Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3195 128),Z7721,(R u65 Z67 65)⟩,⟨(R u83 (R Z986 u81 81) 83),Z4519,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1825,Z5076,Z1825,Z1825⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6142,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z267,Z3420,Z267,Z267⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4787,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2001,Z5256,Z2001,Z2001⟩,⟨Z2652,Z6524,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z408 1),Z3710,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z4905 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2204,Z5441,Z2204,Z2204⟩,⟨(R u49 Z2895 49),Z6702,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),Z3882,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1533 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2313 109),(R Z5817 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3032,Z7207,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3293 128),Z7797,(R u65 Z125 65)⟩,⟨(R u83 Z1024 83),(R Z4623 u103 103),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1851,Z5136,Z1851,Z1851⟩,⟨(R u113 Z2506 113),Z6212,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3465,Z290,Z290⟩,⟨Z1321,Z4811,Z1321,Z1321⟩,⟨(R u56 Z2047 56),Z5302,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z3756,Z491,Z491⟩,⟨Z1450,(R (R Z4924 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2231,Z5501,Z2231,Z2231⟩,⟨Z2958,Z6831,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4051 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1591 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2330 45),Z5962,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z7367,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z174,Z3318,Z7821,Z174⟩,⟨(R u24 Z1099 24),(R (R Z4738 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1886 45),Z5176,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6358,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3585,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1347,Z4847,Z1347,Z1347⟩,⟨Z2107,Z5356,Z2107,Z2107⟩,⟨Z2754,Z6618,Z2754,Z2754⟩⟩,⟨⟨Z529,Z3799,Z529,Z529⟩,⟨(R u93 Z1484 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2250,Z5645,Z2250,Z2250⟩,⟨Z2987,Z6876,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4099 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 Z1749 98),(R (R Z5028 u12 12) u76 76),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 Z2362 109),Z6014,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3078 u64 64),Z7534,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44473 ok44473)
