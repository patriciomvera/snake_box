import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s27747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 7896026213243641315372) (lf 12282290311) (lf 12282290311)) (node (lf 1044945627757707400) (lf 129753378816036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1067481769849749676)) (node (node (lf 7379454317793297612932) (lf 13087719478) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468623) (lf 7896125303430559924288) (lf 16040468623) (lf 16040468623)) (lf 16309215443) (lf 141304358953199)) (node (node (lf 46731190509587) (lf 92369177608216) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 96766418878476) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101304989) (lf 3350935)) (node (node (lf 1677893641) (lf 9371909845535072895004) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231151792) (lf 91270471270436) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7852564517) (lf 3342711))) (node (node (node (lf 1335443) (lf 11275624488) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 8707908129171172032550) (lf 59928551661581) (lf 59928551661581)) (lf 7852433461)) (node (node (lf 95118293049483) (lf 1008916280780783688) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686313) (lf 123158993305676) (lf 11879686313) (lf 11879686313)) (lf 9003002017000365523092) (lf 141304291655872)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371881738282) (lf 81373390077966) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15101321431) (lf 3408207)) (node (node (lf 120958896808084) (lf 7527136360068471586846) (lf 120958896808084) (lf 120958896808084)) (node (lf 97926681115943859833552900) (lf 140748629475366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986864231) (lf 734172511369134104))) (node (node (node (lf 13221798021) (lf 11543085091) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915957384) (lf 7822338320538517733428) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854107422429315212) (lf 134153572876356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114783987)) (node (node (lf 1215988393071165446) (lf 1008922877850550356) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8929043885775664726162) (lf 107761266884616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804116066455) (lf 3375389)) (node (node (lf 30238650343447) (lf 9371657643955939688476) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 96766553096206) (lf 4094009373) (lf 4094009373)) (lf 123709958095056) (lf 3490135)) (node (node (lf 352291) (lf 7822230227550390878248) (lf 352291) (lf 352291)) (node (lf 5839052807) (lf 127556637229126) (lf 5839052807) (lf 5839052807)) (lf 1908841) (lf 756694358065217564))) (node (node (node (lf 13355901063) (lf 1008905279020490804) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 9371810780636921724982) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 130857453863016) (lf 6510223437) (lf 6510223437)) (lf 17248985321)) (node (node (lf 14027202697) (lf 17047249022) (lf 14027202697) (lf 14027202697)) (node (lf 9002857884217955877012) (lf 9445480638052814864392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3162407)) (node (node (lf 100615985488019) (lf 9371756723147742019612) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 140747421515796) (lf 8523341855) (lf 8523341855)) (lf 1925351) (lf 3309923)) (node (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 140753058660456) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 774708756708950046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810740295393411107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 7822284272944942678060) (lf 26940786663461) (lf 26940786663461)) (node (lf 630859) (lf 140748495257636) (lf 630859) (lf 630859)) (lf 8523735143)) (node (node (lf 13624270987) (lf 954868679756505152) (lf 13624270987) (lf 13624270987)) (node (lf 16040386703) (lf 116561118134336) (lf 16040386703) (lf 16040386703)) (lf 64327135043605) (lf 1153061708849987774)) (node (node (lf 29139004465157) (lf 7895981166252251250712) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421737) (lf 129751768203276) (lf 3691421737) (lf 3691421737)) (lf 1008927826794610844) (lf 3522881)) (node (node (lf 10268885140) (lf 7527028273677414498334) (lf 10268885140) (lf 10268885140)) (node (lf 140750441906352) (lf 1343524) (lf 140750441906352) (lf 140750441906352)) (lf 15638241477) (lf 3375485))) (node (node (node (lf 2483134469) (lf 810742501865848876) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 7527091336166825705524) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947084) (lf 8707755012281399296048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 134706483601589)) (node (node (lf 11610988677) (lf 954875276826345539) (lf 11610988677) (lf 11610988677)) (node (lf 1450153) (lf 123159530176596) (lf 1450153) (lf 1450153)) (lf 47834326425623) (lf 3326211)) (node (node (lf 99516339626117) (lf 9371864807339775852568) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 90169483231246) (lf 1564851) (lf 1564851)) (lf 14967038111) (lf 3293521)) (node (node (lf 1288063580368977934) (lf 109961766567966) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377215173) (lf 129754184122416) (lf 125908377215173) (lf 125908377215173)) (lf 6912794663) (lf 819744752580083736))) (node (node (node (lf 4764852231) (lf 1144021519279570988) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 116560312827956) (lf 11611234443) (lf 11611234443)) (node (lf 5436399631) (lf 127556637229126) (lf 5436399631) (lf 5436399631)) (lf 17114783959)) (node (node (lf 1171591) (lf 14228676692) (lf 1171591) (lf 1171591)) (node (lf 7852171301) (lf 127552476479496) (lf 7852171301) (lf 7852171301)) (lf 1108003719927611542) (lf 3490077)) (node (node (lf 47830836371475) (lf 7084306414808068325404) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 108861181181966) (lf 12953559213) (lf 12953559213)) (lf 140752589652176) (lf 3473755)) (node (node (lf 1400995) (lf 9371756729744811786280) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 1704016) (lf 963880284776317062) (lf 963880284776317062)) (lf 1621353597059530792) (lf 878300893853155356))) (node (node (node (lf 40134926082057) (lf 12080144436) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 112162400469046) (lf 130304812884133) (lf 130304812884133)) (lf 123709085556937) (lf 16510779624)) (node (node (lf 114361021612172) (lf 6715317487938654404632) (lf 114361021612172) (lf 114361021612172)) (node (lf 7986405415) (lf 108860778528776) (lf 7986405415) (lf 7986405415)) (lf 6510321749) (lf 3326247)) (node (node (lf 118209782210711) (lf 100066027552796) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114341567) (lf 114359276273686) (lf 17114341567) (lf 17114341567)) (lf 1990891) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 9371909852132142661672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 140753327095916) (lf 114912455614661) (lf 114912455614661)) (lf 1941613) (lf 878301993499017246)))) (node (node (node (node (lf 1335429) (lf 819747502097350696) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 7822320301741961707564) (lf 3288670247) (lf 3288670247)) (node (lf 15772246155) (lf 96768163708966) (lf 15772246155) (lf 15772246155)) (lf 7986913395)) (node (node (lf 42333143932939) (lf 12886237248) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071953479747289230) (lf 139650862661696) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 102762974726246480931749908) (lf 8658083937)) (node (node (lf 86321931657363) (lf 7084360455804573614104) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691323417) (lf 7305703363693911605260) (lf 3691323417) (lf 3691323417)) (lf 8523620447) (lf 3342663)) (node (node (lf 1286173) (lf 7084360459103108497438) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 134151425392676) (lf 680003) (lf 680003)) (lf 15906676901) (lf 3473789))) (node (node (node (lf 10000343173) (lf 878301994438541356) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 9371765743541136310324) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323589) (lf 134152230699056) (lf 130306155323589) (lf 130306155323589)) (lf 1103514964915290292)) (node (node (lf 13758734477) (lf 1008918473160097859) (lf 13758734477) (lf 13758734477)) (node (lf 12953460905) (lf 139653010145376) (lf 12953460905) (lf 12953460905)) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 127552879132686) (lf 1548349) (lf 1548349)) (lf 1585320401457348688) (lf 3391829)) (node (node (lf 10551960982613777367054) (lf 117658348077086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 114362363281476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257831) (lf 918817891968114712))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 123157382692916) (lf 15771984011) (lf 15771984011)) (node (lf 7449698319) (lf 140750776959046) (lf 7449698319) (lf 7449698319)) (lf 16577650871)) (node (node (lf 11879440525) (lf 14362894422) (lf 11879440525) (lf 11879440525)) (node (lf 134702322573461) (lf 6125057697579801018376) (lf 134702322573461) (lf 134702322573461)) (lf 761931) (lf 3440927)) (node (node (lf 100615582834835) (lf 92369446043676) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992669) (lf 140747018862606) (lf 12684992669) (lf 12684992669)) (lf 843843) (lf 3375457)) (node (node (lf 88255274378863047984037892) (lf 100066832859176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1900648) (lf 1646665) (lf 1646665)) (lf 128108608430249) (lf 918820090991370268))) (node (node (node (lf 92919001325703) (lf 900827140072210486) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707655931444491223180) (lf 9371900852629469298742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123159329734856) (lf 1711438234930348092)) (node (node (lf 3422740499) (lf 85772107743256) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 130851011411976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241820749) (lf 3326257)) (node (node (lf 7896026205551489900690) (lf 105563585773596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564831) (lf 90170020102166) (lf 1564831) (lf 1564831)) (lf 1990819) (lf 3178869)) (node (node (lf 10846928731713944436742) (lf 7084360466799689891884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 9445480653445977653284) (lf 114912455614601) (lf 114912455614601)) (lf 7315497005) (lf 918821190502998046)))) (node (node (node (node (lf 1335431) (lf 954855490918711336) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 7896125292435443646508) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 127554489745446) (lf 59928551710733) (lf 59928551710733)) (lf 2007157)) (node (node (lf 9887797121270128132100) (lf 918844288233209928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 1098999269653364932) (lf 17249067233)) (node (node (lf 117108525670547) (lf 7527091320773662916632) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362412057) (lf 114358605185036) (lf 4362412057) (lf 4362412057)) (lf 6376054815) (lf 3440973)) (node (node (lf 10478164998020038557708) (lf 9371756724247253647390) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1728707) (lf 108862791794726) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3383707))) (node (node (node (lf 11074117765) (lf 900827139401121836) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 8265006135112823734324) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132676) (lf 114362363281476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13798732086116386390070)) (node (node (lf 7527046286980775231620) (lf 1144026463994478659) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 82472499068936) (lf 12148170899) (lf 12148170899)) (lf 135804116164807) (lf 3244303)) (node (node (lf 7822230220957683957892) (lf 6715326497336932417564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532541) (lf 6493992582353198022670) (lf 532541) (lf 532541)) (lf 1585337444088905808) (lf 3359063)) (node (node (lf 122058542669966) (lf 7822194198753371848744) (lf 122058542669966) (lf 122058542669966)) (node (lf 8412670172895966150788) (lf 130855037943876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781959) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 918833285130903604) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 7822284278442500816950) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879407054862) (lf 130855843250256) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9372058511608756486326)) (node (node (lf 14027202703) (lf 15033983072) (lf 14027202703) (lf 14027202703)) (node (lf 846776247694688404) (lf 6494001586253917896712) (lf 846776247694688404) (lf 846776247694688404)) (lf 1827037) (lf 3178789)) (node (node (lf 118208171548823) (lf 7084360458003596869660) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592287) (lf 108861583835156) (lf 4362592287) (lf 4362592287)) (lf 1925349) (lf 3514795)) (node (node (lf 125905692598437) (lf 7896071247040891846696) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 2015350) (lf 57729796874311) (lf 57729796874311)) (lf 15638012073) (lf 10940022812))) (node (node (node (lf 11342651529) (lf 1008906378532118582) (lf 11342651529) (lf 11342651529)) (node (lf 11879669927) (lf 139650191573046) (lf 11879669927) (lf 11879669927)) (lf 102158438002440724053245970) (lf 70927023792239)) (node (node (lf 945853788350218387) (lf 6641584554839210524696) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968320663) (lf 8707502790911056789516) (lf 135801968320663) (lf 135801968320663)) (lf 6241755165) (lf 3211577)) (node (node (lf 1253401) (lf 7896161312436369653788) (lf 1253401) (lf 1253401)) (node (lf 8657575985) (lf 9076689879462610255894) (lf 8657575985) (lf 8657575985)) (lf 7047258181) (lf 3211639)) (node (node (lf 12282306727) (lf 7084369473998944649260) (lf 12282306727) (lf 12282306727)) (node (lf 128106595131529) (lf 108862657576996) (lf 128106595131529) (lf 128106595131529)) (lf 130307833233612) (lf 1008893184392585246))))) (node (node (node (node (node (lf 155659) (lf 1144003926154002462) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 100067101294636) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747592) (lf 130852890460196) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 130307430383788)) (node (node (lf 1006739467) (lf 1144014369366499382) (lf 1006739467) (lf 1006739467)) (node (lf 16040419495) (lf 112163071557696) (lf 16040419495) (lf 16040419495)) (lf 14430134419) (lf 141304358887647)) (node (node (lf 29139004497941) (lf 9371702677753190219800) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 108861046964236) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832804045) (lf 3375425)) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922748) (lf 96768029491236) (lf 140750441922748) (lf 140750441922748)) (lf 6778560549) (lf 3449251))) (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 123156845821996) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 107763951239216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13724904574675183108148)) (node (node (lf 112710479093899) (lf 13422362691) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953460909) (lf 139651667968076) (lf 12953460909) (lf 12953460909)) (lf 1098999269653250196) (lf 3162371)) (node (node (lf 99516071190661) (lf 7822338305145354944536) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 82472901722126) (lf 1564861) (lf 1564861)) (lf 17114603743) (lf 3457359)) (node (node (lf 120958896808076) (lf 7822284265248361283614) (lf 120958896808076) (lf 120958896808076)) (node (lf 117111747322053) (lf 108863462883376) (lf 117111747322053) (lf 117111747322053)) (lf 7449927719) (lf 756694357796782104))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915941000) (lf 7896125296833490157620) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898083468) (lf 140750642741316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880279)) (node (node (lf 10671480971) (lf 14227767331) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 108860778528776) (lf 1482805) (lf 1482805)) (lf 1108007568553951430) (lf 3391773)) (node (node (lf 47830836387863) (lf 6346436651858344083484) (lf 47830836387863) (lf 47830836387863)) (node (lf 499757) (lf 8560081961807954444302) (lf 499757) (lf 499757)) (lf 140752589668572) (lf 3359067)) (node (node (lf 417827) (lf 7896017203845363302440) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 129755660517446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1621353597059760168) (lf 878294296783290396))) (node (node (node (lf 13356032135) (lf 1008913530995081268) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 109963377180726) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 134156257230956) (lf 6510223433) (lf 6510223433)) (lf 140753999134952)) (node (node (lf 96766553849992) (lf 5829873772398985314328) (lf 96766553849992) (lf 96766553849992)) (node (lf 1098981675319459988) (lf 96766150443016) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1728715) (lf 3211559)) (node (node (lf 118209782145171) (lf 7084369465202851627036) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 90169885884436) (lf 12953575607) (lf 12953575607)) (lf 1990887) (lf 3342691)) (node (node (lf 125906229436549) (lf 112161460944936) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 130857722298476) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 774706001822973982)))) (node (node (node (node (lf 1106053) (lf 810740302842593320) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 7896071249239915102252) (lf 2751782949) (lf 2751782949)) (node (lf 876619) (lf 8707908128071660404772) (lf 876619) (lf 876619)) (lf 17114718443)) (node (node (lf 909820592747806859) (lf 1008911876090257472) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16040583311) (lf 9371900858127027437632) (lf 16040583311) (lf 16040583311)) (lf 12544308438262509879364) (lf 1153061708313116862)) (node (node (lf 46731190509573) (lf 94568200896536) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421721) (lf 130851279847436) (lf 3691421721) (lf 3691421721)) (lf 1826911) (lf 3547567)) (node (node (lf 84122707067016) (lf 92369580261406) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 127554355527716) (lf 565315) (lf 565315)) (lf 15638241445) (lf 3391869))) (node (node (node (lf 4630618117) (lf 810742495423397932) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 7822239241346715402292) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939107644646129676) (lf 8781541988576371720240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443547861)) (node (node (lf 13758472325) (lf 954875284275494988) (lf 13758472325) (lf 13758472325)) (node (lf 1581233) (lf 139652204838996) (lf 1581233) (lf 1581233)) (lf 65426781003799) (lf 3416479)) (node (node (lf 117108525670533) (lf 116558433779736) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 107761669537806) (lf 1564843) (lf 1564843)) (lf 17114587295) (lf 3277139)) (node (node (lf 1288081172555022350) (lf 7822338308443889827870) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 117111478853765) (lf 134152230699056) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 864774695634100248))) (node (node (node (lf 2617434119) (lf 819754099167117364) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 9371900851529957670964) (lf 15772000427) (lf 15772000427)) (node (lf 7449747471) (lf 129755660517446) (lf 7449747471) (lf 7449747471)) (lf 17114783927)) (node (node (lf 1302671) (lf 1144030862041055299) (lf 1302671) (lf 1302671)) (node (lf 7852171285) (lf 130851011411976) (lf 7852171285) (lf 7852171285)) (lf 1108007568553853078) (lf 3522845)) (node (node (lf 47832447049751) (lf 7822176177757792567324) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 114358739402766) (lf 12953559197) (lf 12953559197)) (lf 843877) (lf 3490139)) (node (node (lf 1466531) (lf 7084369471799921393704) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 127557308317776) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1621353596925313064) (lf 819744752848519196))) (node (node (node (lf 10268778631) (lf 13087703092) (lf 10268778631) (lf 10268778631)) (node (lf 130303739076749) (lf 9371864823832450269238) (lf 130303739076749) (lf 130303739076749)) (lf 14027432137) (lf 17181884648)) (node (node (lf 114361021612168) (lf 7084252369413516525592) (lf 114361021612168) (lf 114361021612168)) (node (lf 7986405399) (lf 114358336749576) (lf 7986405399) (lf 7986405399)) (lf 6510321741) (lf 3178801)) (node (node (lf 118209782145159) (lf 9371765730346996776988) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564855) (lf 1228822) (lf 1564855) (lf 1564855)) (lf 1925315) (lf 3178861)) (node (node (lf 8412526037914533249156) (lf 123156577386536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 140753461313646) (lf 128106595147973) (lf 128106595147973)) (lf 7315742797) (lf 864777994370547742)))) (node (node (node (node (lf 1597573) (lf 878301994170105896) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 7896107278036934131756) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053954476615417994) (lf 8560081975002093977638) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986896979)) (node (node (lf 24740957888517) (lf 12885450816) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176731369614) (lf 112163608428616) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 117112149942421) (lf 8658083905)) (node (node (lf 99516071190675) (lf 7896017195049270280216) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510377) (lf 107761535320076) (lf 4362510377) (lf 4362510377)) (lf 6510338079) (lf 3424585)) (node (node (lf 1279055281468375052) (lf 7527082316872943042590) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1614019) (lf 140748495257636) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3506557))) (node (node (node (lf 11074084997) (lf 864785697394393132) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7527136372163099492404) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 135251742343216) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 95118293049477) (lf 13691543628) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 6124949611188743929864) (lf 3691421747) (lf 3691421747)) (lf 12618104422856248672278) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 6198817663272125448220) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 129751902421006) (lf 4362575925) (lf 4362575925)) (lf 1585337444088922204) (lf 3424597)) (node (node (lf 104464276177038) (lf 9371909846634584522782) (lf 104464276177038) (lf 104464276177038)) (node (lf 7822338331541218279556) (lf 1605700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577847527) (lf 954852741401444376))) (node (node (node (lf 10134560903) (lf 864790088998453300) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 9445795924111591833670) (lf 7449665551) (lf 7449665551)) (lf 140204310421687)) (node (node (lf 14026924173) (lf 1144031961552699459) (lf 14026924173) (lf 14026924173)) (node (lf 103915996881045) (lf 90169080578056) (lf 103915996881045) (lf 103915996881045)) (lf 778323) (lf 3473695)) (node (node (lf 118207768879251) (lf 9371702679952213475356) (lf 118207768879251) (lf 118207768879251)) (node (lf 864795044384964764) (lf 90169885884436) (lf 864795044384964764) (lf 864795044384964764)) (lf 942147) (lf 3408225)) (node (node (lf 88255274414891845003001860) (lf 9371765736944066543656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 1933420) (lf 44535120453701) (lf 44535120453701)) (lf 15638241481) (lf 954852741669879836))) (node (node (node (lf 10268778629) (lf 918834384642531382) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488486540) (lf 117659958689846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728595) (lf 1711438234393477180)) (node (node (lf 10134659219) (lf 9371648634557661675544) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 134149546344456) (lf 100617327796375) (lf 100617327796375)) (lf 761941) (lf 3195187)) (node (node (lf 7896026202252887867526) (lf 9371810766343270563868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2089151) (lf 6494001593950499291158) (lf 2089151) (lf 2089151)) (lf 8929278100447367282850) (lf 3195253)) (node (node (lf 10847144904496058220550) (lf 7527082324569524437036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 7305703376888051138596) (lf 128106595147913) (lf 128106595147913)) (lf 13429720636300764741676) (lf 954849988058832926)))) (node (node (node (node (lf 1597575) (lf 954870334661230632) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 112161729380396) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162629) (lf 129753513033766) (lf 59928820162629) (lf 59928820162629)) (lf 7852679253)) (node (node (lf 10537246859) (lf 954873083104755784) (lf 10537246859) (lf 10537246859)) (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (lf 990909030104334484) (lf 17249067201)) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405152774043533336) (lf 129751768203276) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 1040479) (lf 3457357)) (node (node (lf 103914386137229) (lf 7527091324072197799966) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1359910) (lf 1613893) (lf 1613893)) (lf 7986815079) (lf 3408255))) (node (node (node (lf 13221601413) (lf 954857684640227372) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 105565196386356) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117504253868195217548) (lf 127556503011396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13798732086116386258998)) (node (node (lf 1171471) (lf 1144026468625399884) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 90169080578056) (lf 16308936883) (lf 16308936883)) (lf 118211661586583) (lf 3277077)) (node (node (lf 7822230220957885309060) (lf 7084261378811794538524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074925) (lf 90169483231246) (lf 4094074925) (lf 4094074925)) (lf 141302345490641) (lf 3408215)) (node (node (lf 999903581552427150) (lf 94569274638376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 140750642741316) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 954862087988478004) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 7896071254737473241142) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879004368910) (lf 135253889826896) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17249001717)) (node (node (lf 11879424137) (lf 1144037461594194016) (lf 11879424137) (lf 11879424137)) (node (lf 1098981675319574692) (lf 91268592222216) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1810643) (lf 3195173)) (node (node (lf 100615582834823) (lf 7822230220953321111580) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523358271) (lf 114359142055956) (lf 8523358271) (lf 8523358271)) (lf 1990885) (lf 3539297)) (node (node (lf 125906229469349) (lf 8265006128515753967656) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 2097280) (lf 44535120453641) (lf 44535120453641)) (lf 1049465172316979368) (lf 10469531676))) (node (node (node (lf 13490135177) (lf 1008913531129298998) (lf 13490135177) (lf 13490135177)) (node (lf 12819243175) (lf 7527172407557188288576) (lf 12819243175) (lf 12819243175)) (lf 14430150867) (lf 14093889002893308969054)) (node (node (lf 1220629) (lf 6715371531134182948888) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 81373255860236) (lf 855784546461073558) (lf 855784546461073558)) (lf 761885) (lf 3277113)) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601584) (lf 114359276273686) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7047258149) (lf 3228023)) (node (node (lf 11342766215) (lf 7379517379178834346028) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 8560181053094384680996) (lf 128107132035209) (lf 128107132035209)) (lf 130307833233580) (lf 10603487262))))) (node (node (node (node (node (lf 286731) (lf 1144001175226966046) (lf 286731) (lf 286731)) (node (lf 8486322021408760414342) (lf 9371765739143089799212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249731208) (lf 134151425392676) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1957999)) (node (node (lf 9597722763) (lf 1144021519950659638) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 9371864829330008408128) (lf 12819161231) (lf 12819161231)) (lf 1744981) (lf 1153061708850118878)) (node (node (lf 46731190542357) (lf 6715389545532692463640) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 1146892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832803997) (lf 3408193)) (node (node (lf 84122707067016) (lf 139648446742556) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151792) (lf 108862657576996) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906709733) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1144006675268616232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 139649520484396) (lf 3288670217) (lf 3288670217)) (node (lf 100344237589254090412032012) (lf 108863462883376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662549)) (node (node (lf 112711552835723) (lf 13423370312) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450157) (lf 117661971955796) (lf 1450157) (lf 1450157)) (lf 1761367) (lf 3260675)) (node (node (lf 117108257235077) (lf 7896125281440327368728) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 6493929531958414721038) (lf 1548467) (lf 1548467)) (lf 15101321375) (lf 3539279)) (node (node (lf 990895282651824268) (lf 7896071241543333707806) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125907840344261) (lf 1441840) (lf 125907840344261) (lf 125907840344261)) (lf 7986798663) (lf 774708756306296856))) (node (node (node (lf 1543626759) (lf 11543273516) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 5436432455) (lf 114362497499206) (lf 5436432455) (lf 5436432455)) (lf 16577880247)) (node (node (lf 1171595) (lf 14228414548) (lf 1171595) (lf 1171595)) (node (lf 3557187605) (lf 114358336749576) (lf 3557187605) (lf 3557187605)) (lf 999917328870719638) (lf 3440925)) (node (node (lf 47832447000599) (lf 6641584557038233780252) (lf 47832447000599) (lf 47832447000599)) (node (lf 499741) (lf 9076590795872761413646) (lf 499741) (lf 499741)) (lf 1153045214564942032) (lf 3391835)) (node (node (lf 1351843) (lf 8264952085320225423400) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 130855172161606) (lf 118210990497927) (lf 118210990497927)) (lf 13282128667113555558440) (lf 774708756574732316))) (node (node (node (lf 7305658333200028598407) (lf 12080021539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 7822338321638029361206) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 140753327095916) (lf 53331750395977) (lf 53331750395977)) (lf 140753999134952)) (node (node (lf 114358739894408) (lf 6198808653873847435288) (lf 114358739894408) (lf 114358739894408)) (node (lf 1499191) (lf 8560081958509419560968) (lf 1499191) (lf 1499191)) (lf 122060556353738) (lf 3227943)) (node (node (lf 100615985488007) (lf 7822239228152575868956) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581247) (lf 96766955749396) (lf 1581247) (lf 1581247)) (lf 1892547) (lf 3178857)) (node (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 134156257230956) (lf 57729796874249) (lf 57729796874249)) (lf 16040943819) (lf 810734798842003486)))) (node (node (node (node (lf 1138821) (lf 810740296400142376) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 7305703377987562766374) (lf 15772262603) (lf 15772262603)) (lf 17114718439)) (node (node (lf 1155085) (lf 1008913531800387648) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 117660629778496) (lf 855780697633505422) (lf 855780697633505422)) (lf 12544200348022960848916) (lf 1148553160883421374)) (node (node (lf 46732801187861) (lf 9371720692151699734552) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526761) (lf 140746884644876) (lf 4362526761) (lf 4362526761)) (lf 6510338135) (lf 3227973)) (node (node (lf 10268885128) (lf 94568603549726) (lf 10268885128) (lf 10268885128)) (node (lf 581699) (lf 129753378816036) (lf 581699) (lf 581699)) (lf 16443613413) (lf 3416479))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 8264961099116549947444) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 8560226095687728234544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443547829)) (node (node (lf 11611119757) (lf 963882476215304259) (lf 11611119757) (lf 11611119757)) (node (lf 11879686313) (lf 123159664394326) (lf 11879686313) (lf 11879686313)) (lf 65426780905495) (lf 3449251)) (node (node (lf 117110136348821) (lf 117657945423896) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 108861181181966) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3342675)) (node (node (lf 1288081174635470870) (lf 112160789856286) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 125908377247941) (lf 140749300564016) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 864780748853870616))) (node (node (node (lf 4764917767) (lf 819754092724666420) (lf 4764917767) (lf 4764917767)) (node (lf 1400971) (lf 117659824472116) (lf 1400971) (lf 1400971)) (node (lf 7449698375) (lf 130855172161606) (lf 7449698375) (lf 7449698375)) (lf 16577781975)) (node (node (lf 10671480967) (lf 14362632278) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 134149546344456) (lf 64324987297813) (lf 64324987297813)) (lf 778333) (lf 3359007)) (node (node (lf 84023517546404981246148614) (lf 7895963154052764991516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058221) (lf 129751902421006) (lf 12685058221) (lf 12685058221)) (lf 827459) (lf 3539291)) (node (node (lf 29140078370853) (lf 7896026211044618059816) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 129756331606096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638257865) (lf 878301993364799516))) (node (node (node (lf 11342520455) (lf 1144013269854871604) (lf 11342520455) (lf 11342520455)) (node (lf 6936768500368374268044) (lf 7896161326730020814902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101206733) (lf 17181868264)) (node (node (lf 114361021595784) (lf 7526974227183351070744) (lf 114361021595784) (lf 114361021595784)) (node (lf 65424633258007) (lf 127552476479496) (lf 65424633258007) (lf 65424633258007)) (lf 794717) (lf 3211569)) (node (node (lf 6715326495144419672198) (lf 7822284264148849655836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 129752439291926) (lf 12819292319) (lf 12819292319)) (lf 1925283) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 9371954888128416448552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 91270471270436) (lf 110514274869385) (lf 110514274869385)) (lf 7315742765) (lf 900806791725080606)))) (node (node (node (node (lf 1138823) (lf 864783498371137576) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 109962706092076) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 8560181054193896308774) (lf 1679437) (lf 1679437)) (lf 16577896691)) (node (node (lf 42333143932933) (lf 13087801408) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176731336846) (lf 116561655005256) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 121510330671253) (lf 70927023611969)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362510361) (lf 108861046964236) (lf 4362510361) (lf 4362510361)) (lf 778327) (lf 3375437)) (node (node (lf 1279072875734867988) (lf 7822230222052832739358) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1630403) (lf 96768163708966) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 3539325))) (node (node (node (lf 13221568645) (lf 864785690951942188) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 7822284277342989189172) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306960629957) (lf 140749300564016) (lf 130306960629957) (lf 130306960629957)) (lf 69826975162455)) (node (node (lf 112710479093893) (lf 13690830915) (lf 112710479093893) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 81372987424776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 12618104422856248573974) (lf 3244301)) (node (node (lf 7822230220957885309074) (lf 6346391615862070296604) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 130851414065166) (lf 4362575917) (lf 4362575917)) (lf 12987084341976450695248) (lf 3473749)) (node (node (lf 122056462221454) (lf 123155906297886) (lf 122056462221454) (lf 122056462221454)) (node (lf 8412634141899923931268) (lf 127556503011396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911047) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 900818892459933748) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 7379562420672666271798) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879407054918) (lf 127557308317776) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 140204310323383)) (node (node (lf 11879440521) (lf 15033720928) (lf 11879440521) (lf 11879440521)) (node (lf 134702859460757) (lf 8707601867903835865096) (lf 134702859460757) (lf 134702859460757)) (lf 680011) (lf 3490079)) (node (node (lf 87421443301511) (lf 7895981168451274506268) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564735) (lf 96766955749396) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 99517413531813) (lf 7379562412976084877352) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1949806) (lf 57729259987013) (lf 57729259987013)) (lf 15638241449) (lf 1008892084880957468))) (node (node (node (lf 13490004101) (lf 954863182198366262) (lf 13490004101) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 9371909859828724056118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5839167571) (lf 1711431637323710524)) (node (node (lf 12013707411) (lf 7084261376612771282968) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 140746616209416) (lf 135801968418983) (lf 135801968418983)) (lf 6241820701) (lf 3277107)) (node (node (lf 7896026205551489900678) (lf 109961632350236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325151) (lf 96767089967126) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3277173)) (node (node (lf 88859811120682653817520134) (lf 7896017206044386557996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 96768029491236) (lf 128107132035269) (lf 128107132035269)) (lf 130307900154029) (lf 963859941058854942)))) (node (node (node (node (lf 1204363) (lf 963877533915988008) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 7896161321232462676012) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 134151559610406) (lf 44535388872717) (lf 44535388872717)) (lf 7852679221)) (node (node (lf 11610988683) (lf 954873085252239432) (lf 11610988683) (lf 11610988683)) (node (lf 167129056116776) (lf 116561923440716) (lf 167129056116776) (lf 167129056116776)) (lf 1098999269653364884) (lf 141304358772929)) (node (node (lf 86321931657349) (lf 7822284261949826400280) (lf 86321931657349) (lf 86321931657349)) (node (lf 516157) (lf 140746884644876) (lf 516157) (lf 516157)) (lf 778271) (lf 3490125)) (node (node (lf 103364630315148) (lf 100066161770526) (lf 103364630315148) (lf 103364630315148)) (node (lf 46734412161093) (lf 127554489745446) (lf 46734412161093) (lf 46734412161093)) (lf 7047274567) (lf 3441023))) (node (node (node (lf 11074183301) (lf 1008900880973979692) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915957412) (lf 9371810779537410097204) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707800064226900869260) (lf 129755526299716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13798700558169410289718)) (node (node (lf 2080497675) (lf 963886874261880899) (lf 2080497675) (lf 2080497675)) (node (lf 12282388627) (lf 91268592222216) (lf 12282388627) (lf 12282388627)) (lf 135804653068487) (lf 3211543)) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 6494001589552452780046) (lf 4094074909) (lf 4094074909)) (lf 141302345474257) (lf 3424599)) (node (node (lf 303139) (lf 6715425583125804515368) (lf 303139) (lf 303139)) (node (lf 5839069255) (lf 114362497499206) (lf 5839069255) (lf 5839069255)) (lf 15503777959) (lf 1144003925751349272))) (node (node (node (lf 13355835527) (lf 954862082686738484) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 8265006136212335362102) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 140751448047696) (lf 1712209) (lf 1712209)) (lf 16577896681)) (node (node (lf 14026907785) (lf 17046986878) (lf 14026907785) (lf 14026907785)) (node (lf 1098981675319574676) (lf 8560036922513145774088) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1810635) (lf 3227941)) (node (node (lf 118207768879239) (lf 7896017197248293535772) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309023) (lf 1212436) (lf 4228309023) (lf 4228309023)) (lf 1876163) (lf 3195235)) (node (node (lf 125905424130181) (lf 105564391079976) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259986953) (lf 129757942218856) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939) (lf 13087506460))) (node (node (node (lf 13490266249) (lf 12215148598) (lf 13490266249) (lf 13490266249)) (node (lf 16040468647) (lf 109964048269376) (lf 16040468647) (lf 16040468647)) (lf 16309199059) (lf 14093889002893308837950)) (node (node (lf 15944596496403) (lf 7084306412609045069848) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 82472767504396) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101305045) (lf 3359035)) (node (node (lf 1677910037) (lf 9371900838335818137628) (lf 1677910037) (lf 1677910037)) (node (lf 141300197728433) (lf 129752439291926) (lf 141300197728433) (lf 141300197728433)) (lf 7852630117) (lf 3252619)) (node (node (lf 15503532199) (lf 7527091331768779194412) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747652) (lf 8707755005684329529380) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1067481769849749676) (lf 10940039198))))) (node (node (node (node (node (lf 286739) (lf 774711505823563816) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 7527136367765052981292) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 135250937036836) (lf 1663051) (lf 1663051)) (lf 8523735147)) (node (node (lf 13624254603) (lf 918839882200670272) (lf 13624254603) (lf 13624254603)) (node (lf 16040583335) (lf 7896161332227578953792) (lf 16040583335) (lf 16040583335)) (lf 64327135158293) (lf 1153061708850118846)) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362526773) (lf 127552744914956) (lf 4362526773) (lf 4362526773)) (lf 14832738461) (lf 3506497)) (node (node (lf 84122707067016) (lf 7084306415907579953182) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922736) (lf 114360215797796) (lf 140750441922736) (lf 140750441922736)) (lf 16443580645) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1144021519011135528) (lf 1409392645) (lf 1409392645)) (node (lf 7046832169) (lf 7084369478396991160372) (lf 7046832169) (lf 7046832169)) (node (lf 100344827885064449117683724) (lf 8560181059691454447664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662517)) (node (node (lf 10537246853) (lf 1144024269602144328) (lf 10537246853) (lf 10537246853)) (node (lf 12953460905) (lf 9371909876321398472788) (lf 12953460905) (lf 12953460905)) (lf 65426781003847) (lf 3293443)) (node (node (lf 117110136316053) (lf 112160387203096) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 82472901722126) (lf 1548459) (lf 1548459)) (lf 17114587351) (lf 3244369)) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 127555160834096) (lf 112713432342661) (lf 112713432342661)) (lf 7986798631) (lf 810737553325326360))) (node (node (node (lf 2617368583) (lf 13087637548) (lf 2617368583) (lf 2617368583)) (node (lf 1417387) (lf 7896161325630509187124) (lf 1417387) (lf 1417387)) (node (lf 7449747527) (lf 8707800060372300988486) (lf 7449747527) (lf 7449747527)) (lf 17114783975)) (node (node (lf 10671480967) (lf 14227767363) (lf 10671480967) (lf 10671480967)) (node (lf 3557072917) (lf 1114120) (lf 3557072917) (lf 3557072917)) (lf 1108007568553951382) (lf 3473693)) (node (node (lf 30238650327059) (lf 6715371533333206204444) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559221) (lf 107761669537806) (lf 12953559221) (lf 12953559221)) (lf 140752589668560) (lf 3440987)) (node (node (lf 1368227) (lf 98967321215016) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 140750776959046) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 13282128667113555558440) (lf 810737553593761820))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7896125297933001785398) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791060552) (lf 140753863966836) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 17181884660)) (node (node (lf 936845489046913160) (lf 6641530511643681980440) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 3691405335) (lf 107761266884616) (lf 3691405335) (lf 3691405335)) (lf 1810525) (lf 3260711)) (node (node (lf 118208171532423) (lf 7896026204447548293148) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 108861718052886) (lf 12953575583) (lf 12953575583)) (lf 1892515) (lf 3211625)) (node (node (lf 8412526040113757855906) (lf 117659019165736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532526851584983048) (lf 135255768875116) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1071986469458493610) (lf 819744752982736926)))) (node (node (node (node (lf 1204357) (lf 878300894658461736) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 9371810775139363586092) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 7674638259462424887334) (lf 13758980235) (lf 13758980235)) (lf 139654017663206)) (node (node (lf 24740957888523) (lf 12885426211) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176731369638) (lf 123158187999296) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 12544308438262509879316) (lf 2105473)) (node (node (lf 83418980840614172431630340) (lf 6715425574329711493144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362526745) (lf 7305649320498383061004) (lf 4362526745) (lf 4362526745)) (lf 794719) (lf 3293509)) (node (node (lf 10268868744) (lf 6715425577628246376478) (lf 10268868744) (lf 10268868744)) (node (lf 614467) (lf 130852890460196) (lf 614467) (lf 614467)) (lf 15906676933) (lf 3441021))) (node (node (node (lf 4630814725) (lf 819749694678155308) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 100067638165556) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 129754184122416) (lf 114912724082829) (lf 114912724082829)) (lf 16443416757)) (node (node (lf 13758603405) (lf 963882483530252364) (lf 13758603405) (lf 13758603405)) (node (lf 12953460909) (lf 139652339056726) (lf 12953460909) (lf 12953460909)) (lf 12618104422856248672326) (lf 3482023)) (node (node (lf 117110136283269) (lf 123155503644696) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466222563498) (lf 1163278) (lf 104466222563498) (lf 104466222563498)) (lf 12987084341976450695248) (lf 3375445)) (node (node (lf 1288081174635470862) (lf 116558836432926) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 117111747289221) (lf 108864805060676) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 900809545872900120))) (node (node (node (lf 4765048839) (lf 878301994975412276) (lf 4765048839) (lf 4765048839)) (node (lf 1925291) (lf 9371909858729212428340) (lf 1925291) (lf 1925291)) (node (lf 5033746447) (lf 134153707094086) (lf 5033746447) (lf 5033746447)) (lf 16577781943)) (node (node (lf 9597722761) (lf 14362001475) (lf 9597722761) (lf 9597722761)) (node (lf 99517816152213) (lf 140746616209416) (lf 99517816152213) (lf 99517816152213)) (lf 761939) (lf 3408159)) (node (node (lf 87421443301523) (lf 8264898035527627112476) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 135249460641806) (lf 12685058205) (lf 12685058205)) (lf 942183) (lf 3318163)) (node (node (lf 88255274414894044227608610) (lf 8264961092519480180776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 130855843250256) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638257833) (lf 900827138327379996))) (node (node (node (lf 13490004103) (lf 864791194952532022) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101206729) (lf 8658002029)) (node (node (lf 1543675923) (lf 7895909108658213191704) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 129751499767816) (lf 65424633159703) (lf 65424633159703)) (lf 6510321693) (lf 3244337)) (node (node (lf 7895918115861830975622) (lf 7896071240443822080028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325175) (lf 140747555733526) (lf 17114325175) (lf 17114325175)) (lf 1990851) (lf 3482023)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 8707610890496253411364) (lf 128107132035271) (lf 128107132035271)) (lf 7315693645) (lf 900827138461597726)))) (node (node (node (node (lf 1204359) (lf 900812295390167080) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 7822338316140471222316) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 8560226090190170095654) (lf 44535388921925) (lf 44535388921925)) (lf 1108019665060905138)) (node (node (lf 42334217805837) (lf 1144019866924638272) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176328683662) (lf 117661166649416) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 134704470204565) (lf 8657838145)) (node (node (lf 99516339626131) (lf 7084369463003828371480) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557105689) (lf 8707754992490189996044) (lf 3557105689) (lf 3557105689)) (lf 8523604055) (lf 3391821)) (node (node (lf 1279072875734867980) (lf 98966650126366) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1663171) (lf 107763280150566) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 3359103))) (node (node (node (lf 10000375941) (lf 900814488306475052) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 7896071253637961613364) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 108864805060676) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351)) (node (node (lf 112711552966797) (lf 13691805772) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 82472499068936) (lf 12282405043) (lf 12282405043)) (lf 103367511432038389123694614) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 6641539521041959993372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 140747018862606) (lf 4362575901) (lf 4362575901)) (lf 1585337444088922192) (lf 3539285)) (node (node (lf 122058542669974) (lf 139648580960286) (lf 122058542669974) (lf 122058542669974)) (node (lf 8412670170696942895236) (lf 129755526299716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911015) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 900827139937992756) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 7527136373262611120182) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322848423588385046542) (lf 129756331606096) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 140204310192311)) (node (node (lf 14026924169) (lf 15033172035) (lf 14026924169) (lf 14026924169)) (node (lf 134702322458773) (lf 9445471630853560107016) (lf 134702322458773) (lf 134702322458773)) (lf 1558297154291384394) (lf 3522847)) (node (node (lf 100615985504407) (lf 94568469331996) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592311) (lf 107762072190996) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3490145)) (node (node (lf 95119098552453) (lf 7527136365566029725736) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1998964) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521) (lf 1008913529384468508))) (node (node (node (lf 92919001325701) (lf 954870335600754742) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 123157516910646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7718232147) (lf 2089087)) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 78074720927756) (lf 105015642742935) (lf 105015642742935)) (lf 761933) (lf 3424567)) (node (node (lf 7896026205551422750854) (lf 112160655638556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 108861718052886) (lf 1581121) (lf 1581121)) (lf 7852597349) (lf 3162487)) (node (node (lf 10847144912192639614982) (lf 98967589650476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 107763145932836) (lf 114912455598217) (lf 114912455598217)) (lf 130307497500845) (lf 963857187447791646)))) (node (node (node (node (lf 1335435) (lf 1008913530189774888) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 116559775957036) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 140748629475366) (lf 59928820162573) (lf 59928820162573)) (lf 7852564565)) (node (node (lf 13758472331) (lf 963880284506996808) (lf 13758472331) (lf 13758472331)) (node (lf 167130062790696) (lf 117661435084876) (lf 167130062790696) (lf 167130062790696)) (lf 1098995421161226388) (lf 17248821441)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (node (lf 516139) (lf 8781713105571002810380) (lf 516139) (lf 516139)) (lf 8523603999) (lf 3359055)) (node (node (lf 120956816359564) (lf 9371765731446508404766) (lf 120956816359564) (lf 120956816359564)) (node (lf 97926681079912863791333380) (lf 129753513033766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3506559))) (node (node (node (lf 13221666949) (lf 1008913530458210348) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 109963242962996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132620) (lf 130855037943876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13798732086115580952630)) (node (node (lf 2080497671) (lf 1008922871206674499) (lf 2080497671) (lf 2080497671)) (node (lf 16308953267) (lf 96766150443016) (lf 16308953267) (lf 16308953267)) (lf 122609976533143) (lf 3326231)) (node (node (lf 17044108140563) (lf 86871887822876) (lf 17044108140563) (lf 17044108140563)) (node (lf 499765) (lf 91268994875406) (lf 499765) (lf 499765)) (lf 1153045214564942032) (lf 3473751)) (node (node (lf 319523) (lf 7084360464600666636328) (lf 319523) (lf 319523)) (node (lf 6912925767) (lf 1622086) (lf 6912925767) (lf 6912925767)) (lf 9076870068535266164902) (lf 878288799225069596))) (node (node (node (lf 11208417415) (lf 963869282075697204) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 129757942218856) (lf 5436448841) (lf 5436448841)) (lf 17249001705)) (node (node (lf 14027202701) (lf 17046683715) (lf 14027202701) (lf 14027202701)) (node (lf 1098977826827436180) (lf 8707610875103090622472) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1827027) (lf 3309861)) (node (node (lf 118209782161559) (lf 98966515908636) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 134150351650836) (lf 8523341879) (lf 8523341879)) (lf 1876131) (lf 3260771)) (node (node (lf 99517413499013) (lf 9371810772940340330536) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 130857453863016) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 1144021518205829148))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583345) (lf 7822338327135587500096) (lf 16040583345) (lf 16040583345)) (lf 14295916691) (lf 14093889002892771967038)) (node (node (lf 29139004465171) (lf 8264898033328603856920) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161174) (lf 90169349013516) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101305037) (lf 3391803)) (node (node (lf 1677910025) (lf 117658213859356) (lf 1677910025) (lf 1677910025)) (node (lf 106115624304816) (lf 140747555733526) (lf 106115624304816) (lf 106115624304816)) (lf 7315693605) (lf 3277175)) (node (node (lf 100616656707719) (lf 7822239236948668891180) (lf 100616656707719) (lf 100616656707719)) (node (lf 936859236700815496) (lf 127554355527716) (lf 936859236700815496) (lf 936859236700815496)) (lf 130307833036972) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p27747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9400446a38d460022353c6a700111aa635480089b5316d41e342e3872a0b8a690c3971a41348e1c98d229b4f0d946574435872610d268ac5b11a29104e1cb841283db07140f641eb838a07aa0f3c1c503cd07a60e281e887670e4c1d943b987260ee21e6c39507990b060e582c083cb07140f24c8d868a32321dac39307690ec61c983b099af017c66b44c18b721302696c36f1a59341e1c98d06886710cc1da4da5865a0cac17e4da388f6130a6d0c14f00490b46061802484ef0b44197427184e20c9c13b4d9f81f606226cec0571b3716d467d4d8b8bbe17e26acc58f1b1532661b58c988dd31c043744d1d89b6130a68bc5271a2d33ae2888d1c99af071c17c8cea8c07141c30147798ea61cc63c687308ebb018c66b4495892a35620fac1bf03e907ce0df81f28e7b135c39e87830e8d12f602e8cda897312f425c44c1872a018426083cc8d7f140c24e43cb872a015c1e540078b42177431e87790f021e1c380875d0d7e1554003814c9b3316ac2ed46e18dc20a7237ec7990dfa0c826c2c5851b09365e1ca85af07e60f2a667c1c7199d128e3288300893f127c26d84a29b2b0d241364d938ca213221dbc393076d3646282819e8dd70cb414646e18dd61b826c7c32705193636175863c9b170e4c01d8d8a9a9306fc6a44d8b886e0ed225cc4b909c936260af818c9b0f19042b94205838e08123b8c7710eef1e143bb4d498b4e35226c2c5df0bf918fe36186ce8c77093c197419b833604e22a7c63f0a9e18ea6c1c1bf0b4e0bbc0fa4d8186ea35fe29581b69afb138421c478b8bb2100a265c39507da1e2a264c4c909be132a676c06319d9321e23d84c686070e4c643430186020ca418146b98efa1ae26bdc00f001605b26bcc00b02dd0f1e1ca83c685c701741e542df85c60c9416f4d7789fa35d62908540999f018c6674d7382b214a42634d718242141424e4d6f86720d0c4f84d6d8d2e1a4c4f64d6b89b235a61b7868882eb06045ae417182ea005c0b84d138c96344a5c5cd690452087c5c54d699592088455d4d67956a2b341668aba9acb071401c81e49ac70d64289842c9ac30c5c1848313122d357e5ae817d16d5357607981309ab713f42a04603803a028c64745ff8c0615642ff4d59892613926abc36b05f53556079816e9aa703cc09b4d51825a0b726a7c69f0a8d15261c984fd09fe0ee22a3c54909b2151a37bc79d0f061bda6a6c3930b260ee428284970341352e17c86688ee714942a0447d88fa185a3b3c7670f0e1dca6a4c2e903e9351e1b2837e8eeb1db43ba4d45856e0cba6a1c03f026535060e385b70ae51bbe3be86ee8e531d3c39446eb8f0a1baa69fc48b1a7b1e3c399c7830e651e2e01a83b68d571e2c3558d3b8ea614ca1cfc38b073d34e669c8d3b173a08245c54d3b843a084c5c04d3997062e9c1078b949a6f04145ab41d1837a074269ac38b0af20f7c1cf4d3381e604ca698c52b06ea1a2a644c36d191110b621685329a5f140c1d1843a9a5b149c32b86889a570d740a081ac9a530d0c2f8867289a314d4216c37b0eae1d643834427884e13442164d2789d214ba692c4b307131ab4368413b951e1a4c5584135826a003c09d438787120c8c1c34d23807e0eca690c5e508250f3e03083ce9a3f190434484df0c2d347629a8d1b8cfe34663cb8750995f0a8c65743cf872a13042dc83ce9a2f0dcc3464d158b1608bc2ed4d1386de1a1a688c2bf065d343e281843e9a1b18bc33443ef872a0fbc2d783cc9a170adc17e46fb8eda1bea684c393038a010401244358b1e10d41dc4d078b2e01041da46db8f0e1b6a682c30711f1340e1f78d018b5e33ea67fc0f5065d33f613d8279065d0f261ca83c899f70e541e54cf98b6a16f41474ced872a33b2359c6d70a6a1acc3ad4cf7864e0a4a672c01d02ed1b3667286cc99eb18141494cf388ae1abc3694cf18ea214d2677c5df0c1d33b62de83ca99d716ec1024ce988d21502673c35118dd1c7e38f8ce58f321d42671c12b02320092670c115024a0092637c50518dd337e281849a99bb04740124cdb872a0f3a66ccccd0a69335e1ca85bd079d33561a483828d6b1df435a4cd38f321c7a35dc76d0d75334627f843a999f16f410247398f321ce2391c6c30ea51abe3578722999b31ec3a94ccb8e721e643c447418eb21d02356c6ad0e7933262838cc78696068a387c70f0e9e1b7a05bc507016d33160ac818c998732e4660c5df0bf532fe2d9860e997b091c1474cbb8ac615a43074cb98aae15643074cb78d621e4a65ac08d0bd23292659c12f075e128a658c7970f1132be1a4837e995b0c14655c32d052d32a605a81a2994f07240e5832e994b091c1394ca38e0a1b0e3c686c2994307541a6826c993f0e5c1cc84e4993b11d42594c9b81f6186424e4c99856e325e123834d065d325627d8194992731ec3824c91869e047c0d04c8f8346067c1a78136991b13ec3384c8b824e063a644c157036d321e2c983b6990b1b64641c7850dc11c263598708990301c40ad818c98ff03cc0124c7d88f6127263dc78d0f1531e63cc86cc98ef1e7c36ac7590da91e5e3cc879698eb0d1c1bf4c73869a09ba364c7970f321c0a05bc0b706a2068a358c6b10d9131c6287853498df04840d04c6d89de0cdc0ca4c6b8a260d640d64c6980fe063a29cc40d087114de29c84cd0a6d) (q (ReplayFast.packedGroup 6 0x7ec74e4f1b8b2a07b278cc1fb04753c5e1b982958c92149c3444291852a0cac1484f1582423642776c34f1dd9198e2c986629a5313ac66c8d289ca710247294f138d1e151a788c4750e553c3e0fc83009deb195c77a4f0d8242126a785c1f91e1336941474f078b1607b2782c5230d323c0e1b9868a9e03140464846c98d9219f277fc0af033d3bf615480d305253bee08f818e9df3120c07c4ef786961a3c1c1469d8a021a747784ecf9d9e1e3a77ac15f05fd3bce1b0851f0cfd3bc629185429ddf0d94155837e9ddb047c0ce4e8f81f63a3a63ac36518e93bae1a08e5d0c421b2c3ca8ed89dd30d1c1c14cf5817633d2773c64b0d113b9676c8cb703313b8e27e8e5e9dc307e41474edf8d360e1a76ec32706460c940fc828f0d020bf276dc34b070533260578cc898eb0aac63a4ed98be213dc33a4ed78a461a642a14ed589ee34a266ec079031a038c0c780f300b2031466e4ed3881210a2768c079031d3b3e399848e9d9b08046ab4ecb80e603b2764c61919193b1e1ad867c9d8b0cfc31086709d871d042594ec183aa0ae416c4ebf88121caa75ec06103193aee23684ff0a813ae6054809d00493ade15b82dc9d6b138421f4417882e122a759c43b1d63163c1db4eaf8c6604f41804ead992619ca755c4e3087d1bde37b867c9d5310242114ea7824e1272752c59307693a6e1a88e9a9d47148c2a04ea188fe03e274fc2011d3b032414647378d961cda74dc5011c993a66056819d04e609b408e8e978b2207aa66ac3690d36335274ac11f05b93a4e0ea82da9cd30d241518e689d2311ec2624e8f8c320b7222cc40908b13a36386843e9c8f156c7234dc78b66371a745c36306fd3a262928c888ec70dc43b14e8786c219f4742cc77035d3a0e2dc83c69d03040c0ca4e7f865a09ba73ec47b093139ee195826e9cf30e6c07d849a9cef04b40d04e758f3611cc37a4e738e66122a738c2ab1cd139be1558e6d86ca0a4a735c6370cf939a61b283849ccf1a7c72d4e6589fa396c731c4df0931398634783869cbf14842a14e5d867613c404b810d03311d8e06587629cb713f42a14e5985620e1a72bc0cb0525366665c8d989cab0aac1c34e538852394638d86c68e831d043cf43cb8b720f2a380c7010f25393e2ca81e69c9b02b40d14e4b84da092c2fc4e49807e1e1a723c5690bf139161b18c749c8700f40f24e4185561d8271fc13d0c660bfa71ec1f9051938ee2c581e69c7314040d14e3780c20f2271ac363070538162c18e049c67060c6aa4e318b1638be01981e89c5b086c7024dab87e636aa63fc05918fd38ae07a82c09c53148c3444e2780ba366a0cdc037033604e4653876e9c4b00e40f44e138b2e384a0cdc0370335388e2cb80411bd5388664c82049c3f00f42ca82d703d53876230892e9c371cec2574e1980760eca25fc4bf19b5385e2bd8e049c2b165c02083b89c2701041db4e1187d210ca707c58907ea10ca181c03f060510ce01d84329c13162470441d38592074a2c0c0611a01074e2c081d29c1b10342f34e0b856e0bfa2d1c5a303e538261f583b49c0f015404045c587b21712702c02904b60742701c02d058e074a700c48f0e661d0a6ffc2b706d60bfa6fec4d9098d37ee2ab8cfa9bf3155c0f44df7869a32926fac15301f137ce2c581e89be3126c6f7c4df0a8137b6317849e9bd708140f58c9903d137a62cb81ea9bcf0cac1394de58b2e07a26f1c03303c9365e02b8d969bc3047c6efc34f0887141c0d0443d887a13742214ddd8b52013c64181f29bb703cc1688d549bb30db417f4dd786c60e026eac5331ba71bd43a94dd1857e11f26e7c24f0ae5125e24b83b89b9b15842fc4dcb8cbe151a6e4c62f09312ca61b7832e8f1b1e345944dc7997619626e2c6c318d92e3e19381a28f1b1e345948057170e112c66d85b5171d370e2da8cda9b8313f424d4dbf86ea36f629581b88cd713fc21c402b805619aa6ddc23301011bee37d80089b7300d46dbc589076936d61a581a09b670d9c0d94db1838e16dc10280251b5f0af407c47278936138c21d470d89c215022e5c7270e1917263b285cb0a9617223c6c78d170d0c0e24b83029b5b015c1e44dab80ae1d2a69ac52b037532ce207808a995b0dac6564ca98b0a176a2cfc0470b3e07ca3ccc255058a0c82335c41d1a69185633686150cd51e362248b848f0f163c1da478594c624841858a3e8f070dac17e477f8b56176c34c8cb88efb2ffc1138bf48edf026c012476d86da1d8e29281b88ec31a7c1c3475f8b5633ba3acc501069e068a3abc6990a8d1d3e280819e8d771aec004474d8b7a0f323a5c5af07991c2e277853288670e4c21943a18a0632ca0e7c507195106f60de81ce83a706f40e941f787160e820dfc1bf03ed07c60df81f087870e341e146d78e161b5a365c70b0d951bfe3ac86fe8e3b1d643ab47018eb21c72354c7010d511bc638086f08d4f1d3c35346b78e9e1ada38dc76f0e351c4e3c187128deb1e3437a43218f1a0c8238bc78d0e2d1cae3cc872a8de71db437946a58eda1a923a4c76d0efd1c9e3be8726856b1e1c15a46a38f0a1a8a2aac7630aa91d1e3b085548e8b1d7c2aa44d78e9a135a3a1c74709ad1cb63a484d68e571d0c26b46ff8e96135a37ac74509ad11e639684788de71cac23c43218dfe0c8215ac6f305691a9637a82b48013) (ReplayFast.packedGroup 6 0x6727d4c2b71f51349628c8d24825b04b463e504b86b61a4c1bd504986d21a6c7744c9399260dea0ddc52902d206ea33ac6cb0ce9411e2958c9e9d9b13d4766504589ea0cdc766c10503290b5e0ad8ecc84d70d3416b826b03490e0673d8380a0870d9c1c150418a3e0d8415b82fd207a4016319813d200940fe1a28c949fa3120432186271fa1349623a8d24a0070d8428f90031de531de1b08c769ff30d147fc503d856e0bea817c08d205d19d63ca8674a07706dc02c81b8a0730d3409480b3033940de3c487971cd540d6196826ca06714641b08e6b0296400a818d031043e08545c05031957a082c55d4b9d973a085c10a8ac8973b2e741148abc859f0b3c1974bf181f6062a570cae1043e2fc2817c6b11ec940b633e8e8f0f3540ae15b90298c960bf2813c05302e531de123828d197a02ec3028c770dc140961b3837ea0470a4c14685b72043015410245c787a2171a63bcc771de53ec61b98fb0a03f192c7b4501d86e2325a80dc65102d20bfa7dac5051f69406628f8d2aa02f13dc20f867284fb09f417e5015867219c2346c6570d19404e3198f86a02305640c441278c5e049c16f500f8b6619627d8c60d0c163ec2806c3730c1a0a3c2dd8fb6a01707e417e50098bb219b2803cccf099140167c3900398ee06b271fcf871c7e06b2800c4db09c611027ffc1cb1f913fc61ad8ff099eb3bcc67a86e09ffb32dc7b24ffb8c9604f417f4ff998f61b0c27d8f650ce602347fbc5e91bed3ad626c8eb49feb092c1974ff3869a078431682da9fe33e043c44da182aa36827f7cfdf192936f61ba80bb1b793fb60a78ea09fd711ec6b84fe989f619ca7f3cc7b0ce53f8e15c8c9685a313ec1a28fe30329033606682d09fcb1a3c76a4fe3996e3232644c52b19113f8608b812900493f7e651837a9fbb11d47b34fdb82e606da7ecc5d91be53f5e19683271b9d3f56196832705b53f4e08980249fa30aec30b4fc59f8a17ea7e7c5d31f853f3601e81e89f97236446a85729a3f0aec3138d1e9a2f192468b4fc9857200927e3c87b061a207a7e2c58d0b0a19a27e1c62d0cd13f0631686649f630d3464b8ca7057615ca7cec50307463e7424c46558caa3ec27dfc1fb019a0a427dec1170049016e147805b05253eee12682969b9f329c6e7832e9f7300e46f9405b80b608120d4c14b035109d613a82e09f6f14ac1ba868c9f6b04b40d24fb38c1a15ca7d8c6530ae53e2e2828f8a9c1b092c7064faf991a3eb607d8619093d07d664281f49f5714640d74fa986da0cba7d3c13d03113e9636b8f669f470dc414b4e77869e39da7d0c14b1f3f14640d64f9d89c610e27cdc127093d3e660968f9683b7076c1214c73848e31ca7cbc3a3093d193e2b9864504060bf213ac32d04e91916322864f0ae5376615b8dd89da70d3c0d04e23845a388a2e2c3411da516762ce85c48c0700343014d518c5e35427b6c3671ed93e562868c9c9deb0dbc77a4f23867e3c8a7c9c47b1e193d0e28c8f429d0f147c7434e95869e3a52740c33d1d013a4e1a68e92808f011c0f946f387221bca23cc39108f11a960e186a4856b070c15a4f4186823d027c3c51f1f0d39ae1af8e6a9ecb0d147b24e9d85523a72762c4f31d8912fe2da84be9c67014c7194ed986863b62726c3511c9939de2828e768b3f084c2cf4f91869631ba24bc593092d37960208de49c6308dc7184db987f236e23a6c0630e993e3e1b08c790f2e147c7c381ad0c6604f42634f4189f23d027c6cd071ab209b27c5c1a1034602146714f89825606926a8c2b71aa13e1e1b0867c9d1f0d1427d86c318f606547478c8c9f0b13cc082834503293e0e0fc8d569cd7145c7354d698a4635a27c0c51f18f21e5c0d682eb0cf93dfe34a85110a653df6317849c9ef702b47764f798ea214ca7bbc0af1e293dd632582fe9ee714343854d259a4a06b27b8c34f18dd043e0418027021d3dbe28c814303593db615783849ed714cc68ccd190cf938f61b58e3c9ed314ac1ba86889ecf102427884d69d4f136426f862f1d4d055e0ab836d05f539fe1a681d51cfe3a4a7b2c4fb032d3d8e28381a29b0f191c6c34d3586ea34d27b0c51d19e606aa24bc03f092d3d7e02980f3030605ca711c0550b76388a7aec3a308093d6e02a805105190746017858303a1380e2c18e029eb333643394f5380723d4a7abc5610bf53d560af81889ea7164413581e89ea316142fe46e18a3e06ba35dc4fb068a19ca2d1c6e10b45043e35d810e9e9f1924261439f805e160c1cf8e048ddf035c14643f78b1e00d41fb86ee873f1c3c1cf4f4d8bbe16142fc4f4b82be194417f4f23820e3c8a7a4c5850bf53c6e01e8f1a8dbb096c36e4f47807e35726a0c5df1a81385e0ef826c8ddf10c41da40998106026236ec6dd1c2d1bb636d86ec8dbb1b74377829c9e8b144c7944ddd9bba1b627a1c14303553d0604b81969da711842758097032e39447694f3f8bca139279ec1c9038e0a326f6c4ef1d0104be0978dec9e77144427786f49e370b5c78d4f39849a0a4a79bc393072e10e2769c4eb1da53cd61b6852902d206da799c40507fe16bc66d4f3186da055c0d94f2f8a5205640da4f2d8a5205640db4f2b86da05940d94f29835e3c9e36685329e4b02ec0744f2389e6188433a8d3d1e3d3c8615480ea9e3f11d42474f1d823e0b7a74ec3270646))) (q (q (ReplayFast.packedGroup 6 0x458660f866f1839457e06d80e10879457610f8c08a0f3005c83c438186920e02387cc0918ce00bc0e9870f03ed456e6208c430cde30f257acaef15ea19bc5794e7d89fa39f28acc7230a6135f627f8d7d0a7d455e0a0835d15b5455627e8c7ca2a740fc8a8c63f0359453e740863f1edd453628883390a6a1d443a9879718f63b1c33886330c3219a28a5c3730d0d3b3e76286211d9d452619e819483630d840d841e783ca079c005855704093c362828f0c9f3318bc7cc41a986ba06a27f6c1151fd935461a78d509edb0d247b64ded867a37b225fc061097d3a661a88e989bb701646ed4c17843a082460b51478ca2130a68dc5111a3614ca87ed0fd0ea145068a080b8a28b2b9c1ef8aeca2870d0c3385141803a04ca89fc341032d364e0af8d92a27b3fc476a4fe786723f9a89dc015001602e26fac1131be944e628885130a1a26ca89bc593077132de65b8ed4a26b0d647b7513380be3552898c7530a6944be01d83b4a25b335c261425184a2179a13ac275076544ae28884d0a2530cdc26843cd8aae0f32893c4e309ba1272892c3410329346668c8534a2470ca419182daa2430d6c2685111838a444288fc35b19d5351e1a38d46a23b0cb415b805aa237003c15c811b20b53ed61a78fb4a23311fc0bb4629857618a288bc3e3187105b60b684c495bb3f840d0422995ba08a288ac08d22270cdc0cb5111839209ba825c339209537d62418df4a21f341c1d88d230b260b7a37bc589076d0bc61af86f705e144361ad8c92a21739ac52c4275808209d27b5c5111ed504a61a781290076067256ec227044a084456e5109869e3ffc16e82db038a3f82883c50708713c9e0e28f268d67144c35981aaa20b02ac01251038abe15b430051018b2238ba6fac2b91be93f4e1ac837a8c5318a423e4f27838e08ea60ccc4518aa0f745754c138b1e0ec25ffc0311fa60202329c36f0ca6430a594c14b15b52b9636681ac95b7144c79381ac84470adc59442198a1a14ca106c20d0432083c1118ada84332b4c10c8bec841b2ffc576820d183109d61a6803b007e09d2114cae5182608a456c4ae5842a085c57240f98572044c07c50ff84162e0a87ecc791a5543ee1a78fc9994e3f241974c938672324c80a4f63815e3d8a87ccc7b1da93ca629a86cd035d2d9628983591e510606571818116c943de28684ae99eb1e5c63c8247054a0dac67a50f58a0a3932879d0830c7e3e82878c017001604e283fc62520fd43be7a08ca31f793c8603c8f20a1db33840c750c993d60c5c4974fe9868a1b0c63d8f651fd2023486450eb996219ca67ec15b04020c0217ac2f519f943a62c2858d0cc9380e3878e029f2714147c94a2d83f2369471e49cf945a273c4e2830713b5439e059811d033943961ba901f052a05ca871c1ed007a063a05ac507023a02d284ec151213901460ae8051031942461a48365054642427c4c50506a202cc7c44e1f834a387c13650e1869238d2849c36b2125437e1b28eda816b02d40cf50dd867219ca240c6430902130a78fc1071e3d40161b581f906c2147c7c1900505f9436e3288666a1b332e46c550d78696410a86ac5ff17d2419e8338a22992b422436742cd859a3252869c26d0bbe16442fc50d1899a0652867c649190d433634d8e34a197023413650c98bd209c2863c657190d43163478e68a1870afc17e50c1854207e41b58c76a17f0a840fc836b197942f624d849d0c560ed285dd0b10cfd42e62b3856d0c1d42de63c879719e942d6302867a9ebb17647ae50a1992a323407d90a0a167420c65b8ec4a16342243cd50af838a071c11e50ad857a0bfa855cf3111fd1a361b7868ca1530c9417f41bb86da06ea853c5d90481427e84f8e3ca14b0dbc32590a38d361a22850c61918f9427e1968f82a1130d14844509d857a3e0a84dc2f3051942662c581eaa12f189423e509584f23692849cc790f2e38fc1968cf4a123091c65a879b0d9e33d2847c58b04e1423666f84e31a5d422e30c8666a1131b0c63d8c95210f0b2c64650858c5618947d942cd859a3232841c33d09ea04340ca4cb5868a13ec3618c7b196933d61b08cf49f430d747d04cb59eca32d433950818d86065252ec0411bd128b68408a2d06262972840c309061a28e283fc62b0ae519d627d83450cea3d9283ec4e1087541ee1cc839309313ece3058fb282cb059469a5079801604ca83bc2dd007a0b6a83ac35f1f021b02839c51f06c206b2838c3611f011b861b086e0a0df140c22084e3094141b61de8bbe8b93320c1e885c8a0d70d3c3804e25a0b600cc16c4701823e38947764427884e1c0476a50698aca16cc7dd8024a0cf17c455040a3849a028c65950658b16161c16f50638c0a02ec148506188f6337e1d18cdea0bf16342fd41e38252078c16f505d80be0a42742cef306c2147c742505b85b216540f44627856e18b4313864ea0b311ec28183a30931415e3cb90570c0a3bca82bc35d18f21e5c37082ed01761bf41228292a0ab05940b08024a0a7413c828c05f05190bb61af851f1f0e0bb40d6504f85260a342dbc5b70409413624184e49f7b0cd41bd4603856e0dbc7fd41cf9cee0d3c2838de1039e180c7de8ed2a0370db480d412d8c5e14140964e258b2a389416c4e3f8a3e0d8463c87971c7d3b9e1b78ee68b2b0b642ca82dc80730d3c09482df0072) (ReplayFast.packedGroup 6 0xaac7224683856e3a3a2c1c2ad03aa09c2284c39507323d3a226cd3709f631c42c18509089a0e4c3a986c318f645e481f8f65191a1aec07d808d0c3217a483788c88b0711342c187530d8631ec7b284210d75160e69b84fb18e1142669b84fb0b0614d428585088b0711341c9875322f23ebc4554509872a0e6429a850d0a2222bc7a788ba889b34dc2c184fb072611347d7875318e2460a226c44d119101fe1ca83930bb201fc200444da30a22942358485089a34dc2c181910a12327a226cd3709f6142c8c085350ea21d4c3618c7b207e32348c484870e5615ac2b283950726310c61b844d187e1a0c30751898726142c69b84fb230214d43a98faf1191460669b91830b0746042c191878a7614f464f51859a6e46061c98bb09a6f34dc452517b8d8a1ccc246516d8ea63cda1c2c34707093cde28785329a6f460422e9185230634dc27f8f369a6f0644011801322da04cc1c988b711921eec8bd8d36a30b11741c9839500f60ffa8c1c56b0aca15742b78fcaa30311741c9850f0e161d4c3618c7b22fe3d9435d808d0bd210f445b517f868a1b0c63d90171ec945f623088b69f5f1b0c63d8faf207d45ee20e841b1c0545e63618c7b207e1224646516d87260e6427e916d093645de30c80fb05a145b61c9839922d945d63658f66a2e7148c64f517187262eca79bc39707263cdc21d85e91ffb0234701cffd0d75160e1c98bba83ef30cc2568b74805b00b42c1821b1c0607da2f1c5df0bc60a4a8b7c1070206252a8b5c34b1f1545965e88bc907b22efa8afcbd1044e2e925d3c21b04422e9a8aec221043630b28a6cb2f0b3b11245e4457b8af608742ce50a387da36b26b6cd6d2146277a864c44d0e55428e34889daa13723843488fcaa08313b48a642fb8d260bea2e1c5770b8540f632684c29f7316a41048047190a0742690cd2109c938b62c991549afb1a547634c678696067262ec32d213530d61ac851309a12b861a48cb495af1a4c82046df8e0e1ade38e870a8d6b041481f854b8e463dca04cc369214500a6014825b01321ad435b854b0dbe38b2372c65f17b51ad602380990d6a1b922d6c12f0b5a176a10acae1042a082c56b4af5815e10f240ac40d087d20464088815060e202a132c23504ca3ee239ec73d096d1c3e164825d03791b266008c630aeb00bc0e944c18592310217dc35b0a2e1b24825412fa2d617542c585d30cba18cc63382df01f604bc4f08a7d06320c344908a631e3a19443258975152e2a6c349835b0a2e19f43a6879a825f197c32e85850b12456c57a812f18ce197c32e85d30b1616142c485d522d616b426082fb219245ac32f85ad0cba174c2c585850b121754633812f15ea130417d8a5f0622247c78e8971073a2a0c16f855b0e1e30d43248a910d2215d45474c3581f618cc5468659186a2c745474c3588ea43dc39d874d8d8640fa387cc670cba162c8b5865f0b5a174c2c285890baa04bc57a84c1073a2a0c3878a8f0d222a4432483bd15190bee1ce8a830ca2192c15b8a9105b60bec8b98c348983121426086510c960adc16d82fb186a1a5c349813b1afa1d3261acc65181231448b2821b07a630d40708c5c89830c3424284c1207a43266328c0922ca082c8109160a07b1a5c3498a7714f22c7627f8ed695eb04bc1ce85d513c617548b589dd0cbe1c3c4f5869717b51c3e2c485850cbe35f22bac4ff1cbd04be32f865d0ba6162c2c285890baa45ac633812f06720b7c07d86330aea3c74093897b13ca13ec1868a6f0ca2192c15b8aa515563fcc3498517143e45dc6328ec704c21e6c36181988aeb197c32e85d30b1616142c485d522d6319c09785751cca2bd432582b71fe61c3c18c893112161a4c14d917718ca30d4130916501b62c72387c9ef13761a4c63285f10e1d3996186830f12012bd64e88319123504be89189dd1512049c097891f00d20c4452f8af50102014c02a903c996313fc2a14c678cbe19742c485d522d6319c51d89c71962127c07d863306320c3448a8a2f02421944325895f149a294c34985171d8e1e6c3618c6d1cca2942658c5d518ce271c8b58a3b0cbe19742e9858b0b0a16246588a3f061a28bc32590c90d26456c604915d22de086c57a915f186932c663385d5138e45ac51d865f0cba0c34517864b22ea294a633c5d30baa45ac63389e1062629f2633c65f0cba162c2c2858922d645c4658917918ce45ec1648c00a2f719bc32f917a98cf0c2452f864b1522319c3488e65151d45e61898cb18baa45ac4ee8cb122f217548b589dd0cbe192c4f7869322f70b248bbc58b181132c62ea916b13ba162432e849f0c660c1c18a89d112021944325812113ce27bc4a885170d2632346588ec6a2e3197c32e85d522d645c44ee89e50c4245dc8bcc30713a145de32589ef22eb1a4c6335171a2e2197c32e85850b1245ac1898a890c420c2452f864b1522319c8b9c6911afa2a3a8b8c65f0cba16142c485d522d645c4544831313c945c68b8915b073a0c4c541517193c60e748ad516f94920e74522474d95460e7455544c194de0e7453442fb86460c94260874d05f545b627e8498a2d7197c72a516989c6137424c5167943e17c454e50c994a618845554adfa192294256ad16715aa082c56f5167843e08545f74d198a2234626bec46d1af945968b1821f15e9458e602866f1811)) (q (ReplayFast.packedGroup 6 0x11343eb8f0d118218c43108b91043607345d582a3107d1f260fa856b072a0e4c03d838707fe1004157846b1ea220fc83381cd17190e0e3e483690d360e0c1a4884703ee01fc41187bf03ee01fc2ae8013058607ac3e6c1cd17111f263e487cd0d2241ea3e6c1f50fbe426c22647c98aba004c3df82c303ee01fc0f5856f07260e64786863117ae0b245c447c38f123b123dfc6db112a1efc22687c91ddd1efe36d81f50d1e1f0c34887be8f930d2c1a387c88b8b17c42e247bf912a21ac3df88e08f871a3c446886321361efe1b48ee88db707d42b585650aba15bc36d87cd0f7d1b6e43581f50ad615942ae856f0db61f0c3e687e88f8707d42b585650aba15bc3e187cd8d2e3f2a3e1c6db00fe113418987c28db707d401483930732228434b844d0db61f3c78684ed0f9a2274407c75318f63b123f4c7bf0fd213b436d8393073201fc7868313103a206c28687ef8d563b123f4c1f500522284431807f0626207a3dfc7e9089a00a43e7807f0f860c343df47e98db6008c00d834f023e1fbc3f486191d2a0ca415b81a1031e062477684d902ee033c0dc47ef83ea00a43a488a08fd31b6c01484ed202a1e4c38e87bf061a1f3403f821910391f3610c889e8f7f113444082b70f9a1fa403f87bf0fb91fa622681f5005222843e784ed0a223a5430c8ccc8f9b0adc22680290aca157400d80130f9a1f3c453834f023e1b9c16c81f91bd51f36226807b1df61f723dfc2b700260d3c08f8c9920b51b9e1b7902a8db70ce42268029072a14246c986e710e21f34442807f06b6204c36d837b06260a6c4278f7b10611b6e1ca8d9307320e4c3e68f0d10ee07d443d87030e0a1b6c63d8ec5109d1b9e1ca8d930a1200a43df86e7114e01fc18688268f7f07d401488a100fe3f1a3a4c07b1df51b9e01486e7060e0c3442b807f101d1c3e35086668dcf13b419c844d0dce19cc2f490150c3214441ab8029072e0e4c186870f00fe1f3c08f8f1d202207543f788391f0217c43a888990a6a1174883470f8aba004c3e18f1d1ef607a2373c50900521e2436d830d0dce229c03f88268dcf0d5c3cb8395073214447c08d7d0c66130c6b984d919221efa36dc79718f20e546c985090f9a221408f85111afa404431987e9099204f463546c98a2235f231cc23703d516a6237875683eb07d43478029114a15d623785468983148426143818c6219b211cc8b70be2211a0fbc029114907ce0fb8c2483a330a45f982611621011e11b85da805f14042a1402987262ecc69b802907a62f22014c047005e462c8bc8b41046e08e40148c0906f207ca014cd370982011c017917900520e4c0e88c4318ca2fb406b8b5083a3011c017918b22f22d0411b823900520de40e8825d112a0e0442341d1808e34dc260804f03a2462c8bc8b410052081c1c98c3d0cba2f9c6a486e30db6381406e8b1a8983011c017917923162d041198c1f06f208e40f9c38711290746017918b22f22d04119802903a2458460d41d1808e00bc8c59179168200a469b8207009e16a40e886e303e5074611b820707261b6c2ba81d10d9213022bad163180113062ba8c3c83a331040e88c62808f462c8bc8b4104722e92017d18b22f22d041198237047234dc10383930cc2197c0238c2317ea30446188c33005e013c26040479682197c330918b22f208cc11b8239005234dc1038393168e16a4027863903e61b8c36d804717ee3104364c57f0e1d011e8c5820722f22d0411c82330cbe34dc01482370cc22d1c2d48047009e07cc37186db072618e40e880d71675074612e81d08c7330f46008be718c600bc260cc851a91011e69b918b005245e45a08239046e08cc3308b470b52081c1c980470dc61b6c26086c91879130669b918b005245e45a08239046e08cc3308b470b52081c02386e30db60e4c22986390afe09740de8bed098118e669b918b005245e45a08239046e08cc2b286610cbe2d1c2d48207008e1b9c3a4856b180a301c1748c030c2218e433b860e97db09747dc4b4797da306c60e825d0592211c73f886a96830e4c8c48d36967f196c6984af786e23cb2014d17901ba45c45e8918722f2038406b918b082a34dc1038393046e08cc57b8ba5160a2e6c0148b8895ef2d1c5a08af716762cfc6ee8e04a2e334dc1ea9170a30f34dc8c591790726461c5d98b8907aa08dc5e85187a2f203845d28d370726461c8bc856b0aba17f406b918b04a634dc1c98bd117662cbc1198fb91735462e1ca8bbf07a215942ae85db23152d2e2298b4aa3170e4c8c4cbd1230f0f545d95185912a1a54470509b8ad615942ae856f2135460e34888e0a303448c68545098a4e14228bcc395072645ce5d98bbf07ae2b1a666c533199a40528a3c3950732451a83dc44d0fb93ebe1b881b883eb11340fa85010fb907d67d7844d0a8e07d48b98bc90ad6159430791790ad615943078395178a112c596907b0fb945e62238bd4a0f70e4c1ca83fd07fe008c009807b019e323c330907a9f5f11bc0fac8a517b6461c1ca81f522c93d3e29e84e4889b0e4c5d9844d03ea34dc1ea8bd09a6f0e545df41f5872a2efc0fa8bda990b32140e941f5a2e20f5c1e885650aba1b943308ac717ae2f642d285db040e08dc1198b89173600bc02782e903ea074a65bccb71e8122be0e081c30641113622691831a6e22942378bc89157) (ReplayFast.packedGroup 6 0x111622284470dea1e6c33d4ddb89de3dfa6e7c3391d5a0dea692c29919491de634a8d24891f11d42988779091d371627385010a0e29dc53484610a1e1a5c19c8f588fbf091c3ef4db1848e05b415287df851a32943ef826c9b47368c78b8a729b47338c4b483590a46150c27f8a6909fa29bc1a284e70a3244d423a81ad123604f47b386cb1b43367c0ca4d87877a12c26bec6c318f642823a6c0fb0e9935e624e8f47093135a6279854108ba11b42378a6914c610242f88c7d873a108a096c37708f604b448d81211fd63e4c32d862b1ae6267463e86a118e21d3c7088d7498fb11ec293869918fa131c53b8789027a31e4635412d825a0c545174c7d88f621f429386990c92139426384c314ee0184276887b0c3231f424c866902562cec2078e088d0b149c3424b7f933a246c539817102862dfa6a0c521005d2dfe3498b7e9a6f069c0bc84a502e2050c5b54c9b8d8631ec81f8c9b0ce134961ad8f6a99c71404778473789ea043439b477782863492131c26304d20cba36cc9dd0d2627ba0e9c1d30c221b643bb863c810b021401b801299c306e466ec323034533364f5869713b9328e2b082b70ac6155c3274c9f9bca440421e46bd85be379483742e78c9635a20a6c05d079103c607882e7056a1af40a64c8589d214ca087d03f021e3d9263fc4750a1a12c2638c5211b453196290847b2079318e0a8815b10012b962898ae50a61004e0098c7e98af004c8b54add80262b72619c013221130c60098ffe9853004c8764c1f80263f2260ec01321f52ffe0098bfe9823004c7f04c07802641fa601c01320a92fde0098da08c4f004c3134bf380263eca5f6c0132109073e00981ce819b004c0664bcd80263ec25d5c0131b9d2e460098fd68cab004c32a4b5f80263e2a5a8c0131b0d2d1e0098d408c9f004c3274645802619125a0c01319c12cee0098ce28337004c0cd4b1b80263ae258cc01319b92c4e0098dda9623004c6d84573802615ca012c0130049170e223844b1691166e2cd85c28c7300cc31c46ab89da144435548d988ea23262798ece917700d41d948a58796131244ac9f70be22912446c5b104664082118c2311c0d2206651904a9093080c3074847868a025c772483f808237946fb8de88dbb087436e48238bfe163c21d48018026027c882476f8026029c3b747df802616446a047dd801e35e238cc463152501fe03f86cd1632106c58946cd883e108461c407f98ae2c6c20e8c3c802701fc00946018532424a2b5c4511ba9159615a86fc8abb032c798444d856e38fa21cc7330e310e5e28b847509d214bc3a887970e7219ec86484ae872b0d6c28884ed10010e4e6e2875283eb032c1b8816d848e0a94149402986e2395a011c529114d004e01488c9072a0e4c452802309b205b400986cc8047008c009918503e90e4e0118013114e136428588a5072e46141c987df117639342308d2910910e5e34a802303eb14b41c981f51c9a15ac2ae860100261a8444643938ad615741cb839308d610e421d80b10bf50e5644a80139b4e004a11cc3631c1507de056826c83eb20fc83d401b8d223b52009c1f511b2004c41f844c80271f7466482ab03ea07dc238834b1d1608e40fb85650aba0e5400d80130726211c200807d03d2081469c8822908f15ac2ae85fb0aca006c00985d907f63f641028ad5104520fe01191828d0f0d847b745fda16e33c2284c3690d0d07de42385fd110202340fb85fd03ea23641ca839319921f74277850f227e1b0c3a9850907fe033c41f450983ea236429a8509213520fe41f8b11088e112459a48818726220421e46ab8d5619ca596c34b1d1517f62b5855d0bfa2cb411c8bcc965b07d48be88d8962320fc1ca8bbd165a112c5e248e1816210ea468c4f308ea041c76748c983ea2362460c695223d22de3a98c70914f032c7d7489da1d63bca446c23917d122062b5855d0bf521ae1a0825f032d1f7e22687de907f15ac2b285090c1d1eee1a5837e8a1307d446c80238046006c03f87bb0a560dd4284869b1139142628488950f76411c273852b11a21434440901f0d1e14cc19c888d0ea620fc2828c7b119219cc7628239193221aa440c7bb06ea14ac03f802300363f6a400c33908591eee03f87bb114e01fc1b78801052a1b32427c4ef109d1b3644086cc9003229c03f868f0a121b3683d850f10020e5c1c980af0a0e10ec22e86cc91031a5c44a47bb914e1eea400d17d0d991eee3dd8895061e2202366c7bb1002225446884ed0d99229e34d83691dd21a6c03f8369052a008c00d816f0f763b6c00981311abd22862768339186922363ee888d1129227e1b4869b1db5227687281b69133111437a488d8d2e11323aac71b0ea922161de84548d9b1b3489a487b8d2e405243bc4610a6921c62048dd490c71c8c766485786ea0a52427c5310e4637b2366c6cd0a6120fe2838c9e90730dbc32590a91bad20c63178f9a904f032c6df4737a1061cdc247481f873a2d5a40ec62116bd0e663108b9082db0e54011801b0732451c0b6481b8a3a11d47d2913490270d1c75b47e98a0e3bfa3ebc2b706de3dd23e7c3d715911f261a38e591dd20e1c19482af20b51efe03d818e8db71b0c8b6456f8a1e0e0e2308d28835702ec0d5407f8db622543df82c303ea1574009856f07260e640fb807f03d60e0c40f87c90d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f141cc825b04ba12145868be9017210dc20a802d17751e0e3e987830fcd201e33090ae8fcf0b2433a4783a15e197c3c147d38f4a3c9c2b6855f1c3a17ec19181c703920a3406781c5108609866d1826116111e9616480110032071400f8855069e42bc6198f630cc219748818bad0f062e4c5f4825d0f4909861308aff04ba2c023e5c1c703961f1e1b782fc8f83144c69547b389da21ea3d7c6e120c63bca3d6c35906ae1f9a3d4c0fb22a91e9e2768c9287331e9c1cc87b28f4f1f1c3e9885a8ceb1eb433a47a590661e94187882c8ceb212c43783150f510bbe59e8b4505de2c92164c365108619d41bf834b068e0b243d781c5038e34e410385670abe004401085db00f604c43db88670f4e1f623d7c67505920d1c1a58821002200840e288670fb201e409887b70f4f040c5aa825d16a519d60e381c520623c9c41042c9994e0b242b6855f0cea1e9c2b6855f038e08242fd8b9e8ceb07142b6855f0bf62e32164c34b068e1ebc164880710161f042b6855f038a17ec5c68da30ce90b261a381c7039242bc16480cf05191ebe0e381c50f5e08ec40347af838e071411d834b06621f041c384fb0ada157c0e2868f0d761e4c3588df1032d0b262b68f49038a2c241c38b8d1b46198441482c917c91e9e2fd8ba88ceb0b2433a47a38392072c1a4832e8f4315b42b3855f0ae23f2a1ccc7a7021a1e8209bc89b0d3e1f2c2b3855f038e004400c81c51cb2207404081370a020d2c7b18e5f076a336c8b985db041a205a09bc89b103a1a7c72c8ab50f96157c00880210ae2071409887af0c6204dc3d387a50f660e643d147af903a1a7c2af801109fa399c2a384df08da0ed424d413780420044098855f0ae218c440c87af026d20762378d4e8f5f157c008801907a201a404083b70f5d20662af85710c622064405916f10392ad644d869f1cd1226e44d88908fa7040c3e9489b8f9621563db831510cd1ebe0e28ac1156a359c566848910b504de0088021026e157c2b886310f5e215444d810710393bfe5dc8baf08a62caa77dc3730d113bde75688909d1b13fc74648118ada157c05b83510bf244423c1c1c703961e0a3e5c8110f96208477282b1112120463e582070ace157c0e381c51dee01ec2ed8d3901c2204277bc2070ace157c0e381c5041a176c23788119a9e22423e5c7cb0ec61ff23e5c7cb06b20ce4408837b05323b94433831310413b9603c8f268f971c0c3828c790f2e1f2c408c68f1d5a0b9c433830710f91f2e4338377060e0c4c844881111ba1a6467182e70f9520460e390731f0e04f4319818d060201e44084ecf89fa3b5a75fc78d0315215e34c88569d730d641ad88029d5b1a4c46e47c7820a041c3e34e95977e2f642568b6a9cff057c2514e5787da130a428c527219d1eb6428830b060e1eb2428c7a7061e214270ec0110042072c0e282db05b218bc0994e05838e072c32882fc91b7200c63588da8f8b20a43d281030f8937c62fd8da384c22e3412d8ba884c3098412f8b82873307341cc4d25888e2b0a5cac1c7038a43fc5ca40b386d60a5a050c36b048e0a4c1a8832f057a0afc3ef80a10166009203bc07703ae08ea5a3c5af09792ace0fc8d0a8dc714b470e89268d0b0a4c5a3828c8c8f194451644439062341c09342b589e61bd20f8ca5f0d2e29dc52f899d034229cc28c86990a46396c6d18cb114de1b5c7ee8a6883431a6429186490d0a3b5c2a384db0986131c030846f1b3504b632381a103e2246c7768a2f1e2a29bc76287930e3a04b453b850f190907c60d081f114de3ed45178e11062a297a0f8c647025a29dc2878c850ea631ec7628a2f069e07c44ce83711c0a3d8c53441f18c8e384452f812d14ee143c642875318f63b14517834f09d221ec30d90dd0bd20ce43a88c79034221f41ac8f45035a358c05d8045027e349418c817f1406274476a825f04ae29a437e844301460ad460886e300da07ec0f88ab29b8b13a456d4b7f82862b6a460c371019606ca0d0cb7f133a191c0968a771c22297c28781a1015a280c19a80af104e29a453c84eb08c244820d0c29916fe26741b8812d14ee384452f887d015a02bc41380cb114e280c5348a790366136414d84eb08c22744460860505263efc193876f01e606826b4c6a1175934de27583590d2e17c46e74b7f9c22297c5bf850714d202b450185f11b892dfe0968a771c22297c7268697015e29a45018b7f21f21d4a5bfc12d14ee13ac28988768c8f04b453b8e11080f1a5c52f439b8c8e18348a5412d8a0204b476b8a78825b0e6c48d812d14e634dc3b1899c825b384452f850107362dfc2038e9b140614846ba846d14d23b543c8871b1ad204b45374b7f8a8614942908b7e87370e6c203c68f1c22297c671869314f10e6e74d8a030a02101c5378f1502423ddc0468a6909ee3b542f884090f221c6c214842b08ba0e6c6f844918d32338a203cf01145e3a6c50185011d8a1e4438d84071ad214944ce44078a023a6c5018f01145e3b143c8871b1cfe29cc23a878f0e661e2431084f30a3a395c3958a69080e11b43f480af01f610ec1cd84909cff14846b44e578a3a11d475f4e1186963bba20bc4170e5538262f88be89c0f1a3c86f4e0590fa3b1476a8a2f14063934056903909b206740dc81b71bd3030c0094ddd8a1a321233dc3671ded007600e80171865) (ReplayFast.packedGroup 6 0x380a16cc0b3039207146ca82c8842b0d3c7b140b3855602ca0e3c373139102ce154821511aa13b441081c70166224419c87a1053236fc6b187fc842b085434c80b2842b02cc154882111221e842b685670abe15c456b85db042a3f2c16c85230a0211bc2a24215912202cc2b382a90abe1e844108ad70f52176c19c82990a1e13b44a784d10bd2117423088b310161f6457a83f904291ea61aa83570f5221f2405c3390dbe0dea059c0b30d42235485c82a9104222443d0829910161ff445081c717d6112c59b40b3912242e4154882116021edc18781c7016621f2580c89105b20aa44108f010626219a0e3c1c7038a03548184aff8d322fa209bc1371e020b6246ec46f1ae9202e0e381c901963e8a3d0c8dd0d1e159c2af81c7038a3bdc15887a1103a176c410880b04192376155868f13da338c36447a191ba1e824f6c56d0ace157c2b889ed1f952b5e0e381c515ad08560e281c704292b5e5c98be1041e2e824f6c6971121228634b88a091bb1a4446e49e989da33647624223869a088a4e4cc1d026d1a2e1b9868a929f13b434b8dce91ff31e43cb90731d5e3e1a47cc17f158d20366f2803d093d2026667912c85ef077c6184033848200cc11e42f385ee0bcc19746a381de011435147c5857a3be237dc4f70812135a213c5f1084d152e0da81b309b23372101c00f001605ca050c36b054a3cf4123828d040202840b68c9915ae181471e832f0692080c3b181bb0df635b47988809101a152c47e88f90f8a23fa406c949129e0d6c2768d1a8a9713ec2a589bf138a0d6c68d454b89f60c5474089db0a962762404c9c912a627b44f489030a9637b23e2c35b0a2242ea37dc82704070dac1528f3d048e0a341008ad7065e0d2471e89dd16120dac1528f3d048e0a341008ad70142326471e8aff040625447fd86fb05ce0d644e2851d0f891bee63586cf2112271a101c36b054a3cf4123828d0402028471e895115fe0a941b58f3d048e0a340b68c9904022b5c3028e3d04060b948018ef31c7e1e7c85886c10daa20244068f65207e1b8404180ef004e05f418d80450df5080e1b582a5048e0a341008b0102da32641018e3d13920c5448180e3197632e403986851bd609c257fc36b054a3cf4123828d04022b5c19783491c7a2bfa584c2a5048e38f44c54b0186d60a9479e8247051a080456b8b1b065e0d24054809d014205b464c8e3d13ba08044a889c715fe42cc18a89e51202045423f815116212bfe66682e70db12b768ae8b8695af0dac19282bd057e2c6c6d84acd80f60632466c52711992ad67bd8e988e33118438c484789f2211a4b4c347208520e634d883891b70ca462e48cd82be431a3e5c64b0f950076007801c8363147c0d8432b86562e42462c12d12d10b9e34c82e68c73162c31c489b8bea383243dc3f11b3921be1a290a090b716ec834464f86d6193a42ac2a91631212e1a88e1e8c4f0dac3134275982609d2421c34f15b920ce194911c905b1a4c8864829857e185a412c3690d360a5240ccd7f1bd236fa40bc47f0935200e0938de510611f9e15e81511aad1e8e70187d88cfb19f444887a3108519f633e88428fa70dcc197467d8fa6055e3ec867d10ce0c1c16c88d502ae21f23e9c299102107de1a881f68f8f2f3c5dc841b17c51ef623787728f5b071c0e28b95043608445c047a386ca1e8a383c35b0d2a44aa345c5230d1502ce0e381c901651b2616c8890859b0cdc27c819482af219c18a815710ce1f640e382cd0e0e39fc36487bc8e0f0dbc70242cd838e072c166864b0f8d0b360ab86970fb2219c16c83371d721eb43de82cd06f60c4c14c8ee510490b3640191391d721a5c2778337038a1c0c382870718f21b0c63d871d11b606bc63682cd0a6a04f405d80fb08ba3afa3d6c8670fb2055c364c69721621b2431981c721120c04367813d18d61ff20abc69710ce1f640ab836d0f5a1f4c31983150f7a42c436447d3838e072c17e47ad86da1ea60e381cb2051055e0e381cb02ad1d3630c87a885b30b643ec8377113614843d687e706461f4c3a647e79d5a1f9a3a6c1c50e9a23723d6c6990c923bea377c3370d9e31e47f4870305320dea33ec34d0fcd0b6633e85230fb21a64773876305b21a2431986ef1cb61eb43db87fd119a1ddc46246ef8cfa1a6429187d90ec60b6401080191dce05dc0e381c90a8e063407086ee85b30ddc44d86990a463b9c19182d8901703842a342d9838a072c16c80fb207e1b0463c887d0ffa3e8446647f588ea1cda33ec8dd06ee226c33e8e1d06461f640e2874d0fa7071c0e4829921720a3a3a6c69309f6443482586190e0a1d3416f467d91ba1f643e9867c8fc311b4746467d8d260d6c1bb889b038e072c0e287e706461f8430c82df01f640fc36087970cfa0bf443e87631cd61fd233ec5670ae218cc32c867d1d12145c3fa47e186ee226c34987e7069a13ec8868c8d0f261ac47b282990ada157c0e285fb0ec6368c3f047d38d260d6c1bb889b003200840d387d302ee062407d903f0d823e0443e47e78396071416d917705b11f4e28f869306b613ec19b81c703962b5c3e983230c6640b23e9c1c70396071418082fd027a0c8c0d682d90d9e03ec84047c5992a06b23d2c4ff0ee51e0e2928eba8733356c27e8e62805b3b943d280110042071400f87d302621e0c5c98bad16c2)) (q (ReplayFast.packedGroup 6 0xe441c785170e551e961c8838d16891dce779844b0dc107260e48e4111251dc620681ca8e9b0e441c68b248e87030c2b687e88cdf31ec361903f0e9a3232213c521190d108e2b88025075e126a0e4c1c910da109c3378423116a04de05a81368cdf072433785230d3232c445a466f839219bc27f88b48cdf108c2a3868f10da35d43b985410a16237c3ed835b071a233c3ff84fb2066220c5df887f027a154e6768e830601109e2a987b9084e1d0c33784ff08da35d475188d315a22012337c1c911721f44291866e8e870724292878311721f44337c6991cb61d0a213c7710846109c27f866e8ee3108c3d284278846154c0e487d1084e1fc42928d5b0e872cec45444278aa607243e8851f07220e3c27d872b084e1b04822472d8a321c4e0a58fa1071212c22a9c7b90aa61404211866f9aea233c56887fe8aa7140421187728aa33d8c588834f10bd15367f3879a8847072423688b48393072424881c90d32108a26bc3c70792155c00583b48847108c27e8ef10391108e43687db09f2072420a838b07220e3c46386990a8e117426b88cf0a2a2d44396872b0e361cbc21144d7834207221f3c3b51cf90726337848510da1d8c1f381c8884f1a4c19c838f07221bfc3c9867106b61bd436785530a9a3dbc18a85510ee2188a1f3c7630cde237c1f38f1519ce0234436838b0d26135c3f687e308be109a26bc4f710da0e2c1c8838f0a3e1bfc39687930e363b54212845f106d0f9e3ed851b0ffe13e41c7839109ae1b2c1ad8845110507262a9838b07220e341c788a311be1ffc3dc835b0a3e13dc19c869311061bfc3a1879f0f261c4c18c817f062a3e1c33881c907cd2d461c5838d188631441d983b1001637ea588c38b07223b143108d3e8cdf1d8c33744c59ae6131432682e2908b04f46cf82cc8cdf237c20a886d07160e441c788c70ffe13c428f872b0d821cbc24586190cde1f6c8418f4110d2211413a8bb28cdf0e2c2788391071e1cac397848d01f6122c2808ed31621108e211866f09152d164e48e1a95a31464568838922692d0603d8cc490db1d8c4364b3b87160e4427a810522f64112436c86d0ffd2cde15b8ef485a30e8c16886191f3a45a42f48ffd1a5d2c964e4873b09612c6e76a85f10f221c6c2154b138c3219cc2f48f9c90db11bc436854691bb14641c8838f056a2c4a441c391071e135c36b81ac90db147434f88dd0d3221b43ed889307220e3c58d82b5139213dc44188a91ec60d3c18a885c91070c3c18a888296370d6436781ad02fe0e2c1c68b1a910721a46a88f9910e521b63478391071e13ec1a2872b0dea1b043c486cf207e3a043388d2b0c3221b40be9073035a0d6444b486d81f62c94839886d1026220a592c38b071a05ec58dcbb3177e2c661f68ac696271cec5684b0d8a021502580c391071e13dc39587891daa211257ac4ff19d115461ac85530aa21e6c3678f871b1a06b232bc657099123763dc8af5161a2c043ed8f0111ba147458948dd91ba22f2589c38b07220e3c27987430e66122c588c62110d12c0658088ce961b1ee4586835909f60e441c7851d09ae1b5c36581af1eca02ec046846f00f60392586c46f1a9e224a584c07b0315237628088dc96030e2c1c68bbf17660fa46bb4af58f722c0428c838b07220e341c784d70e861b2c39986ad096204f457a81890fb603ec090848d118d2c0627d84f709e6231c3ed8f7711692bd61c5838d177e2ecc81f83ed17e12b5e739874295a30e441c68143096127b61b581f9051e0cb480249c9871e0e4437a472786d63c2a168c50305a2323407d8793205e1c9a269cec511921e4c269894f8e3a32123a5c05d0e9523563b78b8f011522ce088876e9123082c6a4487d854238f2218c43118250c7e18f825904ae219e7ef819690b70cd43834855851e035414b484381b62086126808a903300f484c4811865232aa403c0cb0521142634d85088bc316342f081ca8023004440c408580220212400c01118c51ff60088ca28edf00443b747d980222002009c01100251f2e0088c568f6f004442147ad802230a23d4c01117fd1e8e0088c108f43004460347678022300a364c01117ed19f6008885a8c4f0044313467580222fca32ac01117d9073e00881ce819b0044066464f80221952322c01116bd166e0088b508aef00443274573802219122b8c011168115b60088b3a8acf004458d455f802221522a2c0111625072e0088572804b004401241c98aee188c3b3859a838f098c0f441c58096360a09bc4ff0a8213847bb80af01673acc3f04011802202cc3d6402d833a067c191802189b206da00fc21104362b4200cc3330e0d004641080b3215e1514010802d038a04dc0088019003e19843e58c330ce9071609b81c7016607240e281f70ada157c2fd89ed0395071e0e480110032007c0e34545904202cc77242d98be22f9a016c0b30042204441081371dee00b444842c988d603b20e5c0b3038a2fa45d68b9304ba19f20abc5011ae904de059881105910086059802105920b641a4808d222217a43d180b31cc100863ec81571122208405981c5004204dc5d68b930a8a19f209bc0b30396201c749802c8043055c09b86c90022008409888670ace1a843e586748acf2d8408187b682af1b244f6413782ae04dc448415793da224441080b302ae00b22a2c25b04ba) (ReplayFast.packedGroup 6 0xd3434146238c461dd43a246a38d262aba00dc01b0d45043e00d810e8013006c00446a980361aa2003c01b000d1d1e00d87468aab006c2aa474580361d12353c01b0d4d1f6e12487668fa3220482247c986ba05043dcc10522a51ec627f84691d451e9670c8d230e9d1d5618c831513851d367f18c9902e51cfe34b8a8c8e7b1b0c39dca4d1bda25fa39ac691155d0afe589867084c7329413687df057e098a398c79720251cbe02f817285db0d8463c879705da1bf211cc347056e3a3c11c41e583ca393c4064721856e401238fc4fb0d821e2443586ba8e2713ac43b464d8a3e0d84199837b0e061e5c33f8c790dc2112c45046438232337a2a8c2a31a8d152e27c907522250e461918e3e84731b3c3cd8f8720e618cc09e8238871f1a7c71a438b874e3cca094c6c10ea21e247b290170a69006e422801b09de0e441c781290715133603c818a8997164c1d8438d8ca208e21c4c62f20b1068e31788128253211434888df0252132c4228893104a233c28684cd0c66068c3ff87ed0711068e422850d07220e340d144cd908a132c4498825119e1434094868f1ed21c4c3ff412989961a3c00d884509de0e441c7834510fe192c7738d131ad6138428586050e5627243608721032e0234449812908c2117445a8e691d6a208c66044cb8d2e211225bc64d0c86072a246c24d0ecd122e06681b88713006c27d8391071a0e3c39e41cf86a202b40d241c988d642320d1c14b1f420e2425b4169874611ac8b4843a82cf1b3c7d0401186ea004204cc11f1bea3bb43b7815d00d6061a010c75108c614d200dc01b108a1a4427685110ea9006e3ed801b11be02640e488d709da00840b388cf0c921ffc7db86050a1e118438f416780421a5c276848b0ffe0dd40b38d811e5a05a43d8830f10e5059e34b8d810346059c0e78869106e231a245c8ad0fee068c2a888bc8717143c6ea4129871a0e3c28784548133233c41288928043144c3e8401b8fb6225c094801b1f22339c6378f15064a0c8c053809b004202640e484ed09ee22c204cc08d03920e2c1c8838f013222c43fc883d0a3217c43958715085502660468391071e1434441872b0e2a20ba016c15102b61dba010cfed019a1b240d9401b8252225c3a6801b09ce13342768c911191006e00d8111023a03ec1c58391071e0084246872f0e6a1ce438d802d011a02b439887f109961f8a016c11f022204740e4802d0ff2218445c883710f21a3c18390d7111500b608f8111023a03ec1c68c7f027a00b445186970d221fac44f8804805b03342a54021839222fc3f980cd117236fc43a88cb0c6e1cfa00dc1c907220e3400d88bf0fe622a4286802118ce0674016888906a204f434b883b0962332c76a4021814e026c01080988037072400d88b10ff21cc40e4838b07223bb40ce886106a2188441e848b1a7a3b62398c0a701361e9200dc01b0a1a0e441c680991dda06741a887310e7612c409e802d0fd61f9434b88368e630e2c1c8873118f6122c310885910a620ac34b8ed481330234053809b015a02643d2c6c9118102661c5838f0fd61f8c3f886971635006e1c58391071a0e3c6da8c6709b20234053809b015a00843f187f10be210ac38a871b0e721e4487b801b0c66026440240218d9200823a6c129112e14640e4838b07220e3c3dc8c91023e3bb47bd84e7011a029c39587a50e9a1c543c48633027a052c3e4882f110620f426588b0905f0e2c1c788350996221a3e4c2390f9221cc7f2882e8f7314641c58391071e2324276886d0e561d341a5872f0f12052c42e848d0f7203ec4268859033a38d4056868f160121761a5885d067e21d471a8b2d0d1e0abc8b38672919307244644897825207242838f771992324444b8515119322fc3dc886091733cc43a180c30049228e1c887f311921f9244bc50d10db13b443688838d2e1d52389c391071a1c4a436c8890f72214a42fc371019a06ca41bc4f316211ee61c58391071e13cc3108ad6825304a43dc471f871a0e3c22a871f0a611f561a590cc8f971d0c1b68505036606e40b084e10ede23541944743818e3caa39fc50d0f4904a63ed88450a1a1d0c09481430e7e1f2c3e8c391071e13b434b8dd48f9704f43f58d81112e1a44276875587220e3c6ea473f827a050c3e8850d07160e3c66487cb0fe61fc428284eb198e023439f87548f9704f41a5814506ce36cc0db87d509b21f2c663887501a23a2a3aac5330eaa10923eac05d071a2efa3e8c38d0ffe0d9c0d98d810fa21f2c02e8bbe8fa31a444654743908a1434276874c899717c4215445b89da14ca0d1c1a31b7d10e627686970a650ca62b68d908347031c3a141298392237422d84cb0faa1fe441b81c910be22c427981a309b204a44308f23162217c43478693107a3db44454129890a38541c58391069e04a46a687d10e5e123407d82e1033a0ca4196809b207630720d1c4f303920e2c1c8838f1c9a20f42f88f2310c20d3c76981a301f6023424684390855217e0e48cc91ec6222c1a7869311a2218241bc38b1765132e22d84e90a2e0e441c786911ba90f3602b83cd099500861b380211b691cfe0e484610ff1116e46e88df0ffe20dc69886051ed218cc1c8838d071e1454257873f0d5e36f422d483789e61a3c422850d106e3212422c1c911ad20de1c8838f1ba51fb609e8d808fa3))) (q (q (ReplayFast.packedGroup 6 0x144c00188470e261d4c63d85ef0a2613ac024836b06a2091c05682a51a22329425185e90d0a19cc05d831d10d106961a88247015a0a947c481f7194a128c74b85f90bbe42fa060c5ef009334a4506400586d6141463c8797216e1ebc193824d040215b437881a48007211c001868f1e2e22a2001c8470006001459c8590800b144c00287130a261d443a98c790d8631ac09e8b1117fe2fac3288dfe800b144c38989710ea61b0c7a08a0c800716441dd82a5048e14b442384eb0ea21d4c66986c318f60fd433b83731a2e1924302860d17b224ec287840908c20b4c22a80bb0b4a01241468003000a0234889893e800b03a4071847100fa4082001c4a505ca153c3bd86b9018200140018095127d0fd61dd82a512c20fd418a8937061e24e249bc7531ff20c3c4c743f592c20eec152875307ea0c5464c893692c30eec2c1c847134d0eee42385130b061c4c3248d170c0a149c28987510ea631e43618d2b077631ac18a813d162223143eb895e877717bc28984eb0775160e28987130a2613ac3a8875318f21b0c695896118d62c442c188c492c3144c3a88c791a5613ac52f85838ca225821facc7b0d8613ac8228e8118da03ec64c89990b0626547f4917f0c32127c58d8bc907ea341a49dc6c312763fe44c84973864632d24b0c36b054a1d443a98c7919ea1b0c4b98c6b062a04f45888e0b12c125ce36189731d0232d41a68a3c97ff0c544af45eb8bd625ca423c36505561eec4234bf78ade26325f9c99709a626ba5f6ce81132d2fae3a8875318f21b0c6958b4297c3144c427853121fa28ba5e7c7510ea631e43618d2b16752e5630282d2908f0aac1b28825172a1a3c34889b7070a294c4c28513020637b43608c791a5629e47348a25108e186486d4b9585562e5449f88250a262f3c5f08c791a562314849898497c31e2476a8956979f20941b28247130a144c85b87510e252e561558cb7179e26341558bcf104a2e5428889b6972b0d241558b94979f0d1465b882506ca144c5e78a25025242dc82b832d1c7e280a094c34509d604a25e7c51306922e5665a8b94975b05041ae8a0e97431d443a98c790d8634ac7408a30973714441c14b958ea61c4a5c9c7530b212e462b78956971f11848ac4b87904a2a8a5c0cd5303392d862878b5f8e461c4a5aac75318f62d4e76a898c96a334ac09643bb99a6102422a83bb0986237e239872a9197455c4624615868a232a2c1cc8d0ce20cfc49b41d583aa159c2c188df0c292d1676a890a968723147a08a02967725ac7a08a0496731d4c36187a7931a3d0449f45918a1e1c4a1c9cdbd05a505f60be839282d3140c0b4448f8d2e1e9a0e3c591038d1166286848e85a7118422c42cf85a60b3a3fcc36b0ff12cb61a68ec0827722a409d489386b2224a1e6c3ed079921f6123887c95670dac55947fd86d61ff2222c51b08892c961a28d7c96371a5c820448f89d2123a355c6910d550e5634b83948b47084c2d14b138d2a2a8a53dc46108c629ea507c10322a517be2308a828bd73d045074095991a1844048cf650d76025404885eb0bde1a9a588c17d18d91bc6378876e932324ec740899096033d0474089f095af0c3c4624ad1820a28d2561c56719412a9e7e8862d03950946208825093931624250458d8b1a2e1a4e1c0350771268e6838f8d04dd116628784588b1b305c4d142e18b1a0b824d5cb391686083c59e49a3981e083c616499f89da455a108cb9b04222e9232bc15f0cad259e2c2908e92bb085c607468d8a4e1a324a6c0350062126a3e2c273094617e2378c1630f891556378855491eb2f445cd82131749237e2c688b491bb063c24b840091af00d489b48d39256245485988f0919f1aec33988cb867e257a464cfe911e1231e35d893e82eb05d456348bf8aae373245ec5630bb51c2e63c87510e1522e65ae8bd709122eca45ace4b04e118560ea8fd519410e0630a83809163100c1ff812f07710e3609e838c894709cc2c8826c82d708040b584a291531a5c45448ad8d1e3c5a454c6911521228e4b88a891f0a247a35bc6b70f3d228664287231f0909d61d8859304e9225e23d84c300c2321a449c35b06ae267a445c5e921b9115e287840908c2115a444d05922ee4182443c4ef09d225b2441c4e912f5220626384c302ba366a294ce1304e1062e878818a898b056429484c490ff26444d184d311e91f3e43f888107aa1f3a440cbc107c62b0a43fcbaf176a0f745604879807e04e23e9c2470fa521de318866890eb341c2c4820c90e7155c1dc486d8ba60ee2434c5131e5102262f280890825214e144885290cf364c6768e7e90c341c43a8485990b23e4a42ec4db1bf921667528fea90a70adc182484d8bee17d40e548458cb60b7241ec5cd0ba6072a41dc30f062a28c2269c10709a520de79f889a906b33b47138cbc80e30a840ea80711e3120ae0ae882a800f1e5c7c38c7918d61ecc86e86110afa41c4003482f89d213ac4d5482b82a60092411c691136d0f161e283fe901b054c0888188900b1a4449843cb9d220f2c64347ff8c6642d414847f983f2430a3fbc33710cd1fce4c09083154d1fc632086748c8711fc32147ed86d63b823f5d0890ea51f9619e81968cdb199c2d6866c8fc717a48004425873a1092351c6a315191d1e1a890e68d4f1a9c3a347df92ce2574184894c8eeb) (ReplayFast.packedGroup 6 0xc444ee464f86ea091c0658b108c6b0d3427582a50bde14dc3a9863522ae24ea31accb512c5080e8248048812b069402480030c6a0254275820314be455c4d34203815a0d446c090f504062e0204ac4eb012a143429987530d8620ea31accd5009107de275850d0a661d4c3618744834b32640d241df869a3ea4124836f056e3fd40f081df0c9e1d9c7db88531a69069602484eb0c6a07dc428850d0a661d4463c8263034a02ec0658f4310fd21460018a37034a134c54341f786a207da04ac4eb16c2025231ac4eb0c6a143429987530d8620ec11680488c6b01240018634907728ec6f689708e8b2fb449f46358b2213ac3a986c3012a08b61a481f7855e045e34d8dd6812b25bc7408a3680931d1431a8049000629ac08b84610129045e275883b03ee0d44056822d16fe26dc81c8e4d033a136408b80cd10a20ab4187831913a508b61878a7483ef0d544498247054a032c0568939051a07dc11680e28f6f032c453874311821364270816111aa1eda535c003009218d43a284eb155e1434299875118f244d44db80cb037226ce1548991863227ba3a2c635130a18d402480030e8a2abc275850d0a661d4c361863513033d04512474589d61d1441d8aaf0a1a2604187896a930314cc3a98941869a1dd61528cb48e8b1d144c084eb0a1a14cc3a88c79226a0adc3ba901d12811dd6275850d0a661dd43a94981856e26040be901d13651d163a284eb0a1a14cc3a986c31321293e22a8dd508ef0f041df8477012126465298ded13091d162758a4f13022d8474046a58d4a1d124c7c97f1e8228823edc7db1bb118d602483770a5a1a842758f7f0ea631ec3bc86330672422c338456f8c6e3b0a024c63500922a444c78b130ade28924c7c4eb131e29e48ab89b6809318d4001851114d601240968a8d1cd618dc18581450f3a28ec3568e77193a2a22024ca6b0c6a000c4c885ef0a22032c1318048932313ac4c847ff855207e43ff8a2c96270d9c15787ba94d7384431a4a2998f6281676a8a20931f0d2c4c749998ea61b0c7408ba1133118d631a8a05145229ac5484b11a0a21d32535c50d09d614cc3a986c306ce26147408f4114a628941a382af06fd28a65028a290a1a13ac29987510f2e39ac52f850d09d614cc3a986c312e23a047a08a3b19322832514c50d09d614cc3a887971cd628a427585330ea61b0c6d38b42945328a46d38b90945313ac28685330ea61b0c7408f41055639146d389f6940b000c5578003151a000c288897f0e261d4c361873b1e8215445104635800618d45489139140a26dc27585331b4e2f3a502d13909d614cc3a986c3130a0aac7408e4514a526564bf8cb7144118d600184eb0c6a26465468623134d129e25384548c6b18d4001913908c213ac3118d291b4e26324c7c2ab1d1518d600184eb0c6a26c44b0d15714e518d600182ab2272369c31a89b1212604a2428c1b51ebe038a0dcc36d037206cc26c885092ab118431b83969273032c82988c090a31d0c3e581610ede323c0718031033d1ff603780e6894f129c395464796be3d0231ac98117362552311c36116fd06ee31a8622800706ec0018926863f0d6c2d283391fe20bb418f86ba8b4b1c0c38f8fbc85a70d6c1ab8a6a83770b4c0dd80030b2b16940b5885083c70c54323416b8ca20dac1a787fd056e3f446ff816b0c76072c0b186270b2a078c01282db1193093416748ad89da455c52b41bb800606ec3478f1716260b4a428c315148906ee1698851019606ec001888b861e29a2428c2d3000625dc4d6817d89de144c1ac853302fa2b6a169c00305a62a0a323c30f14510b4e00189270046000c5c38691000626b427685110556000c7bc836518f242dc695832d1c7e29a20a3c50f0e261d4c3618a2f1bda2312001c02300050256287830f05a5001e3618b3a8007001c00188f6800f001c45680030dc6222c15284eb0006001c37185130a6a1d4c68b860b0de202547e8867503c2232204ac6e3104a345c30586f109d6144c29a875118f2247c635813d10a2234a003c00700062012003c0031262000c04a8147000e191a49bd0931209191e3a88c790dc202ec3ad870906c2242c48f8fbd05360a6443089010c8e246a3d5c7ab1215001e0018147012a1d4463c86e101761e5c779860502da0c8c1528cf51f0e41cc022875318f613ac2528007015a32942f48917a1ba247a0a3c003028d222e28984eb0a6a1d4c63d8b44828f24c404a87510ea631ec0a347ab9e8223c20a3c365055642dc1238b44812b144c27586e30a69001e3a88c7920e61d4c63d86c30b4213ac00388eb0f56245c0a38094800f1d4c63d80070ea1211e82b87508f5f17c44c641ab83f23c3c17e813d0356236a3bdc79718f241cc3d7813d200d153e1b58d4485a734a4502400380061a3c78b8003108e22a2001c54f05a6169400146f186a202b41528ca50b0617e235cc2a5111632922d2c30f0259160e1a88247015a128a0fbc24703ed0b4e2c8875318f60b4c001858304a62d4a2c1c98d193206945f9454f85a6160a08cc12b02320fd606280c900490b4e289871305a6144c001875118f22d42169c5130e260b4c1ac851300061d443ad8c790e1231ac0d78315027a02ec13186511e1e37fc4fb8fbd07770a6c4e3426386d60d4412380ad054a098c0b6431d855207e403e90a685a7)) (q (ReplayFast.packedGroup 6 0x373c14c8763212623da151c931059e0a8c493892f06d20e163b188f686d30b3c4788cb71216247c1b48c9912290da686082db8626240216cc13d084d0b3e49882af8d26247a151c2a30ec624ba151c92711ee0a8c48d893109ee247c4788cb70a963fc4485808d122e0a947fb42a39236247c18389148447051406080491c0e078a10cc475113231fa0a2c0c1009205140f1c6971505068e347901e828b068c00e836901821a3c7748049028a0c2c5224145809229a40018049003a2a7c2768977148a192c74086c1135a0c5c63c8f4301760aac51689e2818305140608049061e2a0a060c049018229a20a2c145209200720a2c01d104e03040018171003a012411181450432078c1514145828a050c4cd42a3915a2682111ca670616290a10cc69b16dd030606081a3904e00720a3c4ed21b903062768003009200740608a9f0faa068a060c04912ee012400e814701822a0c325831903ef2acc4f141df877e0f0435340c189da000c0248a9f04321d4c36180c0834708643a88c79135a44d454141478006012454f8147056e0d1c27682190ea63a3c4bb414789da000c0248a9f04321d4c36184ed12ee03067408a44803b012400e8aa2812b14441af863703ee133c7b5403986c2051a00ec4ed044601243488003153e08643a887971cd6025400e812d00921a4410c875318f62a0c3bc87b3062a18cc30c81df1489007604a800300922a7c34882190ea21e5c735812d012a088c0248003153e0d9c1a5869104321d4c63d80c1148a0adc2a88a1b22861864409803905b60074167848d10bd030646881a515390256001804904462a7c34882190ea21e5c7358753034629a463d8691150625dc19c831501821ecc5228a1b0c3202520d1c00300922a7c34882190ea21e5c7358a690092000c54f869104321d4c361851112ee2284740903f153a291407d81a2844713b402486910446188c4d642238092000c54f41f79cd605142b741df869e0db415b8dd91d6e41dc16d88c90ecd03061ad8511085a3dfc35587530d8621aa02dc24d00490126024869700b5022601b914080b7012402d81f703be17bc001873f018228342f881910d1e14b409d901f118a05147b486330a1a34c429584eb0a621d443a987390e2e32742598a8909aa11cc282842909ca02340448ce083bf07dc02484eb00061cfc2868971018228347a086c30ea6077a060c0490d1e016c0fb852d0276000c80f8a5f0616030451d41f780b6012433d822300b60124347800305460abc230850d09d614c43a88cd303ee34c2157c97f0b8a2882111c04900b6118400187350a1a088c151868f12d20e12151c04900b61a3c7b641df8bde14c202dc04900b60a8c15789a700061cfc0a1868f09d6077c52f835d0bde2b92157ce070091077e3258d1303be2f62151c05b0546269c15789710b8a2832157c0030092016c151873f028613ac4b885ef0a262b94427835d1476326452f42a3855e17fc00180490546143427582d9171e1e9a16cc2a308c21a3c16c41df8c0a077a16cc4eb0a1a14c45f5864b1a261814824850d070a255c0ef82d8870b13ac29887530d86213c7a089f6855f000c02482a30d1e438482482af132e0d56185899c855f13ac0a1846115ca0d74462855117c10a8e1b489b1055e263c34786c10d9631e43ca82a30c96199c30c8ed914410abe4d8868f055e43841c282a30c7e1cea151c5131a5629ca02dc0030092208c39a814300b61184296813b0d1e13ac57283551db5016e02480030e6a44e402d42238d22261202dc823028613ac02d84610a622b943a983610d8626044c2405b9046050c296813b0d1e13ac1a4846105462b941aa8dd7070a2b941b0805a84070ef452a41df8a1a13ac20484610a621d4466984a6834b1d0c3e580c30c8a0ca42b68325014e1dbc3b38ea0828f18dc3bb40fd8c423c7a04ac34d06da0adc75b907705b63fd47f982cf0ae61f6a02dc53115ca26641ae896a8093000c024805b012a03f40ef81a509d608643a88cd30322051c56b41f78c0a0e4a0efc00300b603f427581a504321d4463c913517ed06962c88a290ea5051e6df864b01762e547db40fd812a016c056835109d6143c389875318f61ae204ac0951722025402d8049000626540a384eb1ee61d4c36182cd01fa0c3c7a0875119a614342308a030c963edc30286c322263d0463d90dd083221040d286f4828f26547b987530d863d040be898c81830dd41238fe3054a032c64c8d350e5e0a3204ac05b0092000c04a84eb0a1a14cc3a88c79226a1d4c63d87b30c32051c1a681df01821dd456b41df8eea24fa0a3c50d09d614cc187875118f244d40fb81470c963edc3028bff09d61434299875318f64374361875119a645fc63691131d0203f420c8865149d069623b84548183088c0ef8fd4812b02541ba8247054a032c69a828d00be1d340d2409592fe05f44d8409187820efc048405b812a016c2758003151a1434299875318f63b54506409584061cf402d80950c6a1434060473d8006025431a8a8c8c9f144c1c14635913e012204ac05b09d6000c31a809483bb077433a46358092160e34d8bda834b1cf45c94095951a143429987530d862c044b8405b834a025431a80ad0092091c1b982a50b061bc46508bcd0ac2016a31ac1a5012a080c02480030c6a297c6c0864f055a) (ReplayFast.packedGroup 6 0x2a223f1c86319091eae7b286bb011a1f8a257c7ab124d11166f99030872f13bc23a8397088a12ba35eca8913322a320b2cc7b0d860d147b2903f0ce6023407d85e90d79031e063816493431b0c63d89a0949f118c8984a3988d60b42516c0c111e125564bb88c512fe25544bd4a2994f20c344f749db8a1e22824e9c2491965273e23f811b0d7d214e4188127191601e46f2415990a6048c429815900e6061a4e2c4ef1a35268643581468e8318dc73587411f2926662818b24932b357401b803101c5237646080cb00f23c84377814f0fb211c42ec88dd0cd1194e0fc836b0c96194c5168f0f0e4e0bf433a80c5019203dc2ea80330049028e05a87e91ec6044419282d701451a462938d170c921954348498f848208ec2ea90e293030cac147493986ce157449c90248847140c2114939864e24e24b4c80110261f62038c2ab00e22a3a49dc36f0c96245e0a890ac8d0b0e8c3428d2e921f17a475a407180e22942342c40d087a417c0b4407180e20c4c18a82a9019642ac4e740a3804a0314051407180e20d644da40718666243c14c837b0e0a31ec762833305320dec3818c7900e226d4554851d035a06bc09e80bb062a1a14497490f94a20aa41898ccc91f743a466048e5860e29da3b8c43d1a1e0eb43b848d3801e002c0bb48c981b236fa110c8c90442082c61048c99816085c5f74071855601c245acb3308922f0a44cd14515d5201e01f83b480e301c41548899100e276a456c06102dd227e03a806f0049226618b8319147122160798d4285c3109472882e090ff056c0a8856690af017c0c648539e5e37d40664851830a01e4712484183b233ea41dc0c51e71204e15e81151d41201e18a89c48e8f1f643a347f99aca378c07146858312063408a812500d6009412686848fef01e40c647db9e6601841ff47d59faa0a5a272c4e50395133e26784b08f97032c15481f906d228b440387a7849e32fa3cac07b08d603923bac3cf0cd11d1e21e843f075e103c0124691a0b22202342c1150ae21f6465944c5898a3cba15dc32d05761a122a6c4090c8906761528247033a2ad2038c07115410a56154909e80e32a3c03886770276043c14a89b509ee2bdc2ae854b155a29dc833854d1cd5152e15282470ee90a5603886770d4204ec08790d5048e0a9414a8ab50d22260a14ac4f7067201dc0ce8a7713063fc42a58673011a17a414a419d86a21d1c056819d0dde04441fa477b823a067a089c68b02262cb23a2c09d0ace20ac035818c8d9731e436590728e6f13e43fb4731805a0632348c9eb06b61a445118731061a29da398cc990e891a4614d90ee855b1cc43bd407180e22a3a14ac079055a03b4071827108e203140eb8c69002606320d5cf15024200b40c44071821e1a440d58ab10bd20a944138373136a01c43478295155a1e5453b873713063e8436786c31eca0c1c0468df714a11e5603b8c990e8a27aa0d5c1ab15611dd6460855d06e2032c0a781551272159c3774077854a07e484e807710f906ae27b877500e21a3c12382a5104e3c5c55a89b5155a102428e898306b206ac53b814b1f42454c36780fb0dea0c1c23a8a5115521efc22141ab8d1e344c325874d0c1643a42fc40718eea091c1528827156a26d428e8983035601c23bac1dd00e11cde1a88f7b0de20b3c05685691c560672348cab10e6e29dc348830d13d51a462ff906705521a443a6c37917511a4683384f721ba1e4438d810f104e1cdc53b869113060c1c5288f711dda047c554808d18d2109454c4737821e209c0ee869113d6260c39b87458626294239ec6b9031d1cee03580248e6f0adc83541dd8c9633f403c82a9145a07e484e823b0ff21c9c06281dd00491cd67218de3031d01de06480c500ee0092397c44300f6322a345c2a5048e1a2a38bc5d908e11bbe03c82a901c51b2e09e818c8d73044c091802483ab344c32586550ccd01c653b8373054a0c1c528834d1fc60c344f5807103a906ae1b982a5193229443258313211227ac36781aa8d4f04f45f8469189f217fc8338ab106e6288c4da8f41196e0d64204851d0d821a3c63c872b052a06b45568fa1095607c43258be68d1701c456141c38cea3c0a0e0c1c103861bf2344c68f1cbd19ee81b8ed48c8b1454788442589e2102422f84248c6b1454204845f110915be72e847522e913961b581f90ae6430a259c8e50626239a253c51f11be3e3a246c48d061a3412246c8fb0626243a23bc4fd0939109e2b382708833188439b43c1868a326a1dfc69322790e4e1528ca4870b3e844964369855238f2170c4f922250a8e475891d021a24420ecc5b519da0a420dbc4050b5e0ffa087c92f1c820a8c087892f123e1a3c1c2892703b217fc48585f105ce3c5c0d3891b036e24b20ecc92709ee0ce474d88f105ce246c2918373048e0a9478b868b0c161a24496859b1f420c1c36789150d860d340f090cb032d06de0b8814b16d905ce45a832d05c1043e4978173124d03be077810e82e70a8c17382a3123e0da474d81d911ee148c1ba903b036e215c34c81731cb603dc64b88d283b307641b4c90b0bfe17c457f41d992363a6c478837306ae148c34c8f170d161a24496860b1f42166c37781d91cc90b3e1a887d2854724c416782a3124e247c4978369025a3a6c5a28ff107090da61ad84f71d36242c5a285f10f12))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c8a18673071a25ec63a861b12e20d646b18b6518d6052412b804501e10e3628985330ea631ec1a186730d8621ac6b1838d18ea2a221c6c3430a2614cc3a986c318f619cc4358d63224a03ec89f8259011e024c2f691430afa186476a87510e7231e416180ad0c3604042438c7515060b7c2228a9106c23dac68d8a750719111663a888f088a2a347d081df14be128e30184b0888b31ec36186491a2e149c22288811c261eaa227c07b0e1e1a9c76444459fa2192468b8fcf0ce90f3e02d898c85ab32348a18934859f333c10285b1080509de6678b9b040908d60bb823500be1112135c05920b908d65c58b9d00be05dc102800f1bf1016e056852d06e23cb4413855d11820554117805b055207f466d818f0d7220ec6e388dc80b702b41178853118205540a788a709c215744138371019631d4296818f02461ae402d824d179a022c0b280df0d4219b433383cf116108be4608155029e229c270855d01960dc403980790d92210c02d422b845e08ac11a82970fe219a2117c293051a182c117859b0cd1059616a8276828f17ac54240ad82ca088c2278165193205941528223069a091c5c98147057613b4371850f0a6a1d443a98c7904d602b437882cf19421584305883284d7000c13584a2828f088c5c986a502ca0a941a68247016209cc2f48ca10aa2088c5c988f7028e088c48f414792360c344818ff1028d1a964948bcf11ed15462a88164894732d4477444fa18a2c4a135cb1111ed088e0b2826b089e088c15d88a8889f09ac3478e6902c909ae0b280c104d60aee1b98fe3069a1f4c1a68247054a02c45e68b3b04e6128c15d802484d7059464c86b502ca0304152834d048e02c413985e904da3284352852d0aa21a843558507089e09ac33646ab89da05f48ab896b06721aaa35ac165054a091c06080b1194214b42a886a10d6a18bc0b4866c8d6b0594352855115ae221a352c16501820a9412380b1194214b42a886a10d4a141c425844f0cd91a960608165069a2e4c5f5879c8b43000c2878925070624222b5c5330ea231e41b08d1b1ed61b842b59072889f2f346ef80af0f4603243fe438d8b4231ec646861118f60d1435d8c8d115e1bf42be85dd0d4905965c982c302ca088c63a8b131252249c47b891f12162d1465b81490f121e4c478892b18f21ac46a88fa116850e264028927070b23c411cccb71215059610a8b9302ca1a3c11c8513068e22a478b8b1309da1a5c39f83850c5e0e244238a5e87132e4c11c868f068e2c4c4548f170e7e050c1ae87c10c7e2cb21c2c14311462a24360847518f21ce432284b1089e3d0a1a3c3471ce108e644b9049104505965c9823902ca13b447b890b11e2247c1ac85a518f231ac09e838912621f5c48d83850c920bac5ec438986b2169418f838d1235059611c838902ca13b435a897f12e20d645bf46b589da05f435a8a8d0c5e3dcc31191570ea62a4435b8a5e82cb2e4c11c83890a1e14b4276893f134e26344d888a1061e3dcc4d7899d0ea618bc3618c7b02ca231c0fc82a910d61b9c6b4438984720e2435e897112321944559831912a11af62768513094a05f445086bd1a750e265c9893f17d60e244ed89ae908f1b9c3eb805f139e05ba35bc64b15660592226c64b15650e361b5844c84732e4c824838d09da23dc48588f112620d0c11c891b126223dc28988f106ca1c2c35b86e11de6112c29a82ab108d0e365c99049068e0e343ce84ed12c226145578f7322ae1d4c3418a7892c313b4311897f047225823cec93f13623dcc3ce8b38871b2e4c8248beb0a260e344c284ed11422f84555438d972641245f5836109da2fb48ab8adb071a23125f6c4ed172641245f5851304722f8428988a109da455c5374beb89da24fc4db8511114226bc5f0c503164a34ea5e7c91b206624c256bc12d15120d740a08dc4923305f456b4887910e455c52f490592323b5448247fd88d61ff25e6c24d018a103c04f808a974311ac69742bb81920aea5cdc5bb09912e5629c860e97272dbc63a88271151019603681fb00c927161ad89c491db13bc27588ec972342043a949298182000c49645cf8182173a486c6331bfd173e48680c11a5224a20fec1fd0b9e09025c7ccf909792e1e1ed8c489703136c755463b8c76189a5b7cbdb104e14b463a86a080b7016c8274b6d96f612b462245d7868213bc0ca45d18ba2175c0e54b518eba0a441468cbb197216d41954b3b854a091c1a68e168cb30934659455b8ab6155c32c4b39933a02544db4b2d912e088c4b884ed068a065457280fb114618bc7cb8b1b88c629f2589c697123d2c467d0891a960303ac074806b0fb12bfe039873a85931efc235807b059203ac561c085031924f627784e91279225e34b89a690a33e9c63540f181e21bf23d9c46112ed1be635c82de8d4f1e243c98c790d6206b4353903e8713149c324838908f6225c2618d011a19159605882708637118c4d442c980f60b22016c2b7069e047c776802d10a105261ac833909da37746b18adb0ea21d4c14d814b029231ec18d87b3028e1be430d82570ac92ad6228872a94eb144c27686ab0a661d443a982ed0d8609647b240ef808a03bc0ca456b895615aa3cec6830ea50e5e73586370f3a1ab41cb4a6b922a01245224a5593ee3b545224999974e2e0a431c22913b91ad64b88a8d0d6a) (ReplayFast.packedGroup 6 0x108c183831304aa280c14a89ba884700b425140c38846030a080c007005a265c2b7898d135a04047a086c30ea60c1c7b9899d119a26c2266c52709da144c2998753099a422421144cd805a257c26689f68a4f14142938007127e28e44d4452788c613b429b87530d86001c0168997131a24fc183831318da444c4ce898b049a0aa432989b68a0b1414544850512e200b4162d0b31475095619b84ef06b2144c40585330ea21d4c3618195032e0b1412a86fc8a0b14143068526899b0cdc2778359005a1d443a9875b18f21b0c3848c6b032a3ef409e80fb099a180a306c33709de0d642898adb0a6604f43a986c31b41180e1dd89f68a4f141429380c28be716444d64505800e1414003856f127a143c29987530d86420c4d745eb8bd6282484189f08bd73d042eb8a7f021a28ca251c4a313ed15be003893e8ac3001c282452b98f21e5c3b945279106108e1ac85130a662b6c3ad813d060e0c4c38484228a0b00b44cb442386b203bc14a88c481df03bc4a1437599fa0dac48b80248087393c021436786ce19547db43678caa2cfa178c3ad0ce90b9609085051ae2126c315912e849b0cec1ad879910b507be2dc84bc833704941d7849e818700b44af4007833636046df80c30d9201cc1ba852b20761eb4003419b833607ba117c45d01d5066e1b3855d03360bc465b8a6883df09340cdc19b05ca0d9c00381ef0a5a108c350822f0bfe00b4293419b83361584172800703de14b42118a908ac30ddc1b3802d0a5a17fc350852797d20c1c44a42f18aba280a126c55d118908be172852d0046108c54641ef96820e5a0cdc527056639ac3cd86c30c6e0b94003850d094a0d9c2968371114e2304065819b045e138409e8155060e0bc418481ef0846063c3d680fb049a022c146808d0552275c4a484eb067a0662293ce6b0f3e1c743cd86c30a1a0d9c016819b0a4e1c4c4f9452792be128e7a08a44884723040aa822f01960dc4155902512722d4407580e3064e23746e38efc86cf0d9c003439788f613121b3c8a711822f3426f8155029e108a003c0070337229c46080cb09b213840aa814f0ede23543bd8024803300b44fb4007904e001c016837115ee08bc46080cb0aba143c09e8155029e0d9c27780190ac20aac1cb80eb01c6117404685350e461f9200cc4ef0a1e00b400c8397033629b41838a86833713bc0cd8a8b0ade29fa0cdc4ef005a128c293853508ba066c07245278ea21d4c3cb86c31cd6444c4ff809714c9128e1838a70872f28ac5258a4714820d7c31b84611a310066277850f0fb20394071845d053214d43a88797072e0cdc383801914950e5e54585eb14b10066183801914e10d9e4ad897d12ca25e4159863705e20c1c18481ef12da252c169c2ab131d001e1b385271182053c0aa813d15ee143c2ae80cb045e13a401684a3072e0b4c00385f316be420a2f9c02d0c8e27d2003cddd0be61d4c1ad8357000d0b4e16985f314860c1c53345f3866e13a46ee842d0ea60a64361911501c5128e28784e9005a1f643ca80e501c61bbc22e82990a6a128c3a991290d860d6c1ab90831461149e460814f02aa2bdc2ae80cb045e13a42f9850f005a1f6407286ef08ba149c29a456f8a1a118429787510aba1e5c885436786ce00b43014397872e2a44288802d0ade2bdc5408a0b1cba118436191308adf2bdc51b4397952200b41cb850d1182157409e874114ae15bc4fc43978a1a15741cb8a268c0708bc46080cb055605540a780e30337066c0c745f392aa26122f6c10d11b1158611788c101960aac0aa814f0fb2038a251c50f0ac233c43cb8739094517ae7358a8c8ac300b451e89df06122982293c7510f2e261429387de8aa302ac235807501c9149e73588c489472a34735820318fd11162f889768817234c89d8ce501710f3e2388f2087231d443a9879718f639ac482438d979a2c0406487d91d9600921c1c14b0e81047e1c88682805b02b4429802c81071e243c98c790d62020a077cfbd05362542041c1ad18f206bc0e080ee80b71d4463c8a5f1f422a32016c05b005a02b4041811f0fd20b562768f370ea631ec0c2cb53135900b60568083023e06440168185046a32443f484e7071a0b542898383153d0e360568c9109ce0d645108b290259077e0ef8a2085ab0d6456d814b1189077e0ef8a24846b047c1a782b706d618ec75b41dfa06623120c2c0ad0132020a016c0ad00b6020c08f834f18ea3bb404c802d0136029c7688701057230c40358185046a27720edc3350a2614cc6b181db0c021d420edc5130a662184462410b9cd62672080cf410d8626dc3a98dda8127144c299875118f22b6c839835d14e1020e04983cf0126020c4ab40f18baa076a041c09309da0b0c056817901e2006e1ac83450a2614cc5b28adb0ea61b0c63d88af032a065c07786710ce6042c041857d090e006c15a876b081610242f940f1812631d4506409380b603c449f80f109da016c63a89a7012604043a98f7f136d04061a086c318f644fc339825f072a26da049c05b01e213b428789af00b60d0463a89a70a661b7c3a887530e721b0c63d913f224a0b543398093011e097c07d81010afa186c24387fb0bda0dec12b8357136226740ef84a284af3f443248d170c1a182c33a8aa720ca19a2078c4ed0a2614cc3a98c7b0ea231e416180ad02f2)) (q (ReplayFast.packedGroup 6 0x2f341e74037997207b200cc037143e052401b80192166255a0f3c33d03cd09f639a8b8883cf13a4086804482a70b045d541019586063a061c513031e063407d813d22a2175a049c7f71da204f407d9152806f00240498825006d01162898b910a6500de0048e11000e09f40048093055a0114296802d006e04040a989510186278a0a9c0090556024c15681e6806f0ac403c87f71da2054c09c8037007a03b438b8242820304044cd830913110ab66c48e7f1b2601ec6764045808a0ab428984ed00120d941558eef064e42dc7bc41e7805a079a156c0450a2609f427685330ea642244c241e7839a08440f38b88808b09f419d809309da002400382ad056201e43fb815302ba1f6428780ed08ba14bc3a98c7b00890ab613e80930012001c1b28eef064a3d2c4c58309133909f6016827d0bfe22545e9427d81260024276802d082a158413e8207056201e44c787f71da20b240a9815d02721f6401f803d19da2c145d98b89174a45cc1cf427d8a260d941558eef064a3d2c2998751055a294a049c093029338440044101927e3bac4d740c38a26191a049c0090186052404983630202144c276827d21662aac2b58aa484fb25ec2898ec5129e1e4a049c00903be0cec28984ed04fa42cc299809314de1d4c0a58a750d861fca13ec8c5130a25ec1c1897e829300240a481df8d3639520a4c0c30a2613b40168a4d0ad6294a080c64b0d36344c1c38e35064a09f2061c007005a265c49f89b10bda26ba004c0c300122832061c0c30012001c32789a68187030c54180098012077c254810100f63624183812c820312a416a81df001204040a480c308721194183886713f51196275851308ca14d43a88c7918d604f418987f713d226e2254c02d029227da16ac1df0292030c01689f305aa01ec1838d8913f90b5601680c3029227cc0808513001210e416a8a16891f04843df41df8202123c0ef807b09d60d640c6813d15b5077e00481490202123c00c851303be284c23289e9143a06ac1838a0083bf00240a48101091e006427583590322077c09084a883bf077c1688a1083bf144c18384eb06b2119456d81df09a2192c5ec84ab10e113461688a6e83bf144c27585350ea20ce461a829903be424c512448f805a0524061800913e6286418382d113fa06ac50b4101820205260a48009091e0d642898ed51a6e134469487890532117463c8c6b035e04f405d818d01d201ac459448f829216440038b548873048423d82e51b2105260a480c30012026c0618009005a001c0a48439032214dc54e83590c42123c183829b118a278c0af87f685ab3b1416a8792813704847c98d910076026c42c882b161110e64c98313131201e46c4830713350b5638e8438829317ac16a80090292048426845eb80120524061802d0356105e534830714890b5600380c305a9052620b864f082e030c54f80c302f2052454e4537805a291220bc417000e26c220bc0c30a6e1434003882f005a34a44d78b53132e188423a87890f1e1ccc20b45378186001c4d644d19daa1e2463c885089533e9c56d44a389da19c43108a8888af1e243c9871d0a5614d20a4c2d102910cc63c4909302590b464078ddc83930dcc325900a818700247bb80c309da143c0168a890fde28ea077c9e91511030e0048f63064e0cc43f48111016a02bc077851306b213b41fa8cb30186009422e806b09a20a6407140ef80123ddc7b1832706621fa408880b5015e001c1fa80c308ba13b402287930e3a26bc2878d26818732cc39d80e4808b00b433889af0c42265a021ca8b216628f2004c53709de03bc00480bb005a143c25180430bde21a429a86b306c20d743a887530186334c36185eb008a281c4fc840908ae233437a84a91415010e29b80ef005a28ec8598a8905a203bc29b802d147642cc54481c9094613bc00480bb10d20d7452f80c5019225a42b8804285a3117423182d114f9072625180ef0a1e14dc2778009017600b45068a3b15220d840a38869227e175c8418463011a03ec54481c914f9128e07784a28c1b03cc09c456f855242741c6453781de25c2080c007131903be07780090202144c05d8359035e1b3c29b802d211227da29bc359066e144c05d81af18f21c0c1bd84cd0d9d149e0a88812899b13bc4d0410181de001c4c68101005a001c4cb8007060e0c4c4ce81dd13150406003802d132e0c4c183850f136e26744c58101063a0c6a077c56f0a26002405d8359035e1b543cf8c790e0600b44af8333060e0c4c07784cd0a0b077446244cd86b20dec14c88c5130a108e779860513d909361b084ef19d614d443487510ea6114446f83c0828f1b04361852b2261040627785350ea61b0c636824d2225030e0a38b611509023e360878910dd016e59287048013133427784230a26030c29987530d86002450680459e822a0a004c009099a13bc21185130a661d4c36180c30a0a00b451d87e52292023407d810100b6010e5e6864b03ba0dd403983af0086066a004c4cd0846030c282848509de144c29987530d861d4463c802d1476223c5068a910fca452408480ff06c2346c7b590730dc2023c022800908a23cec25586130de5133606189708947001c4d34423800e030c4d34295862627ba12ac7530be5040623d86908187133428284ed02020d64289853315b61d4c09e86c30186) (ReplayFast.packedGroup 6 0x45a211cc9a70a1a1a3c58d84ed14fa2b9429883bd06ba1d440f88cd30e72344c258860509aa115205ac68f21be08e40578f77016a37843f48a89147603ec08883f50f2a2c6c31084588473067434781df21be0e6c12a85ef0bfe078c252852d08e20f1c11c42558e9228ec12a848f1511095627681e3081218843228a0d0f123b6211cc239077a29f211ccc470be22832115c2e51e29077e34790df1151076e29688270d1e437c09d4147800e02fc5b78914817f051c00187e901f623646648007032224ac0d280be832b369c15588a709c213644608bcd0e863a2c0b08767064e1f641d78029198611020a3c00711e21fac7b940c194722482001c1db000e03040a381950006144c155869b21be077c29a87530d8623c457084ae83b703040038931032a38440ca80030182001c4938385212223c20cac0c1000e247c00380ad0182245400380c1124e001c060830703be13ac001800706660d6428980c110d214d461a80bb0ea20a6463c8c6b027a0c4c48d909f120103be14c809081cf40cc48d4091a066076c49b4003800e02440738007018223dc00380ad14d6000c45384d91c9a142c41380070182077c0a385a10b9e14d41c881a501dd0526168891c8007001c060800311ed024606088f68007001c05680c1122a001c060891f000603040038927000e28b4060823880070ccc0038149000603040fa860511e2143c0ef85350ea21d4c66986c318f6065407f8927125a1ed42048455191a187404840ef8182077c11580c103be03ba115c0c113d2248a077c9e91a52241a073ce11000e03044138da7071102fe48f83071189010e0c4818d00d615c2003c0071b4e006e1158007054a006c13e825504d202c4021807b08d6039c05d80bf05760b1454440bf9522144c38586e08087001c15282690456006c12a851304fa2c6c02182bb01dd010e28984ef0a6a1d4c05f8ff9008502fe123851309de14d405f89730ea509a61158007054a006c12a851304fa13bc2f785350ea631ec1a28cb5069a128c51d422b800e0b4c11580b1036d08ae169807b000e091c152801b04aa144c13e84ef0bde14d43a986c318f632d47f4903f191a0c8c1a6826901f6186405f9127093e2a441d48a5d0bb2429c11586690512179c2cd42d3800e0a9400d82550a2609f427782d305aa1d4c58d853485a7001c152801b04aa144c13e84ef14f614d43a986c318f60b4a077c0ef14750b4e7f482d3207d0a5614a8a5281873fe4367401b84aa05e4061827d0a2613bc00d853286370e0445e8630803713bc3f5801a84ab001c1528254836f01ec23583a302d22e8421e81b70c4a178212ac0070a96269c12a831b04fa13bc2878533000e09f42a58753196a0d344cb827d000e152c85989ae8637001c13e854b09de28e418d88b705ab140c5e680b10d8631ec65a8fe9078209a423f87ab107e3a74684425584fa001c2a582550be61d4c65a834d135e42cc4cb425585aa095400382470a5a1b0c63d8cb51fd231b4646826704d203ec30c849f224e0ea441f85d9201219a4350859b0d02179a16ac255000e1b0c63d8fe918da0b4e6468d071f590b262f48ea885831a0444040bf8a2213bc2fe40bd88a202fc05e872b0d5212ac30984788563038c138807900e607aa13ac44304e909f60038da7000e06744b8827d05620c1c28282bf86262542158c2b1127e09f44c284ed0a260ccc00382c10a6a1ecc22e84ed08c614ac4ba8789057e3b144bd42c18ea2006467a88c48563152c003427d800e257c64c88c504fa0dcc7f1868b055b0c344a8427d800e257c64c88c5055a25dc13e898500321642156c27d09da257c00380b1069a091c15d8393130a17a486e854f1fe2231213ec0070a9624fa126c5030e8d088e1b58f0881373ddc04d4065819201920f6c2a90ca503f627980fc83bf1b8c087418381522cea0a4c13711d9051e276810e8187094c061414582f2088a052c0a513a500760bc801c818305e40604049882a012209bc179028904a634a864c80331a54430400988da04da003c147000e144c00c818300f600247c880c302922894365812912ad052606181491435060e0a4852d0e3211c45e441498032001c289814909de030c0168a3913ee28548448a4e800f001c061898c8293030c00480191f22255a061c0c3028f077c00440c383da060c00c814700f61efc0c680c3022a0d840a48cb71545060e0048019028e3e4403d87bf031a04540a485ff03061a6c70489768307060c1a180090032051c03d818d0f7e04540a484ed027a07b412685f11daa22743c4860518f206c405d8365055633dc777424d801200647c88976830700640048f911309052623583a30d0a0ffc03087d8828f00242c180190012051c03c852d005a0ac44c787f700be1eb47688115024a05220a3c1ed0032060c0a389e10a2627bc65b89e30a060796231824c828f060c0f68019005a07943e6834109de144c242817914a632dc1b0856b148a020c5268503028e21ba0c1c00900323e444a88019005a0794016800900323e444af827d0dca073460486610612301446282cb06c62d8c777832506fa0bfc5fa8183044a2b4a13ec00900323e44016895f039a0aac3be41ed83da01e4003800900323e4449f802d05a61fdc768805f196e15c45e689ac83db001c01689971316073413e414987ea))) (q (q (ReplayFast.packedGroup 6 0x1c0a38912804300740028045009200640168a3b138a18140fa89f70042293479a8218812301243f140458032265c016801d0a22001427780490006006431188a1149a2924281888903ca28fa016c0190092031a010c0491ee60e542668752800b0064002895e803b05f400cc01d0032144402484ef0fd614ca00cc01d003200840248005016e231404a802d004624fa016c00512fd0066010809109da00b4052802d06c2144c0248007000a23a427685331a363d1419f87510032181405d82ed11d60914737402d8a260124277833d03ce0114299810901fe00b43a840a58092232a048c0210092001c002809109de0cf402281030149024600d804911e6267c4b5402180920074288802109de0cf429987510ea61b0c8419149021203fc0168ded0092001c47b80bf1e6a24b2016c79718f20d8437090731de63e1c0e080bc80430dac0248007000a006c01082ab005a024406587cb0366369c3fc8995032d02de0248007000a238c05f802311dd00b601082ab003a144402490930ea2116a010c049003a001c01084ed00590076024801d09de029436d8dec8123001449f402d86b60ccc288800500921de468d842d0c660c54259860505321c9a010c00512e1007608c8005838600140a2801d004235bc2768091009200b4288835b0ef2346c21686330c0a0c3c14c86030e4e28ba048c1c3000a051400e8a3a805b0074002814502f90076002831503860072010c02d000900760108049000a0cfc27685110036007429987510ea631e463d86710c3202440578169016e0304546812d0f82008c4d340c18a5a006c35090db151902de296801b0d4213b40108005009212941858623134e0dc40d2820305aa2f1a048c04903c60012010c1c3016d001602480070122001447b80231259001627680e70292024405285110092001c0568003122a24b418380c1025204b44908299000a0082073c0a50092001c2768511015a012448a892b08ae3b12048c049000e051c47b8049014a000c2838007032203bc0a480e7022e0ce427680908293012400381c3123d03be02480a50006141c00381c3032213b40a48e4d067203bc4954149815a01240a48910812301246b18f7f053202443a840ef809237743a880ef1ac5073e024800682fb006c529411980362612060c0af08d6046205bc01b152102960248007003624c2016c01b016e007200dc0a5009202b4016801a814b03040528827132d029606080a513ee01242878007122a073c19c84ed06b205f418788c503da0eec21640a581820124001850f000e24540e780b712be05f445089971492029410cc30f145d029612382a506e6032c1468d35201a236c17c909706ce213405241cf818200b451d40c7800e2452060c0c1062a073a052c0a51a6a02c406381610ece09341d788c920de00f413840c1904e012400388f709da0124289821921661fac29a84630092000c00380c084330124003821911e10306060892a8433073c18a8049000e073c183812d03da0b6a0f1c4d31511073e41381ce83b711ac34241cf805a0124003891f09da269c8ab8a5f03da0c5c4ee413792f615344bb41199742103c83083a30c86227c1e2856c822f073c08c8262805b3354024802d000e04dc27681db104e012400188250a1e1a6c66482ab132e257c526861516fe22841ae8a49008a28bc28180fb022e4294689864b064a137c30586551ba219944e48576826f012428784ed0a66012409b80031992209441387510ea631e43618ded12fe24fc7d088c503da0c5c4a84137904a0124003892d0d3601240018cc9000e04dc47841db809200b448a41d5854e3b7474541c3809233240014107820e25ea0dbc05302dd067e6b28e43033d065e5c482c716b90126024868f1ca90126024868f0a5a04ec78b873e80931a3c72a88a90d1e39540248197036d049e1b98831024e347c7538597038506de05681b6832f01243478197080e344c325860b036e189c33341b78d2e28ea0cbc8270432225a024c68f00920b940db81d5026f209c155839b058612940cb8d131dce192c11681ed1bae20e426f84d9064a1f746ae813703b6195484b82f10941076e0ed908b0fe9076e495831713c904de09b89270b8a242a0cbc2c30a1a078c0cb891b026e37b442786c508ba118c18b87330f0a274407e807d1eba29ba0cbc33d09de0c2c879835d02963e8449586cf0da21b0c3568197011a08e412a81db124108e67d086cf0d8639a425741e386aa23da0eac1b70a5a2c4c185840703da0c5c66641b78d1e395441382e50d1e06dc1b181d505a20df20dbc827112e0b9419e84ef21e6052c7d086cf0d86065c046837d0702078c0db869704710e060a5835d09de1184572437d8d2e2a22172c0490d1e395417242198296012417284ef06ba2b947d086d10d5a1b3c361804905ca3d94046869709de14b409d850d047217bc1e882190d2e29f40db8a8886c714b40f8813a85cb1a5c4b842a385460b4c56842d5879238dc02e81b285a7040c083896c85a311d420c42c59ca2109213ecdad079209a602e80e283bf188470041db8a1a118c1de84cf15c907364fc89cb039a289a024c697009102d60a88dae80931a3c0ef81db21be269c1cd80b5162601240a181e3028a02bc51d823908d60954544830b03e23c8c4878ee684ab2e841d1840d0f42) (ReplayFast.packedGroup 6 0x1a4c08b40a580e228ec1ac813912be008405289150386293428c81431ede1b3c36986d10d861abc3569045149213f42a3854308de11b42918a3f148a294c1de8635096a19e45ed41c3922a257c0108ee3149204d40828b5c814b070c4fb8071147604e44af802101ce14847718cb11492151c52284f508ba11bc28e8409147e0e74170808d03920b340e786fb0e561b5c38a82c90149073e2438bb309962f5a052c51d00e228ec09c80e706b206bc05d80a48393147422e8071147604e407383590d821b1c63c871b035e3aa405d85e9014b0a9405241c380e228ec09c895f0042070c48a80e70a423b8c6588a490a8e291423780971e820b1451f41c38272257c0108179038629342908ee31962292409a8a45020a025c57d8575148a292451f8e19103d070e0388a3b06b204e44af80211ede1b3c3618f41148a0706236854680e339040104003800601c2087c003021d06ce0018ade834b000c83341978006119a0cac0031559062e001892e8313000c5504185800629da0b3c003153104e60018a51027228ec34f813921be28ea09cc139122a08640b38a530312062c52686930309062e0018d4114a106260018a510a0239340b38a530d1e061452685211aea11b45228a5509ee1e2420484a6830b059c5298361027224547b786d506321e7c4e382a90845059e0018a510d3a28ec2918139122a140434c8cb11cb6397c5228a491036293209cc00314a204e4022c00314a2140472680450a8e39042368a3b0bfe22543498be882731244529411786c2147c337879b0d9e3e1c0d6863305b1023e0018a510a42257c3478a3b0d32294c08b8a4909fa11ec7c7808e822f257c08b8915061e3e1451786c1063223fc0fc89c6822f121428f895f06b2024c08b8d8906d619447aa8073122e04e208bc9c7061a28ba04dc045022e026a022c00314a21a7c022408381063e44022411780061a7c52840838006294427e8083132e1ef41cb8e410137039c51d40838006294434f800314a213f428e848512be05e43478a3b01ce0d6419b852108f61a6452984fb01063e3c360886e808b000c528869914a61a3c2808e4d008a27dc0d5809b1eee28bc08b8a4c808b000c5288a4909e6140434c8a5314761a3c72681670a4214ec52680450f12295486e80af121d01163cb80451cd629140518a2e82cf000c52884f31d7615045228a55112a117423784090f2228fc38d8c7c82930c741508167029242fc0c28f4d04e208dc076418582ce42fc1508147064a061445f81c919dd06160b390bf0542052443e8e2704e2341c8b2807f152505260b382a1217e21f40fc80d7030a075c0a48270830b000c43e90bf00ee043c06b81670542051c1a88325048e0a846508f831aba05d20beca7d02d31a4c54d416790fa0a840fc816704ce033c11d416790fa091c1b580c90ace0af419741499b16161411f4147848e434c65240a581fe37dc12386ef01c6408c158816d014a32e20a2c52115e904de19582928253174c086c699021a04661b98e28821b1fc478240ff8646379a077c51508ea361a023c58b008d039e063800d00062944472800314a2077418989ea818f0034350813b17b503060018982801b003476b84ff05ce105c00680c10ec63b5c27e84e7018e10244d889af132e145423a810d03bd031e060800d0d323b5c27e82e701ce102406340e7949a0c1c53940c78a3a069c06380e717b643cc0f840e788ea28bc15a8166818f29241838a6e8183003434c8ed709fa151c23780e709fe01264bf895f12ee25d44bd839d077a188461b84cb189d01162a68a48801b003402280c1155e01243b189b68183003402280ff0212145c19a8763132e1a4c06080ef08da1d8c2b780c6818313ec12989ad030a3bac2048793135e1bfc27e84730181045e33d8a448213145c1ad84fb0d26169463c879720e61b847c38ef309562ad2022c98512fe01143b1893e808b257c18388c5008a11b42b782be808b1a4c18388c50a2e25dc20484f71daa1e2463c87970e563e1c25581b101760c4c3ff8950801b00340228aaf01ff0d6c526851b0ec626c4049831313cd039e71b83c91b5a062a022c763001a01144db804986b214640498294808b003434980450092263407380ef860e2672073c077018f0c4c4c54049860e145c1ad809300920c4c4e8404986b642c477986050a2e024c1b5908906261b3c4dd8fab017605b2022c99713ee13ec3499033145e0a941b58cf518ee1b043c49113207e323435d808d01f618642f4818f031209c417c86390cd100364bf800d12be11b44ab8307016223143f085f70bea15cc152836b122e0e32006c95f12ee00343498984801b13dc4ab8307118a031c2938045001a002c03987ac808b0a9412383f5008a159c0248024818f25ec09b87c2818313ec04b8ed50be210243c887930e361ac42158e790331017602e8dc2817f13fc47040b786d605b2056c3f501d50296346887b0cad025644c809518aa0f8461d409587ca445a048c7cf041a2752024c36b01160a3414985e5109101161b582010dd60b5a016c6211d8a1e24300882c8047000c51140218006294200ec00313d5006e00189b48033000c554400780062ac2002ca8f0007000c0e780ac8007001402480030032006c0228345003a14440108023000e02445248a4d012a065451740078092)) (q (ReplayFast.packedGroup 6 0x720f6c79b0f2e0b620b5c037000a0adc1ac816b01820b6c1729135000e0654839865103d905ae01b800506b2354400c816b032a1ddc18c863315660072172c037000a0d643eb813d056e0b6c28e81ac85c300dc00282b70316322459b82350036065406083590fae04f47cf82db8d9e31e416cce8f0b4a0d3401142d3804200dc18a80048403080408742a1971e2d4205ccd771e660eac1d180b8852b306414a82a115d10ac667c8cfa847b35ec0bd4201826a05d20eacf8721021e6a0d9c28d0f4e0a4201bc2ab0ec200a2019c2b100f607940754029805222ac1b282ab070e0dfc6d38327036607e40ea8ee10cbe08f40198036836706cc2ae82ab06ca0e1c34787bb005218cc455864b0042001c00d8f870f36422406041b3915606ca014c2ab06d61eec1c380290d3e0302014c2ab05a60e1c014869f0a12001a014c2ab070e1a7c155838705a63bbc193802906d60c9417f813d1cda02ec16c851b0d1e088c100883b00360d840d88a0f0d9e062c63d89171d8a2bfc3d6801885b322ac01042d385560e1c155836b11563bbc19282fd05fe07e414482d3179a1a7c0d98801122e2bfc07142d38d3e0b4a16ac1890be226ea169c36b1dde0c9417e81f9003a0aac77783490bfe0694455836b064a0bf414481f90ff22e3410d8ba885a32e9c3be42c986d63a7a141c2831b4900ae20e802b0b96065a083c10707cd0a8e15182d312b1041e73e803f22a9040e0108103020d0b1e58a8c4b084230da000c5a700010b1668e854285872dc40bf8ad2857f2ddc0bf8ae882e70d34138817304d90af65e680cb1182154436441b981961edc00181b8856301ec23780ec854f050c80142a187b22bb214ac3e5170d02fe23680be80e301c459a426789b637ba131ceb10fc109562468d61122109361ac824c82f72d74563817b16d5093619c8fee849316040c6423981ce2772116c9df0c6e272a115c4dd0e19086642e8d7483ef13fc83e8eba813b092404e808b08221f120c4c11f045500460c48011021e07dc010830b05ce29a20fbc11f20922a0a08fc1890432047c551851b06b6004408781f7153e08b454e823912ee41143608c791a5606b4534813d0ca237fc7878021062e278a11cc11f154607dc54f80110b2a043a116c11f154606240fb8a9f0022043c0e18315045a25da0fbc011021e44d436a879f0022043c28d8693061e0c547638a690632008431981f684331d8c4d64205862a00820acc66f0e09047e008810f03120b9c445401183120864541820500423c044bb811f14d20d5c18689e31da2048c0ac8aa3002226b428e809282b3062410280211e0225dc08f821914d22a0c18689e31da203ec81f86c10f2e1a4c8388e6b135a056454f411f840a008410c81891e0208e408f4219840a0864010420585860814115c1891c822a0a102c021040a25dc183822b14d108161bb80210322039c183823914d1047e4bb8a83066e06241738aa31d1226b428f836101ce1cbc54e8693023e024c1bd8299040908ae0c4822b1e022a0c010831313c64274640876f0abd08e60c4815f0ca2364c42e8d891aea0fc443342198432062211bcf01042a043a083c107004108b673b802084570d2c1c742198d3e0d1a101c0cb0dde3c843ec847083e3022c57f41e79e5a039a09ccc130a51047e15b8703023e1c1208bc039008b079c4c640399442146401c8957008a28341ac81391216050c89a81170d9e00843619045143e454c31780fb093e07c40fac30f140507c601182e7056e289416f8693200a379209cc03912ae01145068023027207c40fa8a0305ce28941018803143e1a4c102c2b706d638fc3608789207e3d9464686bb01f6023430c84890bd20b7c41f8bb284072834006802283eb07c44dd8045061a28320f8c045141a0d6401c89571442146404941398532011450683590072255c19b8a210a32008c07381390a8e1a3c34c837b144a1c0c17d903318f218cc50181ad03db04f46ff41399442008c23780e1142a063471b906c808b390401140399442008c0228a0d0d3e0d2c0f68e351216280c01c8a1f061639dc09c4045804614045108ed7144a01142a381ed08de242c50a8143077a2dac71b8bbe808b1a3c819812d008a242c18a813906321c844dd4045a06604b40118f01008a06ac50f802d89e600b20f6c0231c8228342808ed7144a151c2a1846d08de137c50d822b142a287c3d2839d0d26310a01cc0230d3e0d2c34e8e35144a00e4501411792ae040c0f38023131a07b427e8ed7144a0d8428f81171442050c8a9411789fa3b5c5128ee30d1e045a0f6c95702060b0c0bc813516b9079e3b1802283cb033c08041e3a042215c10241df8fce0bd448b41dd8aae3d5a0ebccef1729074e51285f11545073e3d789ac839311144ab41bb97821124598409b869a0cbc60f82f70152026a052c8bf1951026e192903480ef01dc010811319320074186818480ef0c1c189818500ee0072047d03f0181020e1fc8035076d01c62248bc480030ba430881d30c7a00043c086e91121008601080710ec6265a038c13912be01c451d8359014a023c5268083149206ec04d8914837714640a187b88107008405280710d32294c09c808f149a14643478a3b06b2257c4328485010624540a18f6f20061b3c36a8c7b0f3e1aec6468ec70bba18442be81ba8387) (ReplayFast.packedGroup 6 0x6862a38002833b11a4001419ba0620b52031c5210589010600185970082018c67683e90b7a336c2a48d74833313fc0014195800606462de80630a42336a0c5c08502e9061e02990270eda05ba0c2c18f02ea043a04ec187013905f627184b909760c120bdc2a50ace0fd4074416d95c605fc5ba4101820203b204ac095080a00420b5c9a702862a320b4c75d097a0a320b3c3bd002105560bc82a2829f07440a78b0f04ba2c5a0a7c25b04be2ff20a3c83f04e101a603480108277156c7e1412788060a54008411f8f9e0042089c39d002300e40084109821e08f41da40ef8d3e000a008c01114f900e672080028023000c01c849112ea042422e8003007203bc27d846d002217c47a080971ca5042600e803881e3068400140ef80722854001800705ce28fc1838a6281973b3c001403980722a6a060cf13000500e600d89a9000600e4236811f08120304290867702d203c427b8a15094e3a6c15286c10f1225d481f901502260b2c7fc80208183030400d89a881832a5c001803908da047c33b8169018203c48198921142a298c18c90c113c10306001803908da047c54b867706ee05a40789033142a298c74d8c9901cd00e633b837702fa049c001867701de2a5c1bb801b135240cc53180c1023e00244ba80e71932042401c40c18cee049c0778a970006006c4d4903314c6032c07880c119322852077c0030a42055c6bb8ebb04ce25d408f84c501de26a2093c921003626a41878a630632278418a87210041044e3cd86cf1de63e1c37090730c0a02ec175816d06d6298a078c69306b213dc2f88ed5077e373c3c4860114c5032e13384d90a0213f44ba80cb01df32dc20a8a15152a2a6c8598f8f00421b043c482751eca1b3435d40cb8a0225d465b84fd142a2a5454d8a97216640cc0108c9914c503061bb8d75001a35d420a8e9b0bfe045c051c5f117a502760bd810e81370c44513409989c2150a047cb5b08362d5a03bc451056901462908267101100de6ba800280670ed471683b2805b099c00140298a82000a011c521000500763ab800280371d8c001401988de00ca003c2bb06e6060c7f183f502da182c3788247054a0a341a6809d013607ec16480031c82001c4b88951061a2312003c00303060dcc7f183f5048e0a9415d834d013a026c7ad816d028e02340038409003213ec7b286c70e3608bc21440198bd209bc0f0810c800b08cc1484003800a00a40c280030616062a002c02118ea0012003c2bb0311001601481850006062c18780048007000c0028029030a00641548076800700640019049000d00660148185005a00141ab8023006e0084003833900a2023c060801b01460dec347812700323c5c0ca814b061a007403c8f9f0da21ab436b84750a3a02643ae86fb023e03bc0b3846b0f15028e01481850e061c1463c86c31f4240fc0ca80fb04ad0266047801b006e00840038029030a01e40fe90a701e2059c04c86411fa218a40ca8019077a11d4396409986e619d44c0408f904e001a011c007104e00b4028801b018200dc0108005000e00a40c2830d06f2007403c80f10052061408980230e3e31e47d081951a2e3f4433a4051806e00847bd8e77042a3bb400c8189034a17fc053874902ce0ecc1ce8bb6806f00b40028029060e0612016cedf000f014400382ab0059001e0288037032a00a40c2800706be39ac3cd86c318f631d47088da7004218540608023056613ec35d8c8d06420964165819880a3001c01b81950a2e04ec01481850c6e0014763879b00a2030407389410276001c01b81950a2e00a40c28637000a3b1c3cd8c7b00a2030435d8023034a042400d88c1057a05540a7820300ef0c3400e40518a2e00a40c286371d8e1e6c63d819d004601dc33d8021042a047a01bc029030a001c01b80050276014404c8307004101de76a8ec5023e3ddc00c4051800a2bdc00d8029030a030427d831f00ee008a01bc00715ee006c28f8029030a0d7c63a82ab06ca38447778da7005a0c9c01b878918f21e5c33f86051cda0a3c05d8051036204f43fb8276806f030427d8021119e323476281a50c3200645e6819b1056010a016c68f02d500a6047802905a6062a014c0370036147401680cb0182023c0018037003600a4002835901460084325893b03560064762878918f206b40d7813d01760c4c180801d03fe01e43b780e2805b032c0608029000a00dc00d80a3011e008400381ab005a0062065c037003600a400283590146023c0108191062a42cc065818b0032364c73f8651119a33b428e844e806f0db40478037034615740dc41a3800a008418a81e70315028e047868f0006028c0d1816a8147023c3478003014605ae1c3813a8147023c3478003070e1a3c696801b011e000c002864b1a2635ac065816b0316393447d874d014606920b5c08f0409032e0028359032a008406080e709f6453c0c5408f806e0014065868f0276068c6898ee706de1f5c325801b0a16347c09e8359035a1b3c36182830cea153c7e0834f20ca03ec04740cb8196030411a818b02d61edc00d40cb806e001415b80cb00360d640b582db03da0b8400390731f0e0b6609e890c819700dc002855d0316032c1ad82d9000d032e01b80050aba062c15b81ed01960b6622682d88197032c15b901b032a15740c58005000e145c3ff82d98632)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1463c86c321a206b2024caef187a08f4625402f8006043c00d82a50532012407885ff005e04b4237854700f62b343df81b11aea08ac347815d00a2068c27380b9049e179c302828101ca023481882d503120594449833902ed04b60018521025a35dc2a38267043204ec32f8249098505de39b81a482cb006c01c82a5130e277c162889c827706146918094825b000c070818d030a057409681e304f6333c13b82790ac6155c63285b10cd20594318412d81c20614152813b034640c415285ff025904ee07082a50bfe2e74096c2d517a50246681865f098500be0018521005e055c406846f01c2037c06c818d030a38e40ae811d06460c9c012828f09c61044404827f052d0126087800300360a9402480db031a06142058501046e067c459805f01b60a940cd82a50bfe00e456a812c8093043c001809101aa038403d806b04ce08ac4108aff058236b408a8049111a06ca08ac1110e9d0126152800301c21d5c09d807b00d6099c06a822b10420b042a38dad022a3704024800d05be19840d94049854a04ec01c82d9009104ee6f18e31027638ba024cdad0bfe012416f86610cb60884116411580f636b401c80d500060384115882115fe01ac15287a9022a080c0244091821e000c00d82a5031a061446980f302ee0fd4030805f01ca11bc16d869906020c1418581d10efe37cc048800d22461f52185c6690ab60ed41554305830a198424b82aa860308dc0908e3906460c9c14b8d99197232ec807887685b7000c087801b031a234c0c280f307ea0394237817700be19b416d8237024238e4671831b06460c9c65c829685b70a9400181850cda3c6c0c6801b01e605dc02f806100720c04397862d021a0c14188830b17b2197416d43118bfe074c56a86d902ce314a185c63720622742182c6a317b5024615285ff00720242180c2a50006061478d8497031a006c079817700be01842ff803921e2080c767809181220b642d68ad5045b2f9c11689d8858322ec2b882a2825b04b4010830713b90866001822b01aa036c03d8073104220ac10c427f84fe0b04440867d0c1d0bf60c68185012a03cc43c42fb8d26074a17ccd75022d0bde17b89490622258a17bc319061e251a17ac559075a104a16cc039054a0af650685f103110ad670c88bb01d9062e067818a855f2f6c29e8259856a2f420fdc65110b906ce0d981fb176a08bc5e041fb84b209445d741c389f23d0472882bc83672ef45d882351795030e061810f02d31e0c00140c3836623dc0b482f50a3a00e415780030a42043c23680c31216070c58688f0838700e448f83590006070c2d2892b18f21e5c85990731d8e0b6401041b391ee05a417a80030a4200e448f810f12360abc2368b0d018623c40fd890a82d3000c08782f708d224b447b8039123e0bd43d885470d1e40cc48d836b05f206cc0b4829920961c0c2958bc882d31d741b58da502d106ce3ae86330b720bec25e829903650be6001810f05ee11a42a3868f05ea24b447b8bbf05f218cc2ce8e8685f33a5409e9003088e2f2217bc92d11ee00e40b382f5055e40cc48d8bbf1c6e154a17ac93100062c7408742f195c608f461142ed8646363a0a3c14708790bae5b68c5a85d32d3c59384ad169109de66b827685cb0c3c4e8409b83c2026c4e5830b137d026e6b0809a85a7455488c8476810f021c16942e184c2045a16dc2ab0762156c33142d3885e104a0a2c14500050b2e57a800284e711bc00142459b5a053407541afa27603920a0ca5f0282269a07fc52109fa150c23d91550936164c32d81851cae0b2a061c0c304e6091467a86c10f12421c81f40c3854a3a6c06180ff0ec223aa07fce9b0186239c08780b101fe430415b40c38042043c1b0851f016211b415280c31e4a06ba15bc2b7069a0a9412381831bee0dac0e3826c84e73904169891e848b3a6c47840ff821e02c423682a51d36246c4788ff12066043c27f86bb0bd22e0475a80ff04e210f441b8597048a244c25b84c3008231da122c3391fe21aec2f48c8d0c320d341398245065a0bb4360903f01f60b72169c30712350b3e6f2866b1ea63342165c3b5060625340c242c990da3cca162c3450686255a15ec0970be210a215dc36b1a150aae1558bd0856b2ecc12c8bc8806700d401942b382ce2efa155cbbf046a2eca151c03507660a5627e90bc809306240248021141a3bac54442198a42099c45282188133137404c428f87ea2082131c26303ed08266138c1504122fea141c26f1d51065e1e8819684eb0f441e1401187c60042137c45f0021097e1f0801084b30f7c008425787ba004212ac3db002109461ec8010847b0f5c008423587aa0042117c3d3002105a667c816883ef11b40fb400d86ee0032015c3df005504e670c813884070ddc07341ff854a1592041c589010507f6054874483f713ec18f41ed80160e2a0f3c319062a0c3c4de41e1891a095447e41d18b12201a0dcca89004242cc4b84001971a2e7c0008be4817317342e9846f0a8e197c330807b031a1efc0798019054a17fc2ec81b904ce16a430781cb1052185c16788110172034403f8188817311bc2a386610cbe174c01f83b907ea2044072847d227602e4128883c837311bc133807b02ae35c408e83b90fb506c6237807b031a1efc0938405092e1dd20d2c953113a24ca0d1c58b1f99) (ReplayFast.packedGroup 6 0x26143cb8ef318f21b8428f807680a33b8c00140438086000c02880db0eb202d4152808d0bfe2f4a028c003015611bc1528043011a00bc0288143094a05e400d80af01661f7403083ff024e16247ec83b90c5e0b7c2a280e480c3129400d804300a200bc0a1808d000602ac23780af00c202ca05ac08d00a2129401782a505b2072489a81170d9e1b0c7a0818881670a942ff8afd16f62df420f8188815f00bc00d80af16d601860bc80611aaa05d2057c00308de151c017817900360a941ff81270b1200ec7ec866107720b7c73b811b16d644ec0b740ab894a00bc0288143056638dc5b5409996ee2dec12a8ab8811b00bc05580430c5e273c0288143094a05e400d808d036e2daa046c0ab0006010c31780af074613fc25282a5011a1f840ee83c708da099c7be83a1005e05e407281270a8a0262046c02f0156000c021862f139e11b40288143094a05e400d80db0fb202cc046812702e2017c1328dcb230102ce0178179003622b45b540af800611b41cc40ab8006010c10a846d005e129405980b5015602bc2d78094816b02cc00180db03ed02ce055802f094a010c10a83cd00a2050c0bc8175110a2daa057c17902ea41e466d40ab8006010c10a846d094a00bc0bc801b01561f74699817501aa45345df40ab800611b40178051028602ac09380d516ce2da42248b228157000c23680999b963a52046c00308da00bc06880db024e372c17582e908920afa021c02f040a1294046809901562f4c06582a9005e05e415285ff03ba010c7b180af0fd2076c67780d506460c9c0958231052d02ae00185e905b202bc3f0404380060a942ff81dd08da02bc0ed80428133008404c802f00062344791868f03820b62046c2a9007200bc02880ab016602344ac83171291023601c802f02aa050c28c800322a640fc1b0835d0d8a023439980fd15160b9c52c40b3a26a1b3c18c83150d8625147c289c0815700bc10282a9005e01440a18519019600bc01c80ab011a0c5c4ef40ab86c225c45078020813300e4544408d805e00e4152800312b227c451e834105ce032c5138a351a5618fc76640518132014400d82a91315014618c802e808732a41e38126805f030c001802f08da0a9458e854704561a3c0218237016a02cc02880ab011a034404f82a9059e06340c7880101f61ae4030805f024e19847ea9123052e181406c8ef30f361b0c05c88c5055a00e44b840d9807228a454840b9868a064a055c0b5015602ce001846d045613fc06d807b00e602ca05ac2a510a5014602880ab800611b40728bcd01921cf2028c01b000611b42a3868f163a13fc6ba808d0156027c0288099067226c40c780fb127e26dc0c986c10cbe1e5c1ba810a8133006c01c89a680a3027c00d800308da0a940938099045613fc6ba8051131502667688ebd0d710146093875d040e0b3c1064043800600bc27f846d1aea010c03d81ed00a21fa4057811107ea1e52028c04300f6000c23684ff1aea01441d18003008601ec27f846d1aea07b40c6860d031d01461ff8ebd1e65010e15480510086000c236822b09fe16b45e6818d031e02644008375007e10ea04cc00308da13fc6ba8009040600e4045c9dd0116297a021c00308da151c00d80d501b601cc03582630cb2197c3308375008615c41694051800613fc2368d750012080c01c82a500a201e406a80db193e01cc3c682630cb22bfc29381cd13ba022e184802080a3000c27f846d1aea049c71b818c805f000c087802f055201440458099016a11bc07080d91b12080c05c82d9023a33b408a411d823e1e1c0ae41159d0636a471b8cac8173002c1e4811f007e061205ac003045602640458039054a0d4c1b580b50172035406280c90f5a0bf205cc36b01ca20840ef8afe816b000c15280d101b644ec17e8127031a06142b88d5b097e06447dd40998116000c01c82a51c7602642a380b501b6197c6c49095031a0d4c10182f32062277205ac09901160dac001822b0a8e197c67e9095122e02e40728d89030a02d41fa803f1e6502e606a81f0816b0a9400185470bfe0dac32f891701ca36240c2874b07ea080c09281648133022c0018039054a11bc07080d90b5a0dac1738d99031a425414b835305e5022e00182a50356022c04c80b51c721d3c08a8325023a17fc16b83f51b12039423783ef01720b6444a831305a902d604587308133022c00181ab013211bc04a81270e62055c072874f097a04744394099800614043d28095023e037c06c8ced1c720c941918327052e366c6d480150a4205f4690408b8006035406d80e100e601ac71c811504560094193808a80a300bc087805100d6038406d80d50006099c115882115fe1ae405a4051821e00bc0018237055206340c28c8b027a057c0ad815102461ae409d80990eba000c2a3868f024603ec15281270bfe014416480b88133061407d813d054a000c23780df1c6e17fc14780b902ee026209dc003031a057c645813b08de443c71b811f0b5a0aea09dc1850246322c09d812706d6342c45885ac827706340ad81850246057c64582a5029a3ccc09d83b8829b0a940a641778d1e01420b2c2d90171057662f8c4b04ae2bba0a6c3c9029a06ba09dc55719b612f40d7412d959e2eec11e8bc6805f0aa401740b99a460122028c01b054a0a6416c81cf03920ce41ac837b0e06)) (q (ReplayFast.packedGroup 6 0x22e5d98bbf045e2f2203cc00d025e06840ab802302ea05dc27080270116068c03c807b033e1a3c330809f02b6316204fc07903ca01ac03d83c90162027c0fd878d01421be410140a1804e0b144b889a7141a2a4454684fb113a059c12e8c2a811701e400681e5025e01ac03d815700460f240bb84e100e6009c0458191197202842db82ed018e33047178d3901aa077c3ec83b7223608e2063c02700f200340f2815700d602842db82ed00f6008c1e480b1048e268c15540a182ae05dc65c812f00f200340f2807b00e6009c07c80b1014232640f580c681f3055c0bb8cb9025e0034035807b00460f242708073198203544b483b703bd03561da81b2818f056c56e400d804e04bc07480c50019022e6308c5904a23132006c02703462bfc0ab802309b2137c03d807300f201ac06381db0a4e15c424e862f001a022a063caff004e04bc07480bb02ae008c0ba817709be01e403d807300d6081410a80c70d7203e40fb813d02a2062406a8a73061a279a06ac113135e09bc20480d48227044c5d9421587922a340ad8167188904be035807b02ae008c1e484e109be02f406b80dd025e208410282aa825f01e40ab816500f6035c0138003025e176c2d88290825f161c097866681672a240898188800702cc00142139e9e000a105c2f9000508161608002805f00bc00140ff81fe000a019c033000507ee167800283ef0a5400141f18546000a0f6cdc10005079e58e8002830f061c00141e199a2000a0efc66b0005077623b800283b7098c001406380c6000a083c1070005006600c800283b32c3400141d783ee000a0e6c22b000504a60948002821b043400141c99d76000a05fc0bf000507067828002836f1e9400141b19d46000a004c009000506be7468002835b0e6400141ab903a000a0d3cc710005069671c800283471d84001419f8efe000a0cdcd770005064e2a480028323353c001417d89fa000a0bbc523000505d6292800282e71a64001416f8a7e000a0b2c53b0005057e280800282b709bc0c441578006055c75d807900f6009c5df815b1ab62f2415a822f1765056e01380d701ba056c1fb8db91a0e09848af82711375056e0018b2f177e0aac059845317a9055e6cb80031d7601ec035802702ae151c6ad85410d1e0ad41574157804e035c420400d800601ec03980091d76098c753800c82ab055c28e815482af000c7678377004e056c16686c102ae31e434390190d46424c539415b834e03ec0acc00302f2357c0c281b70fba11fc14a41578d8231e489a8aae82ab000c1ac852101fe03ec16686c118f206b409e83cb11f10536001846d08de047c724818480bb0174075413f897a1d74148413b88923a1206dc5af19da0b8c14840c9804e032414840d3800613fc2d581d68193197c013888d06d6178c7e240ab800611b401380ed07f207da053c4c10005028e0018e9b141a11b40c4846f004e028c06b80c901a603143a78e390ada17c42ff8323064e1e9415880488147000c74d8a0d08da06242378027014603743a78e39006217c42ff8323064e0a4c05587a5076a3b3c65c40a380063a6c506846d031211bc01380e3014e028c3d28e0f1ab20ed47678cb90be20a44676815c8147000c0138e9b141a1404236818908de3b5c06d8ced03b20a4467780a281b7000c74d8a0d031217c406d409b8136078202bc0571b85047e200811e82573a6c001412581ca2b1a091c5b50233046467d411d81f605ca08cc02700ae09a2029c05301c5007e00f81191705007e112801e8233082c10f8ad8822b297440c809482230a2c074410b8dee00ee013803500750416067826c81fb08ec120803d1e0d03960bf8b6a81c3163c4e140df9a460ed417a849481b717fc024403b807603b2034c06915762b2410e8abe81b3091c41a828c81ab059c7b0409991f20262068c2df11ae061204dc1e7013502ce2d585db1b321dfc0978118815702cc06883fb0b56011c43d80dd01ae009c6178261015503461fd85ab046622342ed8cb905ce000a05ec46d000502ce43d8273016502e62cf82130b9102d601380ec816730f462f8235189502be1918e7a815730f46008c4b169a3ee460d408d958e2ecc11e8bbe80ef3104627823d15e5016e61c8aeb047a3112021c2f1184900be017801b136100be2808e4d1442124455780271c822a34017821503121a8c50283bf066100be010802f1c820c54546402f846e24b4010802f03563e445398307151900be4968aa509e608dc01086210a023934510833b0922009c3b086a30ce21e4438d801909e600240c485f102260a0a013c05b005e0c6401380430552279a030c319061e273202dc04300722a34013c00300b6009c2808688804f009c01c805b0d1e0144544801b134e03c454883610a3e00bc0018971020a1f248a98a5f027a07ec344405b81e200e40138a91054a283400d89a70006148475d8189081213dc76a84a70f11009e0018521005e009c58680df0eb20812013c02701e200bc34989b2804f0ce400d80f100060a64030802709fa01dc02d8fd280ef26dc0ac904a804f018419c802f003603c414c8027135e1f444db40279fa61c0c3828c790f2e1b0c82288c31556147c37090731d8e3bcc27d824d1eca04fc01380bc80c30ce400d80f10006148414c893f130a3f4c38187051f1e11cc23d897b01e2) (ReplayFast.packedGroup 6 0x5426f86bf000a005e33081a0802b004400581c91b71004e00580110046004c0e488ba802700140cd400b800a009c0758011000a00ec05a80130016049c6db810b005a0684013866102021afc06180850131004e0be81991c310046002802700220684016801300b603ac05a80a10016008c0cc865f098e02140c24013800a022c6cb8011800a0962007c0050341003602a8dba80170014013802900460912002c00b000a02f4139800d006a22ec1da80cb19710036007800500220034139815d017a01ec013800b0226030c6838271048601a416a400f801602f413980128017003c01e8273000a000c2ea85ab021a32ec195800d001601ec013808d01ae011c004836904e2030c13081f4801f0044002400d817a17fc13980bd000a22fc6778373004e3d346c5858f007a33b406c400b807202f40c4800504e6002c54681670022003403d803d0b56003c67782c6801f000c2ea810c80170014008800d00f609cc013800f002e002c01e800300da0fd4071400f817a062401c801b001a0014008800f151213c413980b30812269c28e8605007a03c40318f4d15220d848ad80230d1e024473a867e802301ec1398122801f01440d3865f0079003600280bd04e6003400788071a46155c65c805100221a040d3400f84e602f4002800d001e004c0618d07007201ec013803301c601a4144823f13b9004e6dc85890025003e03d80bd04e6009c00480e31c4e044c00181d11da1003605e82731a0e00e400d89a70a3a117405e8189081200143028273151a059c22a87250dae01ec013827d16062e8c5c28fa10dba096c52f8bc1141a05240014005817a00e40218005001a004401882731a0e003c347807b004e01140288a8d02ce00546124045817a09cc0138139117610c415e815c808700140068011006202f4139800f0d1e00e403d8027008601440788139117610c417d815c8087341c021813908620b82021c0cb05661a8a00acbf918921b7458a400f800a00c400680110226030c05e82731a0e01ec0138043006a01a40078015029a098200ac039004e28344dd823f03f207d2007c035002a003c05e82731a0e0534035404380f6009c01880bd04e6341c3c3827104c2011401380bd04e600c4683807b0f0e09c413083b3000a003400880150226030c02181a506520c8c41d40438072283405e818904e605544ab40158226030c05e827300f6002c1d9801508f6124c0ac800b002e009c42f80cd00a5005613980bd00160ecc0be8015076a164c24e8bdb02ca037a018c00d0022001401e401180f609cc08c400d802216ec1398ced017a155c002800d006200f41d88807076a069c01a80d4807b09cc155403184e600446768005017a16ec2ab803107620aaa018c27319da02f400681a7006205f40ba80bd04e6035c0da80f9030e003c1da88168063004c08f4011817a22fc002807b04e6009c01880d70022341c11f8271041a09844dd4031804e0a42002c0050b62009c01880d7052100c600280bd0aae09cc00982730b5e0232002c1c10009004e4038184800b009c13980310baa001406d801b017a004c0a4803d011a201c084403d817a09cc01e401380f6009c13980130062175400280e3018a036c021801b007202f4024810f0abe3b443fb86b901e603f40738353050a07e4011848102a501262ea8179011a0ec440383b5013a03fc3ee4005804e035c0024043804e09ac032403d9da207440464031804e09cc06d85db0b1200f4013829104e6176c2c3807b12ce162c2c480bd014a038c02a807b04e6009c00480810062098424f88b9143d00f613980d70119004e013827301b600e405e807b1522025c06b8013014a176c2c48967057a0122009c0270baa004c3f6824f09c9004e2ea8207007209cc0518097018a035c05d801b134e0d8405e81890812223c01380db08ba297c0498d07002600f454681070086021c03b8a89053e1824303861f0c36155201ec51d02ce33cc0d440139a0e198432e8063030a021c0968a8d007a19e40b3814b00262de2049c03912e2269c28e80bd013e024c087409f8072297c4b880bd031210244d3851d00f61174013814103862eb48a98a0d023a008204bc03904e6028c4b8802701b601ec1488d15012e08cc0714097807209cc05e818900f6009c0528271141a025c0a785f1163e114c57c4087989a027c61f407b810e01ec06e8273011a16040c681250185021e03d80dd002309cc008407b84e602f404380dd00f6383c5e84087886615640438e1909ae008c028847b0425044e05e8273001903e67198f5f00620db40b0848a81ab1f7404e40c7825617fa008cac717a200445d9407b958e095c5df405b80b601ec573822f15d102860138dab0e9603aa04fc23d15e101ee02d825504be30da031c65d0cc2018a03cc65f0991010612080410485012e02585a280e72574616403f807e10d2035c027084d00360048027023e341c121800d0012047c6838185031a348c40383031c92322c2ab815d00d60b5443a8d4b03c501ae004818d030a03cc0138271015e07f443f8caf0406078c431400d8012047c0db8121031d0026035807b02ae137c01183c9025e00340048073036606dc09081f080e701ac006807b001204bc0ab8023079201cc6db808a801b01ec03c800d03ca04bc035815700460f242e18b4b1889))) (q (q (ReplayFast.packedGroup 6 0x9c00d80fb007e04d464c800703060d340998cff0cbe00548918f5303122e9400c822705ee27bc4c5834503a9005e2fc80bf0bf5004e00b80670025007e013800501d603b40428003003e001401380eb01da016404280031e6610dc0c2401f828a061200bc00b01ca030a000c025002e03940008ac6802f0004009c033004900060218003000a011420a802100260fe41f980010f8e3bfc225803c80270084001804300520fb40dd8043165e01040218021000600a41f688b5000a004c01b8045082a002c06181ab00fa112405c8b99002e1e3452e8e151c46343200bc21d003e0c544ee4013800600a41f68021008a10540058005004e010c074815f02fa3854009801718e6022200bc00b0086000c010802907da004c022841502fa005a009c17d02be04d40098b2108922d62014c021008a000c00283fd006a00dc0148bdd08362ed201ac043004e1d7402b82908053001400183fd00420114021806f00fa01045e9817d02be10540058003018606ac20d8035165602e45cb85bd1c4200a415e40458042000c0138005008603a403e8041039a06240cb8199028a077c05881fb0e520fe4105878d0ed209745ee857b21462f0a021c005019e06bc0c48005003a000c067807500fa009c03f83ed0042010c2238045197220fc0c9827104c2082a022cbe3083e2c2a021cbc3083e2c0a020c027174900f620d8b32806b002c00281350026023a019c005004e03ac0c580ec806305cc00740258016030a010c0051791007e2bf825d053a1bb40de401997962ed420e8b06802b000c03e85d9000a009c04a8041024d00360018015003e067400c83a7024e20f42068031004206740cc8023001a413402f8bcd004900860188015003e000c0ce8019040e049c2c485cd0042379400580c302d2009c01a9133006605b201ac181044a086c569403384360b0a018c015003e000c0ce8019040e049c2c485cd004237948184021816200c200ac0270006051401e8033040e00140e68015179a227c1d28035003e0024021843701d20b44010803b050a16fa021c207000a066421f80cf016237945d3878c807b002447a80150016030c103800500660e9400d8039003e00247118cd70b76072c56e889b17aa26640cc820b053605ac2238b76802b2f3444f8033074a007c0cc803d002a010c1038033179a227c1b5803b0332007c1d28005007a002469c828904361e32021c033179a227c103800500de16dc0048d391bca00ec0588110807b008c2418f3f096e029a00acbcd113e00cc005801b040e002400a817106d6266401dca5d1fc6379200ac207000a2f3444f8033006a002400a80cf05120a2c0d78d3914ba0ae40e340158066007c01d81f3074a081c0048005007a0a1c0218de5016200c42cc8073008a005413a84490e221ba40234045808a309a023c2ef037e2cf2022c217181900f6019801f040e00140378bcd113e002401e828d048e3794021cb830b1a26ac2248209041e303201ed0ad0b6d00ee01983a50cea081c0028009033216cc0e58cef081a10fc0588de5133100ce00f8009000a0ff40014009800a00241fc800280130024019803b052222342d8836b026d00ee06781e109c20722004c585001100ce33a80d2805f091c65e829106460412006c0790019007e001801f005e009c16581951a71007e001802f004e007c0ca82ca803f365c00f40318332072c4268814805f081c001802f033a06642d783eb0b16072c20685391ea60782017c003033a081c01781cd03f500be0138003033a081c0588147109a16f411481cd033a07ec1f680be8043072c44d81e880330ffc02d40179c2a034200ac04f009a2dca005c0270032000a004c1cd03bd000600280c100120004005801b039d002e0048d8517a5000600281a10002176409481ab0012002c0878d850c0a197c00b8021002a00a618c82d4802b00544c89003027a13240bf8d9715dd005600a8aaf226a1b3c18c8c7b0d76254a010c0050c0a0764011802f0286400c0e98bd2802f0af45e94015a00604f40a180611bfe1d52005c001004e0062004c009002e04ac0008005004e02d407580a905160fd400c8fe30401002600b8f4d00021764002802700ea003c347865f0cc20054016800107e60024087812b0356029c008801b00020fcc2ec800900de043c09581ab001632647198e950042018428e89a4804301840104017800200140be802900620fe400b8498806300040028f4d005200c41ff83ab03561764013800f0cbe19840ee80190066046c0028027015900ce0ee817d0256009c52e8d79026202bc07a82ff013500c60be80010252176400280270b560fac6e4849903da04543d08661015e092c00682a0805300140164021934a2a1c4b787c914b500561388df72131002e16f800b1c620ae42b340138206030a008c021062a06e2006c02302dd002e16e82df069a38c2001c00b002636b45df8001000a2f441288bc8800300440058db90332020c00280290b5606c46778cbb0ee2033c0058029002236e40028199036232ec00a800302d2004c7198dab004e427c8078e950052002c0088db9002a0c0c0018005033206c465d801302d238cc013909f201e002401a800d0b56011c3c68cef03fe081c5ec8ba50002097408b40298016004c6d5800517aa2f242238bbe802b004400580831b72) (ReplayFast.packedGroup 4 0x440138210802338840084013803a00640038013000a009c0758ac515962b245a38d24803b001c00080030bbe009400e807d00521d7c2e881e71c8d007600380250042181400c8001003600c43af8bc1001e1a3c677800d131604ec4f74019800a007400580010b82007c01480190006003c06186050d1e01f4003801b19de00344f3898b054e27ba014c005024d0066020801f000e000400d8003001601f403a8029019e0fd400c8bd500562c0c36e8b8522023a5c01d8253056e0a140b88b9900962d9a015c447004100a600f80210b8601c200cc01f0b8200840678019088e2ee40158b0a803f001c012801e8047428c0114025800a009c02b805c803f004c0018b19000e1d74013829103de2f6409f85990082004c00080030046089c55e8ac10af2171c3b28c83003e071455b4023800e1d740138291027e000406781d7117d00665818bc100562eba006c563001a22fa003c0010006051400380f121b1001e0018001000e007c03e8145117e01bc00285ff00ea05ec0b1902101ee002c01181d9033634cc0708039048e0684087802d004e2154148802f0646033c74b8845014e0fcc0c48ba50032089c17289dc800f000c0a2800b021e357c001800503360684000803710ba196c31981450bfe00e4123868f09ce002c087802303b2)) (q (ReplayFast.packedGroup 2 0x60018013001e1a3c0378015003a001c01380010036002c00283f907e6030c32f8009001a033c05580c701de22fc33085ff035a004411181711d2a279a006c00f004e0a4406480b71119002600a80030026003c00085850016030c00281cd07f21a3c0378027001a06ac3308017035a15a400485ff0256) (ReplayFast.packedGroup 0 0x5003200740008bcb17be000c2238bc08007004c00e80070045))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27747 : (runProg 6 (evenMask 217) (s27747,get4 s27747 0) p27747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h72 h80 h87 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s27747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4240 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z979 87),Z5448,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1868 u108 108),(R (R Z7547 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2785 u126 126)⟩,⟨⟨Z191,(R (R Z4500 u56 56) u120 120),Z191,Z191⟩,⟨(R u87 Z1184 87),Z5719,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 Z2121 109),Z3242⟩,⟨⟨Z466,(R (R Z4948 u56 56) u120 120),Z466,Z466⟩,⟨(R Z1410 u92 92),(R (R Z6934 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2359 109),Z3613⟩,⟨⟨(R u28 Z579 28),Z5182,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1654 u92 92),(R (R Z7398 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u49 Z2531 49),Z3857⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4298 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1004 28),(R (R Z5495 u56 56) u120 120),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1943,Z7618,Z1943,Z1943⟩,(R u62 Z2965 62)⟩,⟨⟨Z281,Z4572,Z281,Z281⟩,⟨(R u87 Z1228 87),(R (R Z5807 u56 56) u120 120),(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2187,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z498,(R (R Z5017 u56 56) u120 120),Z498,Z498⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7038 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u109 Z2409 109),Z3682⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5259,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1737,(R (R Z7422 u16 16) u80 80),Z1737,Z1737⟩,(R u49 Z2586 49),Z4050⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4353 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u92 92),Z5618,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1975,(R (R Z7751 u44 44) u108 108),Z1975,Z1975⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4656,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1304,(R (R Z6783 u16 16) u80 80),Z1304,Z1304⟩,Z2235,Z3451⟩,⟨⟨Z518,Z5072,Z518,Z518⟩,⟨(R u29 Z1508 29),(R (R Z7111 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2483 u80 80) u108 108),Z3722⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5345,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1783 39),(R (R Z7455 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2628,Z4126⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4451,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5662,Z1114,Z1114⟩,⟨(R u39 Z2032 39),(R (R Z7819 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u72 Z398 72),(R (R Z4720 u56 56) u120 120),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1358,Z6817,Z1358,Z1358⟩,(R u109 Z2319 109),Z3498⟩,⟨⟨Z550,Z5126,Z550,Z550⟩,⟨(R u29 Z1569 29),(R (R Z7201 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2511 113),Z3773⟩,⟨⟨Z927,(R (R Z5378 u56 56) u120 120),Z927,Z927⟩,⟨Z1831,(R (R Z7478 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2713 113),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4261,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z5457,Z990,Z990⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7551 u44 44) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u39 Z2804 39)⟩,⟨⟨(R u65 Z233 65),Z4527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1193 87),(R (R Z5734 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2156,(R Z3260 u125 125)⟩,⟨⟨Z476,Z4960,Z476,Z476⟩,⟨(R u28 Z1415 28),(R (R Z6941 u16 16) u80 80),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R Z2381 u126 126),Z3619⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5199,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2551 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1009 28),Z5589,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1948,Z7655,Z1948,Z1948⟩,Z2982⟩,⟨⟨(R u72 Z285 72),Z4595,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z5843 u56 56) u120 120),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,Z2204,Z3327⟩,⟨⟨Z502,Z5028,Z502,Z502⟩,⟨(R u93 Z1489 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2421 109),Z3694⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5273 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1752,(R (R Z7429 u16 16) u80 80),Z1752,Z1752⟩,(R u49 Z2591 49),Z4074⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4368,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1984 39),(R (R Z7776 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z4660 u56 56) u120 120),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u28 Z1322 28),(R (R Z6787 u16 16) u80 80),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R Z2239 u108 108),Z3456⟩,⟨⟨Z525,Z5077,Z525,Z525⟩,⟨(R u93 Z1528 93),(R (R Z7138 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2487 u80 80) u108 108),Z3738⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5351,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2653 u56 56) u60 60),Z4140⟩⟩,⟨⟨⟨Z161,(R (R Z4455 u56 56) u120 120),Z161,Z161⟩,⟨Z1139,(R (R Z5676 u56 56) u120 120),Z1139,Z1139⟩,Z2067,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4909,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u28 Z1369 28),(R (R Z6849 u44 44) u108 108),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u45 Z2330 45),Z3506⟩,⟨⟨Z557,(R (R Z5134 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1583 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨Z932,Z5407,Z932,Z932⟩,⟨Z1845,(R (R Z7482 u16 16) u80 80),Z1845,Z1845⟩,Z2734,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z994 28),Z5466,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 Z1917 109),(R (R Z7571 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z256,(R (R Z4538 u56 56) u120 120),Z256,Z256⟩,⟨(R u87 Z1197 87),(R (R Z5749 u56 56) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2161,(R u62 Z3267 62)⟩,⟨⟨Z486,Z4980,Z486,Z486⟩,⟨(R u28 Z1421 28),Z6973,(R u28 Z1421 28),(R u28 Z1421 28)⟩,(R u45 Z2385 45),Z3651⟩,⟨⟨Z671,Z5236,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7408 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2555 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1021,Z5597,Z1021,Z1021⟩,⟨Z1962,(R (R Z7670 u44 44) u108 108),Z1962,Z1962⟩,(R Z2997 u126 126)⟩,⟨⟨(R u72 Z289 72),Z4603,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1244 72),(R (R Z5865 u56 56) u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R Z2211 u44 44),Z3337⟩,⟨⟨Z506,(R (R Z5053 u56 56) u120 120),Z506,Z506⟩,⟨Z1500,(R (R Z7076 u16 16) u80 80),Z1500,Z1500⟩,(R (R Z2457 u16 16) u44 44),Z3708⟩,⟨⟨(R Z750 u13 13),(R (R Z5299 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1759,(R (R Z7445 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2605 113),Z4087⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4426,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1993 39),(R (R Z7781 u44 44) u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u72 Z382 72),(R (R Z4680 u56 56) u120 120),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1343,Z6793,Z1343,Z1343⟩,(R u45 Z2299 45),Z3463⟩,⟨⟨Z541,(R (R Z5084 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1534 93),(R (R Z7157 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2497 49),Z3758⟩,⟨⟨Z906,(R (R Z5359 u56 56) u120 120),Z906,Z906⟩,⟨Z1818,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1818,Z1818⟩,Z2664,Z4155⟩⟩,⟨⟨⟨Z175,Z4476,Z175,Z175⟩,⟨Z1144,Z5692,Z1144,Z1144⟩,(R (R Z2077 u103 103) u120 120),(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u1 Z420 1),(R (R Z4917 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1386,(R (R Z6865 u44 44) u108 108),Z1386,Z1386⟩,(R u45 Z2334 45),Z3551⟩,⟨⟨Z561,(R (R Z5144 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z7313 u44 44) u108 108),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,(R u113 Z2519 113),Z3842⟩,⟨⟨(R Z957 u23 23),Z5432,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1851,Z7500,Z1851,Z1851⟩,(R u62 Z2754 62),Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4286,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5475,Z999,Z999⟩,⟨Z1934,(R (R Z7612 u44 44) u108 108),Z1934,Z1934⟩,Z2946⟩,⟨⟨(R Z270 u8 8),Z4556,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1201,(R (R Z5779 u56 56) u120 120),Z1201,Z1201⟩,(R Z2183 u108 108),(R u124 Z3296 124)⟩,⟨⟨Z492,Z4993,Z492,Z492⟩,⟨(R u28 Z1430 28),(R (R Z7009 u44 44) u108 108),(R u28 Z1430 28),(R u28 Z1430 28)⟩,(R u45 Z2395 45),Z3674⟩,⟨⟨(R Z696 u13 13),Z5246,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7414 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2575,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,Z5603,Z1034,Z1034⟩,⟨Z1971,(R (R Z7741 u44 44) u108 108),Z1971,Z1971⟩,(R Z3021 u60 60)⟩,⟨⟨Z298,Z4619,Z298,Z298⟩,⟨(R u93 Z1286 93),(R (R Z6772 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2229,Z3385⟩,⟨⟨Z510,Z5061,Z510,Z510⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7083,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R Z2461 u16 16) u44 44),Z3716⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5320,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1763,(R (R Z7449 u16 16) u80 80),Z1763,Z1763⟩,(R u113 Z2615 113),(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4435,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z5656,Z1105,Z1105⟩,⟨(R u39 Z2001 39),(R (R Z7799 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3051⟩,⟨⟨(R u72 Z389 72),(R (R Z4696 u56 56) u120 120),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1354 u92 92),Z6806,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2313 109),Z3488⟩,⟨⟨Z545,Z5116,Z545,Z545⟩,⟨(R u29 Z1556 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨Z922,Z5367,Z922,Z922⟩,⟨Z1824,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1824,Z1824⟩,(R u124 Z2674 124),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4495,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u87 Z1175 87),(R (R Z5704 u56 56) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2107,Z3216⟩,⟨⟨(R Z455 u77 77),Z4939,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1406,Z6896,Z1406,Z1406⟩,(R u45 Z2338 45),Z3582⟩,⟨⟨Z565,Z5172,Z565,Z565⟩,⟨(R u28 Z1624 28),Z7368,(R u28 Z1624 28),(R u28 Z1624 28)⟩,(R u49 Z2525 49),Z3852⟩,⟨⟨(R u87 Z967 87),Z5443,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1860,(R (R Z7532 u44 44) u108 108),Z1860,Z1860⟩,(R (R Z2781 u120 120) u126 126),Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4250,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z980 87),(R (R Z5450 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1869 u108 108),(R (R Z7548 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),Z4511,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1187 87),(R (R Z5721 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 Z2122 109),Z3245⟩,⟨⟨Z471,Z4951,Z471,Z471⟩,⟨(R Z1411 u92 92),(R (R Z6937 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2360 109),Z3614⟩,⟨⟨Z593,(R (R Z5183 u56 56) u120 120),Z593,Z593⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7399 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u49 Z2532 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4300 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R Z5499 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1945,(R (R Z7645 u44 44) u108 108),Z1945,Z1945⟩,(R Z2970 u60 60)⟩,⟨⟨Z282,(R (R Z4575 u56 56) u120 120),Z282,Z282⟩,⟨(R u87 Z1229 87),(R (R Z5813 u56 56) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R Z2188 u108 108),Z3317⟩,⟨⟨Z499,Z5022,Z499,Z499⟩,⟨(R u93 Z1484 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2411 109),Z3684⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5261,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1749,(R (R Z7425 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2588 49),Z4058⟩⟩,⟨⟨⟨Z87,(R (R Z4354 u56 56) u120 120),Z87,Z87⟩,⟨(R Z1041 u92 92),Z5619,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1976,(R (R Z7753 u44 44) u108 108),Z1976,Z1976⟩,(R u124 Z3028 124)⟩,⟨⟨(R u72 Z328 72),(R (R Z4657 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1307,(R (R Z6784 u16 16) u80 80),Z1307,Z1307⟩,(R Z2236 u108 108),Z3452⟩,⟨⟨Z519,Z5073,Z519,Z519⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7112,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R (R Z2484 u80 80) u108 108),Z3733⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5346,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R (R Z7456 u16 16) u80 80),Z1789,Z1789⟩,(R (R Z2650 u56 56) u60 60),Z4128⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4452,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R (R Z5668 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u39 Z2035 39),(R (R Z7824 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4904,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1359 u92 92),(R (R Z6822 u44 44) u108 108),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2322 109),Z3500⟩,⟨⟨Z554,Z5127,Z554,Z554⟩,⟨(R u93 Z1580 93),(R (R Z7208 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨Z929,(R (R Z5386 u56 56) u120 120),Z929,Z929⟩,⟨Z1834,(R (R Z7479 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2714 113),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z991 28),Z5458,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z7552,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z244 u77 77),Z4535,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u87 Z1194 87),Z5737,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R Z2157 u44 44),(R Z3261 u125 125)⟩,⟨⟨Z477,(R (R Z4962 u56 56) u120 120),Z477,Z477⟩,⟨(R u28 Z1416 28),(R (R Z6942 u16 16) u80 80),(R u28 Z1416 28),(R u28 Z1416 28)⟩,Z2382,Z3620⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5204 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7405 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2552 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,Z5591,Z1016,Z1016⟩,⟨Z1949,Z7656,Z1949,Z1949⟩,(R u124 Z2986 124)⟩,⟨⟨(R u72 Z286 72),Z4596,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z5849 u56 56) u120 120),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,Z2205,Z3331⟩,⟨⟨Z503,(R (R Z5038 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1490 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2424 109),Z3703⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5278,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1753,(R (R Z7431 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2602 113),Z4077⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4422,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z5637,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1987 39),(R (R Z7777 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4671,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u28 Z1323 28),(R (R Z6789 u16 16) u80 80),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R Z2240 u108 108),Z3458⟩,⟨⟨Z531,Z5081,Z531,Z531⟩,⟨(R u93 Z1529 93),(R (R Z7145 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2490 49),Z3739⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5352,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z7462 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2654 u56 56) u60 60),Z4142⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4456 u56 56) u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1140,Z5679,Z1140,Z1140⟩,(R u72 Z2069 72),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4910,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u28 Z1370 28),(R (R Z6856 u44 44) u108 108),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u45 Z2331 45),Z3545⟩,⟨⟨Z558,Z5137,Z558,Z558⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R u113 Z2516 113),Z3810⟩,⟨⟨Z933,(R (R Z5408 u56 56) u120 120),Z933,Z933⟩,⟨Z1847,(R (R Z7485 u16 16) u80 80),Z1847,Z1847⟩,(R u62 Z2742 62),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4268,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z5467,Z996,Z996⟩,⟨(R Z1920 u103 103),Z7572,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2907 49)⟩,⟨⟨Z264,(R (R Z4539 u56 56) u120 120),Z264,Z264⟩,⟨(R u87 Z1198 87),(R (R Z5757 u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2171,(R u62 Z3268 62)⟩,⟨⟨Z488,Z4985,Z488,Z488⟩,⟨(R u28 Z1424 28),(R (R Z6994 u44 44) u108 108),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u45 Z2386 45),Z3654⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5238,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7410 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2556 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5599,Z1025,Z1025⟩,⟨Z1963,(R (R Z7671 u44 44) u108 108),Z1963,Z1963⟩,Z2999⟩,⟨⟨Z290,(R (R Z4606 u56 56) u120 120),Z290,Z290⟩,⟨(R u29 Z1255 29),Z6718,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2212 u44 44),Z3339⟩,⟨⟨Z507,Z5057,Z507,Z507⟩,⟨(R u29 Z1501 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2458 u16 16) u44 44),Z3710⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5302,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1760,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1760,Z1760⟩,(R u113 Z2612 113),Z4094⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4427,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z5649 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u39 Z1996 39),Z7790,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3038⟩,⟨⟨(R u72 Z383 72),Z4691,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1350,(R (R Z6799 u44 44) u108 108),Z1350,Z1350⟩,(R u45 Z2302 45),Z3464⟩,⟨⟨Z542,Z5087,Z542,Z542⟩,⟨(R Z1552 u126 126),(R (R Z7188 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2502 49),Z3759⟩,⟨⟨Z907,Z5362,Z907,Z907⟩,⟨Z1819,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1819,Z1819⟩,(R u124 Z2668 124),Z4162⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4479,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1145,(R (R Z5694 u56 56) u120 120),Z1145,Z1145⟩,Z2083,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u65 Z434 65),Z4920,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z6866 u44 44) u108 108),Z1400,Z1400⟩,(R u62 (R u45 Z2335 45) 62),Z3555⟩,⟨⟨Z562,Z5147,Z562,Z562⟩,⟨(R u93 (R u87 Z1594 87) 93),Z7320,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R u113 Z2521 113),Z3843⟩,⟨⟨(R Z959 u23 23),Z5434,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1854,Z7503,Z1854,Z1854⟩,(R Z2757 u56 56),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4288,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1000 28),(R (R Z5477 u56 56) u120 120),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1936,(R (R Z7613 u44 44) u108 108),Z1936,Z1936⟩,(R u62 Z2952 62)⟩,⟨⟨(R u72 Z275 72),Z4562,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1212,(R (R Z5785 u56 56) u120 120),Z1212,Z1212⟩,(R Z2184 u108 108),(R u124 Z3297 124)⟩,⟨⟨Z495,(R (R Z4998 u56 56) u120 120),Z495,Z495⟩,⟨(R (R u28 Z1437 28) u60 60),(R (R Z7017 u44 44) u108 108),(R (R u28 Z1437 28) u60 60),(R (R u28 Z1437 28) u60 60)⟩,(R u45 (R u39 Z2396 39) 45),Z3675⟩,⟨⟨Z714,Z5249,Z714,Z714⟩,⟨Z1712,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1712,Z1712⟩,(R u49 Z2577 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1036 u92 92),(R (R Z5604 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1972,(R (R Z7748 u44 44) u108 108),Z1972,Z1972⟩,(R Z3022 u60 60)⟩,⟨⟨Z300,Z4620,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2230,Z3417⟩,⟨⟨Z511,Z5062,Z511,Z511⟩,⟨(R u29 Z1505 29),(R (R Z7088 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2469,Z3718⟩,⟨⟨(R Z776 u77 77),(R (R Z5323 u56 56) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1765,(R (R Z7452 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2616 113),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4442,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z5657,Z1107,Z1107⟩,⟨(R u39 Z2003 39),(R (R Z7801 u44 44) u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u72 Z391 72),Z4706,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1355 u92 92),(R (R Z6811 u44 44) u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2314 109),Z3489⟩,⟨⟨Z546,Z5120,Z546,Z546⟩,⟨(R u29 Z1557 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2508 113),Z3764⟩,⟨⟨Z924,Z5368,Z924,Z924⟩,⟨Z1825,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z1825,Z1825⟩,(R Z2677 u120 120),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4496,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1179 87),Z5708,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 Z2110 109),(R Z3232 u61 61)⟩,⟨⟨Z459,Z4940,Z459,Z459⟩,⟨(R Z1407 u92 92),(R (R Z6902 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u62 (R u45 Z2339 45) 62),Z3585⟩,⟨⟨Z567,(R (R Z5174 u56 56) u120 120),Z567,Z567⟩,⟨(R Z1630 u16 16),(R (R Z7370 u44 44) u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2526 49),Z3853⟩,⟨⟨(R u87 Z968 87),Z5444,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1863,Z7533,Z1863,Z1863⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4237 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4251,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z986,Z5453,Z986,Z986⟩,⟨(R Z1870 u108 108),(R (R Z7549 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2787⟩,⟨⟨(R u65 Z221 65),Z4512,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1191 87),Z5724,(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2136,(R Z3258 u125 125)⟩,⟨⟨Z472,Z4954,Z472,Z472⟩,⟨Z1412,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1412,Z1412⟩,(R u109 Z2362 109),Z3615⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5189 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1656 u80 80),(R (R Z7402 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2549 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4310,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1006 28),(R (R Z5505 u56 56) u120 120),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1946,(R (R Z7653 u44 44) u108 108),Z1946,Z1946⟩,(R u124 Z2975 124)⟩,⟨⟨Z283,(R (R Z4576 u56 56) u120 120),Z283,Z283⟩,⟨(R u87 (R u72 Z1230 72) 87),(R (R Z5839 u56 56) u120 120),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,Z2189,Z3323⟩,⟨⟨Z500,Z5023,Z500,Z500⟩,⟨(R u93 Z1485 93),Z7056,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2412 109),Z3688⟩,⟨⟨(R Z722 u77 77),Z5262,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1750,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1750,Z1750⟩,(R u49 Z2589 49),Z4062⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4355 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R (R Z5621 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u39 Z1978 39),(R (R Z7769 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z4658 u56 56) u120 120),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u28 Z1310 28),(R (R Z6785 u16 16) u80 80),(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R Z2237 u108 108),Z3454⟩,⟨⟨Z522,Z5075,Z522,Z522⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7116,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R Z2485 u80 80),Z3735⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5347,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,(R (R Z7457 u16 16) u80 80),Z1800,Z1800⟩,(R Z2651 u56 56),Z4130⟩⟩,⟨⟨⟨Z139,(R (R Z4453 u56 56) u120 120),Z139,Z139⟩,⟨Z1133,Z5673,Z1133,Z1133⟩,⟨Z2041,(R (R Z7826 u44 44) u108 108),Z2041,Z2041⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4905,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1360,Z6823,Z1360,Z1360⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3501⟩,⟨⟨Z555,Z5131,Z555,Z555⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z7231 u44 44) u108 108),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨Z930,(R (R Z5399 u56 56) u120 120),Z930,Z930⟩,⟨Z1837,(R (R Z7480 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2719 113),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4263,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z5460 u56 56) u120 120),Z992,Z992⟩,⟨(R u109 Z1905 109),Z7569,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u87 Z2831 87)⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨(R u87 Z1195 87),(R (R Z5739 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R Z2158 u44 44),(R Z3263 u125 125)⟩,⟨⟨Z478,Z4965,Z478,Z478⟩,⟨(R u28 Z1418 28),(R (R Z6945 u16 16) u80 80),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u45 Z2383 45),Z3635⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z5218 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7406 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2553 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z5593,Z1018,Z1018⟩,⟨Z1950,Z7661,Z1950,Z1950⟩,(R u124 Z2987 124)⟩,⟨⟨(R u72 Z287 72),Z4599,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1239 72),(R (R Z5853 u56 56) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,Z2209,Z3333⟩,⟨⟨Z504,(R (R Z5043 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2435,Z3706⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5281 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1755,(R (R Z7433 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2603 113),Z4078⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4423,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5639 u56 56) u120 120),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1989 39),(R (R Z7778 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z4678 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1327,(R (R Z6790 u16 16) u80 80),Z1327,Z1327⟩,(R u45 Z2297 45),Z3460⟩,⟨⟨Z536,Z5082,Z536,Z536⟩,⟨(R u93 Z1531 93),(R (R Z7153 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2493 49),Z3741⟩,⟨⟨Z894,Z5357,Z894,Z894⟩,⟨Z1815,(R (R Z7463 u16 16) u80 80),Z1815,Z1815⟩,(R u124 Z2662 124),Z4144⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4467,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1142,Z5687,Z1142,Z1142⟩,(R u72 Z2071 72),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4912,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1376,(R (R Z6863 u44 44) u108 108),Z1376,Z1376⟩,(R u62 (R u45 Z2332 45) 62),Z3546⟩,⟨⟨Z559,Z5141,Z559,Z559⟩,⟨(R u93 Z1591 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2517 113),Z3823⟩,⟨⟨Z934,Z5411,Z934,Z934⟩,⟨Z1848,(R (R Z7494 u44 44) u108 108),Z1848,Z1848⟩,(R u62 Z2743 62),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z997 28),(R (R Z5469 u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1924,Z7599,Z1924,Z1924⟩,(R u113 Z2921 113)⟩,⟨⟨Z265,(R (R Z4540 u56 56) u120 120),Z265,Z265⟩,⟨(R u87 Z1199 87),(R (R Z5770 u56 56) u120 120),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2180,Z3274⟩,⟨⟨Z489,(R (R Z4987 u56 56) u120 120),Z489,Z489⟩,⟨(R u28 Z1425 28),(R (R Z7002 u44 44) u108 108),(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u45 (R u39 Z2393 39) 45),Z3671⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5240,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7411 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2557 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,Z5601,Z1028,Z1028⟩,⟨Z1967,(R (R Z7672 u44 44) u108 108),Z1967,Z1967⟩,Z3016⟩,⟨⟨Z291,(R (R Z4607 u56 56) u120 120),Z291,Z291⟩,⟨Z1278,(R (R Z6749 u16 16) u80 80),Z1278,Z1278⟩,(R Z2214 u44 44),Z3375⟩,⟨⟨Z508,Z5058,Z508,Z508⟩,⟨(R u29 Z1502 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2459 u16 16),Z3712⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5303 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1761,(R (R Z7447 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2613 113),(R (R Z4105 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4430,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,Z5653,Z1098,Z1098⟩,⟨(R u39 Z1998 39),(R (R Z7797 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3043⟩,⟨⟨(R u72 Z385 72),(R (R Z4694 u56 56) u120 120),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1352,Z6801,Z1352,Z1352⟩,(R u45 Z2306 45),Z3465⟩,⟨⟨Z543,Z5096,Z543,Z543⟩,⟨Z1553,(R (R Z7190 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2505 49),Z3761⟩,⟨⟨Z920,Z5363,Z920,Z920⟩,⟨Z1821,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1821,Z1821⟩,(R u124 Z2669 124),Z4171⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4487,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1146,Z5697,Z1146,Z1146⟩,(R u45 Z2084 45),(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u65 Z440 65),Z4926,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z6868 u44 44) u108 108),Z1401,Z1401⟩,(R u45 Z2336 45),Z3559⟩,⟨⟨Z563,(R (R Z5153 u56 56) u120 120),Z563,Z563⟩,⟨(R u93 Z1595 93),(R (R Z7336 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2522,Z3847⟩,⟨⟨Z960,Z5437,Z960,Z960⟩,⟨Z1856,(R (R Z7505 u44 44) u108 108),Z1856,Z1856⟩,Z2770,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4292,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z5488,Z1002,Z1002⟩,⟨Z1937,(R (R Z7615 u44 44) u108 108),Z1937,Z1937⟩,(R u62 Z2953 62)⟩,⟨⟨(R u72 Z276 72),Z4564,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R Z5798 u56 56) u120 120),(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,(R Z2185 u108 108),Z3300⟩,⟨⟨Z496,Z5005,Z496,Z496⟩,⟨(R u29 Z1468 29),(R (R Z7021 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3677⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5254 u56 56) u120 120),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1723,(R (R Z7417 u16 16) u80 80),Z1723,Z1723⟩,(R u49 Z2578 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u92 92),Z5607,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1973,(R (R Z7749 u44 44) u108 108),Z1973,Z1973⟩,(R Z3023 u60 60)⟩,⟨⟨(R u39 Z315 39),Z4651,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1292 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2232,Z3424⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨(R u29 Z1506 29),Z7095,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2475,Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5340,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1770 39),(R (R Z7453 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2617 113),Z4118⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,Z5658,Z1108,Z1108⟩,⟨Z2030,(R (R Z7802 u44 44) u108 108),Z2030,Z2030⟩,(R u124 Z3080 124)⟩,⟨⟨(R u72 Z392 72),(R (R Z4718 u56 56) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1356 u92 92),Z6812,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2315 109),Z3491⟩,⟨⟨Z547,Z5121,Z547,Z547⟩,⟨(R u29 Z1565 29),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2509 113),Z3767⟩,⟨⟨Z925,(R (R Z5369 u56 56) u120 120),Z925,Z925⟩,⟨Z1828,(R (R Z7474 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2682 49),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4498 u56 56) u120 120),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1181 87),(R (R Z5713 u56 56) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 Z2115 109),(R Z3234 u61 61)⟩,⟨⟨Z460,Z4941,Z460,Z460⟩,⟨(R Z1408 u92 92),(R (R Z6925 u44 44) u108 108),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2356 109),Z3589⟩,⟨⟨(R u28 Z568 28),Z5177,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1647,(R (R Z7378 u44 44) u108 108),Z1647,Z1647⟩,(R u49 Z2527 49),Z3854⟩,⟨⟨(R u87 Z969 87),Z5445,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1865 u108 108),Z7534,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2783 u120 120),(R (R Z4238 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z5455,Z989,Z989⟩,⟨Z1871,(R (R Z7550 u44 44) u108 108),Z1871,Z1871⟩,(R u39 Z2801 39)⟩,⟨⟨(R u65 Z227 65),Z4519,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1192 87),Z5732,(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2146,(R Z3259 u125 125)⟩,⟨⟨Z475,Z4959,Z475,Z475⟩,⟨(R u28 Z1414 28),(R (R Z6940 u16 16) u80 80),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u109 Z2364 109),Z3618⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5197,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z7403 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2550 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1007 28),Z5587,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1947,Z7654,Z1947,Z1947⟩,(R u124 Z2976 124)⟩,⟨⟨(R u72 Z284 72),Z4588,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u87 Z1232 87),Z5842,(R u87 Z1232 87),(R u87 Z1232 87)⟩,Z2203,Z3325⟩,⟨⟨Z501,(R (R Z5025 u56 56) u120 120),Z501,Z501⟩,⟨(R u93 Z1486 93),(R (R Z7061 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2420 109),Z3691⟩,⟨⟨Z724,(R (R Z5264 u56 56) u120 120),Z724,Z724⟩,⟨Z1751,(R (R Z7428 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2590 49),Z4070⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4356 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5632,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u39 Z1983 39),Z7771,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u72 Z331 72),(R (R Z4659 u56 56) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u28 Z1321 28),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R Z2238 u108 108),Z3455⟩,⟨⟨Z524,Z5076,Z524,Z524⟩,⟨(R u93 Z1527 93),(R (R Z7130 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2486 u80 80) u108 108),Z3737⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5348 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z7460 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2652 u60 60),Z4138⟩⟩,⟨⟨⟨Z141,(R (R Z4454 u56 56) u120 120),Z141,Z141⟩,⟨Z1138,Z5674,Z1138,Z1138⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z7831 u44 44) u108 108),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u72 Z402 72),Z4908,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u28 Z1363 28),(R (R Z6841 u44 44) u108 108),(R u28 Z1363 28),(R u28 Z1363 28)⟩,Z2329,Z3503⟩,⟨⟨Z556,Z5132,Z556,Z556⟩,⟨(R u93 Z1582 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2514 113),Z3794⟩,⟨⟨Z931,(R (R Z5404 u56 56) u120 120),Z931,Z931⟩,⟨(R Z1842 u44 44),(R (R Z7481 u16 16) u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R Z2731 u125 125),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z5463,Z993,Z993⟩,⟨(R u109 Z1906 109),Z7570,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z255,(R (R Z4537 u56 56) u120 120),Z255,Z255⟩,⟨(R u87 Z1196 87),(R (R Z5743 u56 56) u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R Z2159 u44 44),Z3264⟩,⟨⟨Z483,Z4979,Z483,Z483⟩,⟨(R u28 Z1419 28),Z6950,(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u45 (R u39 Z2384 39) 45),Z3639⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5235,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7407 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2554 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4323,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R (R Z5594 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1954,(R (R Z7668 u44 44) u108 108),Z1954,Z1954⟩,(R u124 Z2988 124)⟩,⟨⟨(R u72 Z288 72),Z4600,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u72 Z1241 72),(R (R Z5859 u56 56) u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R Z2210 u44 44),Z3335⟩,⟨⟨Z505,(R (R Z5047 u56 56) u120 120),Z505,Z505⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R Z2456 u44 44),Z3707⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5294 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1756,(R (R Z7444 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2604 113),Z4082⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4424,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5642,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1990 39),(R (R Z7779 u44 44) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u72 Z380 72),(R (R Z4679 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1341,(R (R Z6792 u16 16) u80 80),Z1341,Z1341⟩,(R u45 Z2298 45),Z3462⟩,⟨⟨Z539,Z5083,Z539,Z539⟩,⟨(R u93 Z1532 93),(R (R Z7156 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2496 49),Z3756⟩,⟨⟨Z905,Z5358,Z905,Z905⟩,⟨(R Z1817 u103 103),(R (R Z7464 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2663 124),Z4152⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4470,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1143,(R (R Z5689 u56 56) u120 120),Z1143,Z1143⟩,(R u72 Z2074 72),(R u62 Z3169 62)⟩,⟨⟨(R u1 Z408 1),Z4915,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z6864 u44 44) u108 108),Z1380,Z1380⟩,(R u45 Z2333 45),Z3547⟩,⟨⟨Z560,Z5142,Z560,Z560⟩,⟨(R u93 Z1592 93),(R (R Z7306 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2518 113),Z3830⟩,⟨⟨Z936,(R (R Z5414 u56 56) u120 120),Z936,Z936⟩,⟨Z1850,Z7496,Z1850,Z1850⟩,(R u62 Z2751 62),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z998 28),Z5474,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1925,Z7606,Z1925,Z1925⟩,(R Z2942 u125 125)⟩,⟨⟨Z267,Z4551,Z267,Z267⟩,⟨(R u87 Z1200 87),(R (R Z5775 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,Z2182,(R u62 Z3280 62)⟩,⟨⟨Z491,Z4991,Z491,Z491⟩,⟨(R u28 Z1427 28),Z7004,(R u28 Z1427 28),(R u28 Z1427 28)⟩,(R u45 Z2394 45),Z3672⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5243 u56 56) u120 120),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7413 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2558 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4331,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,Z5602,Z1031,Z1031⟩,⟨Z1969,(R (R Z7734 u44 44) u108 108),Z1969,Z1969⟩,Z3018⟩,⟨⟨Z293,(R (R Z4608 u56 56) u120 120),Z293,Z293⟩,⟨(R u93 Z1281 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2215,Z3378⟩,⟨⟨Z509,Z5060,Z509,Z509⟩,⟨(R u29 Z1503 29),(R (R Z7081 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2460 u16 16) u44 44),Z3715⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5309 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1762,(R (R Z7448 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2614 113),(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,Z5654,Z1099,Z1099⟩,⟨(R u39 Z1999 39),(R (R Z7798 u44 44) u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3044⟩,⟨⟨(R u72 Z386 72),(R (R Z4695 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1353,Z6805,Z1353,Z1353⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3467⟩,⟨⟨Z544,(R (R Z5098 u56 56) u120 120),Z544,Z544⟩,⟨(R u29 Z1554 29),(R (R Z7192 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨Z921,Z5364,Z921,Z921⟩,⟨Z1822,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1822,Z1822⟩,Z2670,Z4172⟩⟩,⟨⟨⟨Z181,Z4488,Z181,Z181⟩,⟨Z1147,(R (R Z5698 u56 56) u120 120),Z1147,Z1147⟩,(R u45 Z2095 45),Z3211⟩,⟨⟨(R u65 Z446 65),(R (R Z4933 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z6894 u44 44) u108 108),Z1403,Z1403⟩,(R u62 (R u45 Z2337 45) 62),Z3575⟩,⟨⟨Z564,(R (R Z5161 u56 56) u120 120),Z564,Z564⟩,⟨Z1606,(R (R Z7363 u44 44) u108 108),Z1606,Z1606⟩,(R u49 Z2524 49),Z3850⟩,⟨⟨(R Z962 u23 23),(R (R Z5439 u56 56) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1857,(R (R Z7524 u44 44) u108 108),Z1857,Z1857⟩,Z2779,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1003 28),(R (R Z5490 u56 56) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1940,(R (R Z7617 u44 44) u108 108),Z1940,Z1940⟩,(R u62 Z2963 62)⟩,⟨⟨(R u72 Z277 72),Z4568,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R Z5803 u56 56) u120 120),(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R (R Z1226 u8 8) u23 23) u56 56)⟩,(R Z2186 u108 108),(R u124 Z3309 124)⟩,⟨⟨Z497,(R (R Z5008 u56 56) u120 120),Z497,Z497⟩,⟨(R u29 Z1474 29),Z7027,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2398 45),Z3680⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5257,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1735,(R (R Z7418 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2579 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4352,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5613 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1974,(R (R Z7750 u44 44) u108 108),Z1974,Z1974⟩,(R Z3024 u60 60)⟩,⟨⟨(R u39 Z318 39),Z4655,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1293 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2233,Z3430⟩,⟨⟨Z513,(R (R Z5069 u56 56) u120 120),Z513,Z513⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7100 u44 44) u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2482 u108 108),Z3721⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5341,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1782 39),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2626,Z4124⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4447,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z5659 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u39 Z2031 39),(R (R Z7818 u44 44) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u72 Z395 72),(R (R Z4719 u56 56) u120 120),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1357 u92 92),Z6813,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2318 109),Z3495⟩,⟨⟨Z548,(R (R Z5123 u56 56) u120 120),Z548,Z548⟩,⟨(R u29 Z1566 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2510 113),Z3771⟩,⟨⟨Z926,Z5372,Z926,Z926⟩,⟨Z1830,(R (R Z7475 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2708 113),Z4188⟩⟩,⟨⟨⟨Z187,(R (R Z4499 u56 56) u120 120),Z187,Z187⟩,⟨(R u87 Z1183 87),Z5718,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2116 109),(R Z3235 u61 61)⟩,⟨⟨Z465,Z4947,Z465,Z465⟩,⟨(R Z1409 u92 92),(R (R Z6932 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2357 109),Z3591⟩,⟨⟨(R u28 Z573 28),(R (R Z5179 u56 56) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7382 u44 44) u108 108),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u49 Z2529 49),Z3855⟩,⟨⟨Z970,Z5447,Z970,Z970⟩,⟨(R Z1866 u108 108),(R (R Z7546 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4239 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27747 ok27747)
