import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 8781388847497343172622) (lf 57349)) (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1130493675953225742) (lf 1597603) (lf 1597603))) (node (node (lf 2751537159) (lf 3227973) (lf 972859988790345750) (lf 2751537159)) (node (lf 8707709976289488486564) (lf 123156241842240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162635) (lf 8264961094718503436332) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 127555161251944) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3162487) (lf 1153049059096592422) (lf 9346855575561)) (node (lf 103916265447573) (lf 1144046255204073539) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070428668052) (lf 12080119860) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129856946257) (lf 1130538761970434152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 253979) (lf 878296495806578716) (lf 9076861041537218084932) (lf 253979)) (node (lf 499739) (lf 1080981565829988368) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 123158724870216) (lf 8389369885) (lf 8389369885)) (node (lf 1112522164304265398) (lf 1044909887320621064) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597575) (lf 3424537) (lf 675621313334919188) (lf 1597575)) (node (lf 57727112241161) (lf 95668450885678) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369576645) (lf 11543085096) (lf 15369576645) (lf 15369576645)) (node (lf 15638241445) (lf 140754333892628) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3490125) (lf 96768029671460) (lf 9597722763)) (node (lf 97318524477583) (lf 918844288233209928) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 8265105209906579554348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1946329107) (lf 3359103) (lf 135251742343238) (lf 1946329107)) (node (lf 65424767508503) (lf 1144001175226662928) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917878962176150) (lf 138550545711156) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141303419314353) (lf 1152999579059339272) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832345229) (lf 89620801191966) (lf 1108015258624950352) (lf 14832345229)) (node (lf 1466539) (lf 8264916049926136627228) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 138552156323916) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527037) (lf 6789077436038792790028) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 828743700665794580) (lf 4630683653)) (node (lf 11611234443) (lf 819754099167117364) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 1135017065582231592) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 90170356006948) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 7969876235535350530084) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 13691543628) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 9297978763947629002798) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 1130534361507938372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 107213926793232) (lf 7969876246530466807864) (lf 5838921751)) (node (lf 135802102669463) (lf 1135001672419213328) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 123157516910646) (lf 778333) (lf 778333)) (node (lf 16309182643) (lf 7969732104954111623176) (lf 16309182643) (lf 16309182643))) (node (node (lf 1294492) (lf 1080953531370700830) (lf 1294492) (lf 1294492)) (node (lf 8389107757) (lf 109961632350236) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 138004682096667) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099734106334) (lf 828759097855115276) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 9076536757075279380502) (lf 4764803079)) (node (lf 97318390292645) (lf 918834390481076278) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 17046683688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960214593576) (lf 1130531060959739942) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 25839664226315) (lf 3178861) (lf 1107975676206120996) (lf 25839664226315)) (node (lf 29140480991253) (lf 1135024764781297750) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564352197) (lf 8265105211006091182126) (lf 14564352197) (lf 14564352197)) (node (lf 132507192090799) (lf 17181139014) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675913) (lf 117660831105040) (lf 1153049060304551992) (lf 1543675913)) (node (lf 3825655861) (lf 1144014369366392848) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1135024762163740736) (lf 1827027) (lf 1827027)) (node (lf 65428660084791) (lf 828737102924939272) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 29140078370853) (lf 117658683621416) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 140754333794312) (lf 942147) (lf 942147)) (node (lf 3195139) (lf 9076861010750892507148) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 96766553276430) (lf 548871)) (node (lf 127005338427527) (lf 1008900885470511148) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 9298077834343338311710) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130533258372415502) (lf 7852597349) (lf 7852597349))) (node (node (lf 4899086345) (lf 3162439) (lf 9076861016248450646038) (lf 4899086345)) (node (lf 8707709976289488437388) (lf 131948912074816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 1008900880973955116) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 138004682637422) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224988445433233416) (lf 3277175) (lf 101166881570872) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 16913031292) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254355) (lf 109963242962996) (lf 65426915254355) (lf 65426915254355)) (node (lf 1657386792662171728) (lf 1108015261108060268) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1302683) (lf 900827138327379996) (lf 135247849717830) (lf 1302683)) (node (lf 516123) (lf 1135039055815114768) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 138551887888456) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 1153040260990173192) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3473693) (lf 792723704303091732) (lf 1335443)) (node (lf 57728185999369) (lf 918829992434565166) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758931077) (lf 963869282075574312) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 137998776270870) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3244369) (lf 1062946280089419812) (lf 13624270987)) (node (lf 131403519221903) (lf 13422362691) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845455) (lf 8855446056262632734764) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312403) (lf 3473791) (lf 17181311056) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 109955994943504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1008906378532094006) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731837104) (lf 666607517010395144) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10551816850382935736334) (lf 878297595452440606) (lf 9076870070726705397868) (lf 10551816850382935736334)) (node (lf 2056363) (lf 8855220867485170778140) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 131955757547606) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 6789140486433576091660) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 972858889278717972) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 918833290969448500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 1080976068271767592) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1130533259848810532) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3490145) (lf 9076680879959936892964) (lf 112711552835723)) (node (lf 131953275027628) (lf 1135019264605519939) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192721) (lf 1008901980485582894) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 140750642962500) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532435) (lf 100066497314832) (lf 101160439038008) (lf 118208171532435)) (node (lf 105015642742935) (lf 918829986595848208) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 139650191573046) (lf 761883) (lf 761883)) (node (lf 1675403390463279156) (lf 6789149491433807593480) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1835166) (lf 13087522846) (lf 1835166) (lf 1835166)) (node (lf 16980091061) (lf 9298077833243826683932) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 1130494775062216712) (lf 15101321433) (lf 15101321433)) (node (lf 141304359002353) (lf 140749300662284) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 96767090229270) (lf 2617434119)) (node (lf 130303739125925) (lf 12215148598) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 8264925065921484406828) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582820) (lf 101166881374235) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 8781623046772594769956) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 15033172003) (lf 64325255864357) (lf 64325255864357)) (node (lf 14161584277) (lf 123156980039726) (lf 14161584277) (lf 14161584277)) (node (lf 140203907735727) (lf 138004279394384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972877321) (lf 131954482479120) (lf 1153055657374416952) (lf 5972877321)) (node (lf 35737953542185) (lf 524304) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 1135030259721961536) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 8707691939896383438856) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99517413499013) (lf 1335336) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1130494775330652172) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 6051207674188580175886) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 140749300678670) (lf 1106053)) (node (lf 1035923583015338118) (lf 11544059948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940561512800755778) (lf 123155906297886) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693637) (lf 96767426330644) (lf 7315693637) (lf 7315693637))) (node (node (lf 9195012228) (lf 3293511) (lf 747687702794911780) (lf 9195012228)) (node (lf 34637770711055) (lf 1597504) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 7527172396562072010796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930661) (lf 138005219508342) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3187075) (lf 1071957878195994680) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1144052854756982908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 9298077846437966217268) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 140754334679156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10478020865789331144716) (lf 1080971123422527516) (lf 140751984590918) (lf 10478020865789331144716)) (node (lf 1564861) (lf 1144052852273938448) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 117661435084876) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 1153052355618258952) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3408159) (lf 7969732111551181389844) (lf 872488965)) (node (lf 1400875) (lf 1080959575597277230) (lf 1400875) (lf 1400875)) (node (lf 12027664485213765386246) (lf 123151745286184) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3539287) (lf 140749300858916) (lf 24740957888523)) (node (lf 131403384938639) (lf 1144024269602144328) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528078) (lf 131952938975276) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091621) (lf 138001863196740) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147990677) (lf 112161125400643) (lf 140753059053672) (lf 12147990677)) (node (lf 101717107957927) (lf 327696) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 8265042165009354391606) (lf 5973401673) (lf 5973401673)) (node (lf 7986913395) (lf 6789077433839769534472) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546511) (lf 107212987432990) (lf 10671546511) (lf 10671546511)) (node (lf 4362575925) (lf 98966515908636) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 131956428636256) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529086) (lf 7969732107153134878732) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 792723704437309462) (lf 13221601413)) (node (lf 59926403964941) (lf 1008913530995081268) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 14362001448) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 140754334023716) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3195235) (lf 1062939679261245476) (lf 112711552966797)) (node (lf 3691421747) (lf 1008923975214694486) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078722576) (lf 1144009971319963694) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1957999) (lf 16844980294) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 13086752784) (lf 140749836959800) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 918833285130780688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 963882476215304256) (lf 778267) (lf 778267)) (node (lf 16980549861) (lf 1153012773199069192) (lf 16980549861) (lf 16980549861))) (node (node (lf 319523) (lf 1144021518340046878) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 1130504670667014152) (lf 17248821465) (lf 17248821465)) (node (lf 1157564759124345056) (lf 1153022669072302092) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 828744799506333718) (lf 10134560903)) (node (lf 130304007577765) (lf 1144014371850010678) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557845983368) (lf 7527082324569524437036) (lf 127557845983368) (lf 127557845983368)) (node (lf 131957033566408) (lf 107763951951940) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 96217938911371) (lf 3408241) (lf 1153049058962374692) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 1135030262339436640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 139649654702126) (lf 14564237461) (lf 14564237461)) (node (lf 16040943791) (lf 138005219033168) (lf 16040943791) (lf 16040943791))) (node (node (lf 5973155861) (lf 138549404860432) (lf 1044942872669372484) (lf 5973155861)) (node (lf 12416630964) (lf 1080973869248479248) (lf 12416630964) (lf 12416630964)) (node (lf 1663131) (lf 1144052852273938496) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 7969876220142187741192) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026915284114751620) (lf 139648916504616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325151) (lf 7896026205547059920926) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 828739305504964620) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 792723703900438542) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 9076861011850404134926) (lf 1597573)) (node (lf 22542605918217) (lf 1144008874291871788) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940561512599404548) (lf 139648580960286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 137998642053140) (lf 6778560549) (lf 6778560549))) (node (node (lf 13422895238) (lf 3539273) (lf 8707610890496253411364) (lf 13422895238)) (node (lf 97318524510375) (lf 139648916504640) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 7896125292435443646508) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1130511270958104632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3416479) (lf 140750643134532) (lf 12013707411)) (node (lf 1499191) (lf 10469212176) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 123157382692916) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363505) (lf 7969624018563054534664) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537312397) (lf 13087506460) (lf 1062968266563715152) (lf 10537312397)) (node (lf 2056381) (lf 918820090991149084) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 123158993305676) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 6051198665889813790732) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 828759098391986196) (lf 1409392645)) (node (lf 3154468875) (lf 1135014320159031342) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 963880277192015912) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1130504672546062372) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3391835) (lf 8707691955289546227748) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 1008918479804039244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 98967723868206) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 972885282054144068) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563219) (lf 89620801110032) (lf 140753864360052) (lf 2080563219)) (node (lf 105015777091735) (lf 94562295316496) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 8855355989767643299894) (lf 14564384969) (lf 14564384969)) (node (lf 16443662547) (lf 6125057697579801018376) (lf 16443662547) (lf 16443662547))) (node (node (lf 14966579343) (lf 963859941058854942) (lf 14966579343) (lf 14966579343)) (node (lf 4094074925) (lf 963856087936139292) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 138554572243056) (lf 1843297) (lf 1843297)) (node (lf 141304358953183) (lf 9002749775282748817420) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 7231862348606289805445) (lf 3522861) (lf 738672807629848598) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 1135006070465912884) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 1135030259721961512) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 1130511269750145062) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707914) (lf 3178857) (lf 1044925280483409956) (lf 918828892453707914)) (node (lf 12282388627) (lf 14362001443) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 8265060175009817395246) (lf 1990867) (lf 1990867)) (node (lf 13503521126143666995246) (lf 138004547862598) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851410) (lf 112155286855696) (lf 140749837041720) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 100059853537296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1144026463994478656) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 1044931879700856840) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 109964249595944) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 139648446742556) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 1130522262853320712) (lf 942181) (lf 942181)) (node (lf 141304291786976) (lf 1062926485121794060) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 9076626829067826954262) (lf 11208417415)) (node (lf 103915460010125) (lf 112155286855744) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 9297969755648862617644) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 11812429904) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 3178869) (lf 1044931881714122790) (lf 10671480967)) (node (lf 99517816152213) (lf 1135039058432458864) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 100067638165556) (lf 16443285653) (lf 16443285653)) (node (lf 17114718383) (lf 1130533263338471512) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261056277933637652) (lf 139646432993296) (lf 140750642348100) (lf 1261056277933637652)) (node (lf 1515700) (lf 1080976068271767568) (lf 1515700) (lf 1515700)) (node (lf 8389402717) (lf 9371864833728054919240) (lf 8389402717) (lf 8389402717)) (node (lf 135805189939383) (lf 972852292208869384) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 819749701120606252) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 1080950779504230430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 738668409583337486) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 9076536752677232869390) (lf 90117)) (node (lf 88859811120685952352403462) (lf 918841537910636588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7896125284738862252062) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130494775464869902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140924421) (lf 3260741) (lf 1107967979624726550) (lf 1140924421)) (node (lf 8707655931444491223180) (lf 123158389325888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 100067101294636) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 138004279984232) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 3211639) (lf 9076861025044543668262) (lf 44531361898509)) (node (lf 134702859493557) (lf 1144046259834699888) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269451923604) (lf 1135006070465888308) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129856913489) (lf 140754334580840) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221203) (lf 783715955829489692) (lf 118753162035270) (lf 221203)) (node (lf 1007677) (lf 14362001424) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 9298167929425630068808) (lf 1843421) (lf 1843421)) (node (lf 1144050110474928310) (lf 140746615816200) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1204363) (lf 3375389) (lf 7969669061156398088212) (lf 1204363)) (node (lf 31338833158153) (lf 95662008434734) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495621) (lf 1008901980485435432) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 96767426347030) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3539277) (lf 96768029753380) (lf 11476770955)) (node (lf 131403519221927) (lf 963880277192015939) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 8855401020266358947884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 1130533261190987832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3557007381) (lf 3383707) (lf 17181311046) (lf 3557007381)) (node (lf 65424633258007) (lf 98959536488464) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 139650057355316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837160) (lf 5534689829625983565832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14832607389) (lf 774708756708950046) (lf 140753326932048) (lf 14832607389)) (node (lf 1466523) (lf 94568469331996) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 139651667968076) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 7969669056758351577100) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 7969822183543728963604) (lf 4630814725)) (node (lf 15772000427) (lf 819754092724666420) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 1144024264971190312) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 137999715794980) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 8560172045895129923620) (lf 81000834017453136196747268)) (node (lf 11879694508) (lf 13690830915) (lf 11879694508) (lf 11879694508)) (node (lf 62128917192777) (lf 9371765740242601426990) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 1130537660042870852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 95668450738192) (lf 8560172056890246201400) (lf 47832447049751)) (node (lf 100617327796375) (lf 1144008871808172048) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 9371954895824997842998) (lf 761939) (lf 761939)) (node (lf 9224480056519836713138) (lf 8560027915313891016712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033680028) (lf 1080971123556745246) (lf 15033680028) (lf 15033680028)) (node (lf 8389107741) (lf 7896125283639350624284) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 1130480481410842632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099733975230) (lf 96766419058700) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1153011674626949142) (lf 1543626759)) (node (lf 97318390292621) (lf 963870386754863158) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 1144052852273938472) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1130533259983028262) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603766799) (lf 3244397) (lf 140748494864420) (lf 25840603766799)) (node (lf 64324987412517) (lf 1144031964036055126) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449555) (lf 8855401021365870575662) (lf 16443449555) (lf 16443449555)) (node (lf 16175194343) (lf 17181925446) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825393685) (lf 123156241842192) (lf 9076861034940148318264) (lf 3825393685)) (node (lf 35737953558569) (lf 112155286831120) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 1144031961552699456) (lf 1827019) (lf 1827019)) (node (lf 69826975162455) (lf 828737103596027912) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274378863047984037892) (lf 123158389325864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1130481581190922252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1153051256375050252) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 96766553358350) (lf 155659)) (node (lf 127005875298439) (lf 1008913530458210348) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 8855401012569777553438) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140754333843470) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926016521) (lf 3211591) (lf 792724804888477732) (lf 40134926016521)) (node (lf 1433647) (lf 524323) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1080958476085624876) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 134152231018612) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1225023080250851340) (lf 3309943) (lf 972878686393663544) (lf 1225023080250851340)) (node (lf 134702322458773) (lf 17046986878) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 7896125296833490157620) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662138960) (lf 1130538762238869612) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269907) (lf 918823944650850332) (lf 17180524614) (lf 1269907)) (node (lf 1007679) (lf 1144046255204073488) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 139651399532616) (lf 1810637) (lf 1810637)) (node (lf 2072827) (lf 1153049057083326472) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3490077) (lf 7231862348601457147924) (lf 1597587)) (node (lf 10920724715757726105608) (lf 918841538044854318) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15369543813) (lf 12080021544) (lf 15369543813) (lf 15369543813)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 1071953479344177188) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 13423370312) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973728458) (lf 123156845821996) (lf 15973728458) (lf 15973728458)) (node (lf 139104127639757) (lf 140749836845083) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 3506559) (lf 1062968271127281752) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 112155286634512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1080963973643763766) (lf 1777753) (lf 1777753)) (node (lf 1153054011731804336) (lf 7969660047360073564168) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10551960965571011592206) (lf 819744752982736926) (lf 9076897092324469669996) (lf 10551960965571011592206)) (node (lf 2056347) (lf 95667980976156) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 9372026971011221946454) (lf 15101321375) (lf 15101321375)) (node (lf 9335178535360133824700) (lf 7231862344203410636812) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 1153040261795479572) (lf 13221568645)) (node (lf 1417261) (lf 918833285130903604) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 13690830888) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130534359360454692) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 3514795) (lf 90165322760228) (lf 95118293049477)) (node (lf 16107577518) (lf 1144026466477916236) (lf 16107577518) (lf 16107577518)) (node (lf 12396716473473078755400) (lf 1080959575597252654) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 140750642700356) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782145171) (lf 100060054863888) (lf 972878680487936056) (lf 118209782145171)) (node (lf 135802505322663) (lf 11677319184) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 918844280247222336) (lf 778323) (lf 778323)) (node (lf 16980549875) (lf 747672310303211528) (lf 16980549875) (lf 16980549875))) (node (node (lf 1835164) (lf 1134996726899245086) (lf 1835164) (lf 1835164)) (node (lf 12684992669) (lf 8265105201110486532124) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 96767426232328) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 7231952416195958210572) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 972874286602321942) (lf 4764917767)) (node (lf 130303739125901) (lf 12214362166) (lf 130303739125901) (lf 130303739125901)) (node (lf 127557845983428) (lf 95669054717996) (lf 127557845983428) (lf 127557845983428)) (node (lf 1080992019110461640) (lf 101166882185272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196810) (lf 3309935) (lf 9076770951952484466724) (lf 9961448981879765196810)) (node (lf 64325255864341) (lf 15033720928) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482329) (lf 131953073193006) (lf 16443482329) (lf 16443482329)) (node (lf 16175194287) (lf 138004547862608) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155863) (lf 1335312) (lf 1153056756886061112) (lf 5973155863)) (node (lf 4362543157) (lf 138546787123216) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 16107044928) (lf 2056403) (lf 2056403)) (node (lf 113039213249465437307715638) (lf 1153022668803866632) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 125906229502117) (lf 548904) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 95668115193886) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 96767426265100) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 792716007318929422) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 828740402130911246) (lf 1138821)) (node (lf 1035927981061849222) (lf 11543273516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953832472922519257092) (lf 131951999451166) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693605) (lf 138000521658388) (lf 7315693605) (lf 7315693605))) (node (node (lf 109960357789828) (lf 3342663) (lf 747687703466000420) (lf 109960357789828)) (node (lf 61026049777679) (lf 138549404860480) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 7896107278036934131756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722662989) (lf 17181311003) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1543675923) (lf 3219847) (lf 1098979475960266808) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1144052856904466556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107185) (lf 140754334695542) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164980977407000588) (lf 10469269532) (lf 140753058463814) (lf 10478164980977407000588)) (node (lf 1548467) (lf 7895918118056491204636) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 9298122895628379537484) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 6051171644292049518604) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 3154485291) (lf 11678277678) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 131948912050216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 1130494776941264932) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740152582149) (lf 3211609) (lf 828752496087728164) (lf 24740152582149)) (node (lf 131404458745999) (lf 963882476215304227) (lf 131404458745999) (lf 131404458745999)) (node (lf 15973728398) (lf 138550008840236) (lf 15973728398) (lf 15973728398)) (node (lf 132507057823949) (lf 107762542051396) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925125) (lf 1335363) (lf 1108015262517346412) (lf 12147925125)) (node (lf 101717107957911) (lf 138546786926608) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 109963377180726) (lf 6510288969) (lf 6510288969)) (node (lf 7852679219) (lf 675614716265152520) (lf 7852679219) (lf 7852679219))) (node (node (lf 12819095703) (lf 900827138461597726) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 7527091322972686172188) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 9298240000213807661152) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 8560027917512914272268) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 6789140491931134230550) (lf 11074183301)) (node (lf 59927477723173) (lf 12080930868) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333745221) (lf 1144031961552699432) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365787996326) (lf 96768164585510) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 774704907278172292) (lf 3228003) (lf 1071946878650204196) (lf 774704907278172292)) (node (lf 12282405043) (lf 1080981565829988387) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 7896107279136445759534) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 118757658394694) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145159) (lf 109955995164688) (lf 972878680488017976) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 1080962874132037648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1008918473160097856) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 828759097586679816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 352291) (lf 95668450738216) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 9371954881531346681884) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 1130511267736879112) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304291885296) (lf 7969876222341210996748) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 828744800177422358) (lf 11208302727)) (node (lf 103915728511117) (lf 109955995164736) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874296242312) (lf 7896017206044386557996) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 138001864065092) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 3441009) (lf 9076861023945032040484) (lf 10671480971)) (node (lf 101716973740197) (lf 16107462768) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449493) (lf 819754092523339828) (lf 16443449493) (lf 16443449493)) (node (lf 17114718439) (lf 17181139024) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155849) (lf 138546787147792) (lf 140750642266180) (lf 5973155849)) (node (lf 12416630964) (lf 13422362640) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956932425629850) (lf 8265060189303468556360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323415) (lf 8560172030501967134728) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1026919682161262724) (lf 878297596391964716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1144019320927797406) (lf 100066161770526) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892547) (lf 1130511268005314572) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 6789140487533087719438) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 6051207677487115059220) (lf 1138823)) (node (lf 57727112241189) (lf 1144008871808360492) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758963909) (lf 900814488306286632) (lf 13758963909) (lf 13758963909)) (node (lf 15906709733) (lf 1130531059751780372) (lf 15906709733) (lf 15906709733))) (node (node (lf 13422895236) (lf 3375437) (lf 1153012775078117412) (lf 13422895236)) (node (lf 97318524510351) (lf 139646432993344) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 8265060173910305767468) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429645) (lf 138001057890360) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 3473789) (lf 11811815494) (lf 12013723795)) (node (lf 31339772796967) (lf 1144000075715018768) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 9298167918430513791028) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347177) (lf 1152998479547695112) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684861589) (lf 1135014318951071772) (lf 1108004263508508752) (lf 12684861589)) (node (lf 1564851) (lf 10469310492) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 9371954907919625748556) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 1153002877862707212) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 972874286468104212) (lf 2483134469)) (node (lf 7181033515) (lf 1144009973803499566) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 1008916274136809512) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1130511269615927332) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932933) (lf 3490139) (lf 1153022670682914852) (lf 42333143932933)) (node (lf 8781505959783715651726) (lf 1080976071694614604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 819750793988456494) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 1130522266879852612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838659603) (lf 107212987154448) (lf 140753998577782) (lf 5838659603)) (node (lf 135802505339063) (lf 918828887084204048) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 112162400469046) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443662515) (lf 792723703497785352) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966841503) (lf 963857187447791646) (lf 14966841503) (lf 14966841503)) (node (lf 4094074909) (lf 10469507100) (lf 4094074909) (lf 4094074909)) (node (lf 53332555800657) (lf 139654083887216) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358887615) (lf 9076536751577721241612) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3359023) (lf 8560027923010472411158) (lf 1105927)) (node (lf 11068532857727317475340) (lf 1144013272338382900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852041) (lf 1144037459110920232) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 137999849930790) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828892453707908) (lf 3211625) (lf 1062939679261327396) (lf 918828892453707908)) (node (lf 16308953267) (lf 14362632278) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 112161863598126) (lf 1728659) (lf 1728659)) (node (lf 13503584176538450182190) (lf 138004682096710) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 8560262128882793775160) (lf 963870385950048390)) (node (lf 1515577) (lf 918834384642424848) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1008923970718318656) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 1098975075229401096) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 112155286634531) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 900806791724859422) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 1130531058946473992) (lf 827459) (lf 827459)) (node (lf 141304157569248) (lf 140746884251660) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 747680011046158471) (lf 3547567) (lf 1153022669743390742) (lf 747680011046158471)) (node (lf 130304812884133) (lf 112163272884288) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 819749694476828716) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 16845766736) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3195253) (lf 140749300875302) (lf 11745222791)) (node (lf 134702322573477) (lf 1135039055815114819) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854691524) (lf 9297978767246163886132) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9372026984762366017710) (lf 140754334449752) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261056277933637640) (lf 139651063988240) (lf 8560262135479863541828) (lf 1261056277933637640)) (node (lf 516157) (lf 13690830864) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 8855401035659521736776) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280365782) (lf 1044909887320539144) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 30239724199943) (lf 94568939257900) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 10603724830) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 1130537656284774412) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 7969732108252646506510) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 1153012773601722382) (lf 548869)) (node (lf 100617059360903) (lf 963864884028997667) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 8855355976573503766558) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130511268139532302) (lf 1876069) (lf 1876069))) (node (node (lf 2751537157) (lf 3293509) (lf 140747555340310) (lf 2751537157)) (node (lf 8707709976289488486540) (lf 131948912050211) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 918828887084367916) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 129754184507500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 3228023) (lf 882806693846089784) (lf 44531361898505)) (node (lf 101716973625493) (lf 16912769148) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854576788) (lf 1144013269854847028) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129722695761) (lf 1130534364192292972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 221195) (lf 878297595318222876) (lf 127550328799302) (lf 221195)) (node (lf 516147) (lf 15033171984) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 9371954905720602493000) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 8560262102494514708488) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 3391773) (lf 1153003977911222292) (lf 1335435)) (node (lf 57728185999397) (lf 107214061174830) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 11677319208) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1130504671606538262) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3178833) (lf 972874287541846052) (lf 13624254603)) (node (lf 105015240155279) (lf 1080973874818842696) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062970472097415308) (lf 117659287601196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 118759067680848) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 100059182333968) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270019068054) (lf 900819985864589366) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445818464107210014896) (lf 792714907404632072) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8117414155484147122316) (lf 878296495940796446) (lf 9076861052532334362712) (lf 8117414155484147122316)) (node (lf 2056371) (lf 783712101364776988) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 8855446079352376918102) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 6125057699778824273932) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 1153022669609173012) (lf 9463472261)) (node (lf 11745452171) (lf 98966985769012) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 963882476215304232) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130522264732368932) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3440993) (lf 8707745998485074772004) (lf 95118293049483)) (node (lf 131953275027628) (lf 13691805772) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750363153) (lf 918829986595995694) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167116) (lf 1130538759554515012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517546408279781031942) (lf 107214061027344) (lf 8707746009480191049784) (lf 84023517546408279781031942)) (node (lf 135801968418983) (lf 819750793317302288) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 131953610063926) (lf 761931) (lf 761931)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157))) (node (node (lf 15033680028) (lf 10940039198) (lf 15033680028) (lf 15033680028)) (node (lf 12685058221) (lf 8265060165114212745244) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1130481580922486792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099197104318) (lf 96766419140620) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 6789149499130388987926) (lf 2617368583)) (node (lf 130304007577771) (lf 1008906383028650038) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 783720897457799212) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 1130534359494672422) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3211631) (lf 8560262117887677497380) (lf 25840603750411)) (node (lf 64324987412501) (lf 1144031961552699459) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564352149) (lf 117659421818926) (lf 14564352149) (lf 14564352149)) (node (lf 132507192058031) (lf 118757658394704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972877333) (lf 123158389325840) (lf 1153051259327840312) (lf 5972877333)) (node (lf 4362543159) (lf 117653516058640) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1080987063388209216) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 7969822176946659196936) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 131952334995496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1130484879725854732) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 9076870017950147264524) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3408145) (lf 972874286065451022) (lf 548883)) (node (lf 819750800901554310) (lf 1080958479508570156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1130493676355878932) (lf 7047258149) (lf 7047258149))) (node (node (lf 4899282953) (lf 3227975) (lf 6789149506826970382372) (lf 4899282953)) (node (lf 25841409253391) (lf 1335360) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 11543248940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 138005085290612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1225023080250851336) (lf 3342711) (lf 1044936280431722552) (lf 1225023080250851336)) (node (lf 6936804533563976614036) (lf 17046683715) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8265060178308352278580) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792527921232) (lf 140754334613612) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1269899) (lf 918841536836894748) (lf 1044953867785797702) (lf 1269899)) (node (lf 417835) (lf 16912449552) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 8265105227498765598796) (lf 2072797) (lf 2072797)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 738671707447132180) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 963865988708352046) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412634141899923931268) (lf 12214255656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3424599) (lf 1098975077108449316) (lf 1155085)) (node (lf 131403384971407) (lf 1135017065582231619) (lf 131403384971407) (lf 131403384971407)) (node (lf 14899822734) (lf 9298167914032467279916) (lf 14899822734) (lf 14899822734)) (node (lf 139104127639725) (lf 140754334187576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626117) (lf 3539327) (lf 1108004267401068632) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 117653515862032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 12214337590) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153054011597586608) (lf 1153002877594271752) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10551960982613777399830) (lf 89620801388574) (lf 1153056760375722092) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 9371729701549977747484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 138552827412566) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 738667309400621068) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 9076861015148939018260) (lf 10000375941)) (node (lf 24741897609229) (lf 963869287243235380) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 1135019264605519912) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 1130537657895387172) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 3539297) (lf 972867685371658276) (lf 112710479093893)) (node (lf 16107577516) (lf 1144026463994478659) (lf 16107577516) (lf 16107577516)) (node (lf 12396644407632368042000) (lf 11677466670) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 140754334285892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488007) (lf 10939269136) (lf 1044936275599605816) (lf 100615985488007)) (node (lf 135801968320663) (lf 1144009971319816208) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 963880277192015936) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 7969741112153366380552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1335331) (lf 1135014319085289502) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 8855401011470265925660) (lf 16980091053) (lf 16980091053)) (node (lf 15101305049) (lf 138000521560072) (lf 15101305049) (lf 15101305049)) (node (lf 141304358904033) (lf 828739302619283468) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1107982275423682582) (lf 4765048839)) (node (lf 103915728511141) (lf 1135007172595253302) (lf 103915728511141) (lf 103915728511141)) (node (lf 118760746287240) (lf 9371729710346070769708) (lf 118760746287240) (lf 118760746287240)) (node (lf 128108541542600) (lf 101166881923128) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448981879765196806) (lf 3342703) (lf 8707908128071660404772) (lf 9961448981879765196806)) (node (lf 64324987297813) (lf 15033172035) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836757) (lf 9372026949020989390894) (lf 14832836757) (lf 14832836757)) (node (lf 17114718443) (lf 138004682096720) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825377289) (lf 548880) (lf 107757508804676) (lf 3825377289)) (node (lf 3825639465) (lf 139646432968720) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 16912449600) (lf 1728667) (lf 1728667)) (node (lf 140204310421719) (lf 882780298453483528) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 810742502000967812) (lf 1597480) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 138000521592844) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 1153003977508569102) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1153022669206519822) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1135001675037114412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 9372026940224896368670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1130504671472320532) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3424585) (lf 7969741127546529169444) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 138546787147840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939107644646129676) (lf 8265042159511796252716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 17181311131) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 1107986675215024184) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 85764591550480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 117659824472116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 792710509358055432) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10478164998020038606868) (lf 10940022812) (lf 1108015258624950342) (lf 10478164998020038606868)) (node (lf 1548459) (lf 86871887822876) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 9371909871923351961676) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347516) (lf 792711609138135052) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 8707601874500905631764) (lf 2483101701)) (node (lf 3020251147) (lf 11677491246) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 524328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 96768030367780) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3277145) (lf 828752496758816804) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 963882476215304259) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783528078) (lf 139649520484396) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823917) (lf 138001863278660) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733704834072708) (lf 89620666875920) (lf 140753327489132) (lf 810733704834072708)) (node (lf 135802102669491) (lf 783720896249823248) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054346977352) (lf 7896125297933001785398) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 7986896947) (lf 7969669054559328321544) (lf 7986896947) (lf 7986896947))) (node (node (lf 14966579351) (lf 918823944785068062) (lf 14966579351) (lf 14966579351)) (node (lf 4362575901) (lf 100066027552796) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 138553498501216) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 8707601870102859120652) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 7231862349700968775702) (lf 13221666949)) (node (lf 59926403915789) (lf 12080144436) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 1080987063388209192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 138000521805862) (lf 1908841) (lf 1908841))) (node (node (lf 918820095354028164) (lf 3260771) (lf 140748494782500) (lf 918820095354028164)) (node (lf 12148170899) (lf 1080981569252753494) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 109962840309806) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324271) (lf 138003205521478) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 819742003734659206) (lf 109964249595920) (lf 1044936275599687736) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 12080021520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 13690830912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549813) (lf 96766150705160) (lf 16980549813) (lf 16980549813))) (node (node (lf 417827) (lf 100066497314856) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 137997836664840) (lf 843877) (lf 843877)) (node (lf 141304291885280) (lf 972854491232124940) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 7969822184643240591382) (lf 10134610055)) (node (lf 130304812916909) (lf 109964249595968) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 8855247897879028072492) (lf 1679563) (lf 1679563)) (node (lf 7315742763) (lf 11812429894) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3457393) (lf 1153051257985663012) (lf 11745222795)) (node (lf 101716973740181) (lf 16107044931) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482309) (lf 7527091336166825705524) (lf 16443482309) (lf 16443482309)) (node (lf 140203773452463) (lf 17181925456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261038683465875464) (lf 138551552344080) (lf 972885277557784644) (lf 1261038683465875464)) (node (lf 12416630964) (lf 1144024264971190288) (lf 12416630964) (lf 12416630964)) (node (lf 1810525) (lf 8855355999663247949896) (lf 1810525) (lf 1810525)) (node (lf 140204310323383) (lf 1153029265873731592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 918821190502973470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 137998105182220) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 7231862345302922264590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 792716007721582612) (lf 1204359)) (node (lf 31338833174537) (lf 1144021519279570988) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 918828887084204072) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1130533258775068692) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3391821) (lf 828759099465728036) (lf 1006739467)) (node (lf 131403519221931) (lf 139651063988288) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472097464516) (lf 112161729380396) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429613) (lf 138001057972280) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 118759067680838) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 86864103194640) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 131953475846196) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057856689) (lf 792711608869699592) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832345237) (lf 1144003926019784732) (lf 140751984590928) (lf 14832345237)) (node (lf 1564843) (lf 7527046286976412385308) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 131955086458956) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 6051207673089068548108) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 1098975076034707476) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1144009971319988270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 1080973869248479272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 90170355925028) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3539291) (lf 882795691616272420) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 1080976068271767619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 8264961095818015064110) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 1130531062973005892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 10939072528) (lf 882806686732550200) (lf 3691241495)) (node (lf 101717107859607) (lf 1080958476085461008) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 9298077847537477845046) (lf 15101272265) (lf 15101272265)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 963877533244899358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 7527172387765978988572) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 9372081028500401651824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310388959) (lf 1153011673955860492) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 8707601875600417259542) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 100066497396790) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 16107044904) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 137999850012710) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3309929) (lf 1071946878650286116) (lf 1171471)) (node (lf 8929043885775664726162) (lf 14362001475) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9298077843139431333934) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 138005084799046) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870386419851398) (lf 117658683621392) (lf 9076770962947600744504) (lf 963870386419851398)) (node (lf 35737953558581) (lf 1080963973643681808) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1080981565829988416) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 140749300629512) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1466531) (lf 112161125400616) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 10603528222) (lf 4228309023) (lf 4228309023)) (node (lf 827427) (lf 1130533257969762312) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 8707836057283482812428) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3178821) (lf 82468741365782) (lf 1122313)) (node (lf 130303739076749) (lf 117658683621440) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 7527091331768779194412) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 118759068229720) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745353871) (lf 3228021) (lf 8560118003799113007142) (lf 11745353871)) (node (lf 134702322573461) (lf 1135039060579942512) (lf 134702322573461) (lf 134702322573461)) (node (lf 990910679371776148) (lf 918833285130879028) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1974385) (lf 1130533264412213352) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933621256) (lf 878288799225069596) (lf 8707836088069808390212) (lf 1261056277933621256)) (node (lf 499763) (lf 1135019264605519888) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 117661166649416) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280365750) (lf 140746615734280) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 56628540203047) (lf 94562496806956) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028280) (lf 1134993975837982750) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 140754333827084) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 8560027918612425900046) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 828759097989333006) (lf 90119)) (node (lf 127005875364007) (lf 963864889196724268) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 112160789856286) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 137998239399950) (lf 7315726437) (lf 7315726437))) (node (node (lf 2751602697) (lf 3342661) (lf 1153040261929697302) (lf 2751602697)) (node (lf 8707709974640019669132) (lf 131952334995520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 963864884029161516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 138004548419692) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3252619) (lf 101166881488952) (lf 44531361882121)) (node (lf 134702591025317) (lf 16912449603) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8265042163909842763828) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171752) (lf 1130537662727225452) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1286299) (lf 85766403784732) (lf 129749620490310) (lf 1286299)) (node (lf 516139) (lf 16107044880) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 131954818023496) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 8707836055084459556872) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3440925) (lf 6125057704176870785044) (lf 1597579)) (node (lf 57727112224777) (lf 900827139535339566) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369609413) (lf 900818886352863272) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 1130511268676403222) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3211601) (lf 1044931881579905060) (lf 11476787339)) (node (lf 131404458762415) (lf 13422362659) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040681615) (lf 9371909854331165917228) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873101) (lf 1130537659237564472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626131) (lf 3441023) (lf 129754184122448) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 4295294992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568621101206) (lf 918834384642506806) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1085498367919587504) (lf 6789068426640514777096) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302559) (lf 783715955963707422) (lf 9076861061328427384936) (lf 1302559)) (node (lf 1400987) (lf 7895990175650529263644) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 123159664394326) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 792723703766220812) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 972858889278636052) (lf 10000343173)) (node (lf 15772016811) (lf 98960543318068) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 1008918473160097832) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3473761) (lf 8781532974780047196196) (lf 112710479093899)) (node (lf 131953275027628) (lf 1135019267223158860) (lf 131953275027628) (lf 131953275027628)) (node (lf 62127843385361) (lf 963865983540789294) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 140750642249755) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488019) (lf 98960543219728) (lf 1153029269094957112) (lf 100615985488019)) (node (lf 135801968418967) (lf 95661806960656) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 138550679928886) (lf 1007709) (lf 1007709)) (node (lf 68727329415221) (lf 792724803009429512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15033680028) (lf 10603749406) (lf 15033680028) (lf 15033680028)) (node (lf 12685058205) (lf 112160655638556) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 1130493675550572552) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9408965512754617893054) (lf 972874285931233292) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 96767090147350) (lf 4764852231)) (node (lf 95119232770189) (lf 1080963977066709046) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 7895990184446622285868) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 140754334040102) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961376916589078724614) (lf 3244399) (lf 8707836070477622345764) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 1144031966183538774) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400389) (lf 9371909855430677545006) (lf 16443400389) (lf 16443400389)) (node (lf 17114734831) (lf 138003205521488) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825393673) (lf 131952334995472) (lf 1153052358839484472) (lf 3825393673)) (node (lf 3825655849) (lf 131948912050192) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 15033172032) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390102) (lf 8560117987306438590472) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88255274414894044026257412) (lf 131954482479144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 7527055295275178770462) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130493675819008012) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 6051198666989325418510) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 1044931880103510030) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1080958476085649452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 9371909846634584522782) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130494775867523092) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605864921497911300) (lf 3260743) (lf 7231871364596804927524) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 548928) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 1144008871808335916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 135251742646390) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250834952) (lf 3449251) (lf 1062950678941237304) (lf 1225023080250834952)) (node (lf 9002857885867424759972) (lf 17047249022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 112162266251316) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 140753864188020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 1080953531236483100) (lf 1062968266563715142) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 17046683664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 8855401037858544992332) (lf 1810589) (lf 1810589)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3359007) (lf 738671708118220820) (lf 1089541)) (node (lf 10920940896786378424328) (lf 1080959579020197934) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12027736550504451858498) (lf 109955995140136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 140754333909014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740152582155) (lf 3490135) (lf 1107982276363206692) (lf 24740152582155)) (node (lf 105015105872015) (lf 1135017070347386952) (lf 105015105872015) (lf 105015105872015)) (node (lf 15973564558) (lf 9371954890327439704108) (lf 15973564558) (lf 15973564558)) (node (lf 130307900154029) (lf 107762541969476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10537312389) (lf 10939293712) (lf 140751985311832) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 123151745089552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 1135007169977516086) (lf 6510288983) (lf 6510288983)) (node (lf 1990771) (lf 792716006916276232) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399822) (lf 86865915412510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 7896017197248293535772) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 139652339056726) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 738667310071709708) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 6125057705276382412822) (lf 11074117765)) (node (lf 59926403964965) (lf 963869282075697204) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 1144026463994478632) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3162467) (lf 1044925280483328036) (lf 112711552835717)) (node (lf 1466419) (lf 1144026468625399884) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 1135002771931004974) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007367613317292) (lf 10402529350) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171532423) (lf 4496818192) (lf 1107986671322316856) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 98960341893136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 13422362688) (lf 1007711) (lf 1007711)) (node (lf 16443662517) (lf 8560036922513145774088) (lf 16443662517) (lf 16443662517))) (node (node (lf 303139) (lf 1144003926154002462) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 117658213859356) (lf 16980091037) (lf 16980091037)) (node (lf 17248821469) (lf 828747552714588168) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686305) (lf 8707691942095406694412) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 140749300744214) (lf 9597689991)) (node (lf 97318390243469) (lf 1135007169977540662) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839309448) (lf 810742495222071340) (lf 127556839309448) (lf 127556839309448)) (node (lf 131957033582792) (lf 138001058758712) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9961448981879698046982) (lf 3375473) (lf 8781695104366632828964) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 15033983072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 138550143057966) (lf 16443449541) (lf 16443449541)) (node (lf 140203773485231) (lf 138005084799056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972860937) (lf 1597456) (lf 972885277557702724) (lf 5972860937)) (node (lf 4362543145) (lf 918844280247222288) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 17046683712) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 882780299124572168) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026919682631049378) (lf 138549404860456) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325167) (lf 98966650126366) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 828739301008433164) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 6125057700878335901710) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3424531) (lf 972855590743834638) (lf 1335429)) (node (lf 31338833174565) (lf 1135014320024813612) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 138549069316126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 1130511268542185492) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3457353) (lf 8560036937906308562980) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 138551552344128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114897932) (lf 109962706092076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 17181925552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3391869) (lf 140749837828152) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 783712100156669968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9371909858729212428340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 6789032397843495747592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038606860) (lf 10469531676) (lf 1044953867785797712) (lf 10478164998020038606860)) (node (lf 1548443) (lf 900805692213231644) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 8855446073854818779212) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 6789041407241773760524) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 1153011674492731412) (lf 4630585349)) (node (lf 7181017131) (lf 1135002774548742190) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 918844280247222312) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 138000521789476) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3359067) (lf 8560118002699601379364) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 1008918477656555596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 7896017207143898185774) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 972885277557686299) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 107212852920336) (lf 140753461706862) (lf 1237015)) (node (lf 105015777091751) (lf 819749693805658128) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 8265060179407863906358) (lf 15101272279) (lf 15101272279)) (node (lf 16577896691) (lf 1153003977105915912) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819095695) (lf 918841536971112478) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 918820090991345692) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 139653010145376) (lf 17114587295) (lf 17114587295)) (node (lf 141304358953199) (lf 8781388846397831544844) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 738672806958759958) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 13087703092) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 15033172008) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1130504672680280102) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891447050372) (lf 3309923) (lf 972867685371740196) (lf 918828891447050372)) (node (lf 16308936883) (lf 1080981571400237142) (lf 16308936883) (lf 16308936883)) (node (lf 1761491) (lf 7896125293534955274286) (lf 1761491) (lf 1761491)) (node (lf 69826438291503) (lf 138004279394374) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963857191810515078) (lf 112161125400592) (lf 1062950674377605176) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 1135006070465789968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1135019264605519936) (lf 1827037) (lf 1827037)) (node (lf 16443547829) (lf 972874285662797832) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351843) (lf 10939269160) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 138548935098396) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 137997836746760) (lf 876645) (lf 876645)) (node (lf 1157564759124345056) (lf 972854491232206860) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 8560117995003019984918) (lf 11208351879)) (node (lf 130304007577741) (lf 112161125400640) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 98967589650476) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 16845766726) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911367) (lf 3482023) (lf 828759099599945766) (lf 96217938911367)) (node (lf 134702591025331) (lf 16107724912) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832672917) (lf 8855256909476329340980) (lf 14832672917) (lf 14832672917)) (node (lf 16040911023) (lf 1130531064315183192) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261056275651919880) (lf 139648916504592) (lf 1044942872669454404) (lf 1261056275651919880)) (node (lf 1515702) (lf 963882476215304208) (lf 1515702) (lf 1515702)) (node (lf 6510321741) (lf 112163608428616) (lf 6510321741) (lf 6510321741)) (node (lf 140204310192311) (lf 74772159971336) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 810742495423397932) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 1008893184392560670) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 738668408912248846) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 6789077440436839301140) (lf 1335431)) (node (lf 57728185999399) (lf 819750800632234030) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 1008900880973791272) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1130537656821645332) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3457357) (lf 882802294994272292) (lf 5033287691)) (node (lf 105015240155303) (lf 918844280247222307) (lf 105015240155303) (lf 105015240155303)) (node (lf 990904631520952460) (lf 9298077842039919706156) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 59930162339885) (lf 1130522266074546232) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1220629) (lf 3539325) (lf 129754184122438) (lf 1220629)) (node (lf 65424767508519) (lf 10603446288) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568621101266) (lf 9298239976024551850036) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141303419347121) (lf 6789041405042750504968) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684861581) (lf 1144021518205829148) (lf 1062977062656868432) (lf 12684861581)) (node (lf 2056383) (lf 7895981168451274506268) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9298239989218691383372) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653501) (lf 792716007184711692) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 140749300727828) (lf 2483200005)) (node (lf 11745468587) (lf 1144021519413788718) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 13422362664) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 137999715713060) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 882795692287361060) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 1080976073842098252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 100067235512366) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 94568939094032) (lf 882806687403638840) (lf 5838725143)) (node (lf 135802102669479) (lf 11543085072) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 117659958689846) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577880243) (lf 738665111048454152) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100797085) (lf 1008895937332641822) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 7896107269240841109532) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 139654889193596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310388927) (lf 8707610877302113878028) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 8781388851895389683734) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 100060054945846) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 16912449576) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960348811304) (lf 1130522264866586662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 17043571204107) (lf 3342697) (lf 1098968476817162276) (lf 17043571204107)) (node (lf 1482805) (lf 14362894422) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9371864819434403758126) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 138005219033158) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551422750854) (lf 117653516083216) (lf 1153040264211398712) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 12214255632) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 14362001472) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 7231952413996934955016) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351717) (lf 112163272884264) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 774706001621647390) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 1130534357481406472) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924423) (lf 3195205) (lf 140747555258390) (lf 1140924423)) (node (lf 6936768500368374268044) (lf 117653516083264) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 7896026213243641315372) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 138003206242392) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 3277173) (lf 1153022670817132582) (lf 783713206178758790)) (node (lf 103916265447589) (lf 1144046257687216240) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691476) (lf 1080962874132135988) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 237595) (lf 774708756574732316) (lf 1153040265016705092) (lf 237595)) (node (lf 499755) (lf 1144026463994478608) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 9371909869724328706120) (lf 6241755165) (lf 6241755165)) (node (lf 1144050111280234678) (lf 972852292208951304) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811084653856798556166) (lf 107213926957100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 7896107270340352737310) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 738675560569667598) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 8707601871202370748430) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p36082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c06b53378c0e197299ac8ed0db14cce995865ca66322fc46e532f8cba4cb695c932ba5322362994c1b307594c9e1a090e0a64b100430a8416a64721b444992b88a4f05cc86b4431880610c2292c5250ac2149a990c4d70a454c7e39b86290c054c7643f8416a59701340cc92caa63700d40188faea63319042898434a62f06d49714357917e1fea1aac35507360d5a98ac04525ad4a2e0e7928aa627241c4035311802a00440aa530f8022055a40dc8e910350c5e234809886270c5c1c98312a61b06043c4859b07ca1ecc8e681ac920716b428f47678bc61d9c468891312054c2e2d986e70f8148861f79220a6134c1c68183c118dd4c1e1db83b1076631e20aec0450122006c06b415982ba00740ac530586d24c02981c1d7009e07b2980c36f1a014bfe23a84ac8d9f045c09a46cb8d9e179c36552fd8b0a129297dc7870afa02e493d86a104ba4be648d885791ee215a97bc4b3095602a407f485990f6216297ac6370cb94bce48892f191124aea977c62d03e94bb62748572a5d7028406952e98e6e1d62973c7370c521d62972c3e7069d4b8e08b8156a5c321b446f52df9222222495c41e3839e00ec12a81e2a5bb1cdc96752db82620c4296cc0a101fd4b5e05080d68f071e343c587d48eff1dfc2f88782a5ab076410ac65104294b4e19592d1924e21964878864a59f19343db877ca59b1df43bd834d0a414b2e05080d4a59306340c380d48e8713643a152c7911623ee48988faa58b0bd409a52c383b6090401652c18f6e1bea952c06125494afe18f8200a57b007c30152bb8c8a4ae620184328f770a9c3dd86faa56f100c0368434907f20fc47fc8e911fd4ad616983aca56707643278602a563478c3fb52af8b4e12b2956c64f00e60842955c9130ff14aa68f188d8a54f4a6445252a5880610cc047888912221fda753c45d0886375270fcea705ce387a8ecc78723b14a8e37c80ff09594a8632386689073003c41c89110fb9245e29e87da8fdb245c3f688c30b814a7e1da83f8a53b0edc3ca529b88021052217c403085d4a664888888a52f073c0f147958f0e1e5294ac07101254a4e3c383bd0f291ce63c78738a5231004305844f08294a3e13283aca51b139c2b947398e7215ca945c2e70c1a00fc0f252898c16114c32e52878eaa1e9a942c5b707e21f1206cc0d90026036a2a2c5450b814a0e2c5841b093d4a063c685af0eee1f0a93fc18107ba04f40d6525d87aa497293ec7510e96180a93dc3c10d421e6293cc3b70af2166493bc5c30a8b0fec24bc8c9119621da248c4910a8a125a93ac57d0d2a4762939c7ef10651ea62c887a8a4e311ec3c885b30dda1f141ce86848fc71e2c3d387a90e6e188c301409b83ae0124315830703e5026604d801101311f8600787e30fc149be2e187b524db472c460526b921e2082934c3ef0f8d499e30681e2a4cb076419e821289eb139c27a8572a4c707643258210a48707242c481c0800300240009242a4c30b6c1d6525f8b16128292dc1b124b603fa92ec3b707f5496e0118156a4b3244446c5257a36e2f1c92ac0b91745494e08b815a8f8f1e343e352518812075c02b802ca49f135c2b9524d8b1615ca925c65d1076236a924c62d00ae10b2442c8bf1109491e0d88155004603fa41dc9131075491639b878090870b7c1b947eb8fd6210a055c18d01550a6614f82990759490e305865d241f482c20b48b591d222d2417d20f105d49062c2923f88ea127a915d22b105d48f636882baa4771e3410a864f0ca21f1a91cc651042548de37c922ea46b076410a523382360552918c11702a948be23a84b0a45b03f415d522b92462302914c12f025200b2913c0fd047e0aea912c58b09f9488e90885c2a4431e342d986f90f89487e26b85029003241c40048e3920e238a90ec585093d486e2c383c924331e2c3d45217922621fa90ac8e3120e2202455c9231155484e41288c290ab246442a5211a3aa230a907c923122922be46588ae915b1f246b647ef8fde22b2459c87f122622ca906c861121e209a905c87f1226236a8e2c5e3238a2382904c6790d8d23be47787088ce308fc15b466f8cde179433849219056247247ac64d0ef923be490892311dd1fc63f888f4a3e30efc8f85207a3962452902c35924070e8415f520183b607741d651ff847e0a128fec78b079a1b0c3d551e58f0e47928f3c3d323cd47ee3f88811021547e6438882592322092409d1e907ed1fce3f9881290bf246442f51f7881610342b951d7a3ae1c328fac11f0e8a13fa8f9c69704b947c62c086970f3147be16991ed847e0f141d651eb82fe16040ca51e9a3aa21c28f3c2d1065547962c08796a3c7244442251e1a3820ffa467c92d10f30fdc3fac7f510f11f7e3ef88cf0bc5217647b885ca3bf0a5c477885b9246216a8eec1170059476e26b84fea3b31c243cc91d791e2475648c8916a3a706041eb83fb035e474643791cf924620ba8e6c92b106f232c41b51cb924624828e4c0ad0509471e1e28280a38b244446751c387f64706490892310dd46fe1ea91bd876a05fc1fd80b510ee065c415c7f3105546ee08591b9904a246440651b7a36e327405b8b3ea36f02d405e8b7a87ff0ffc1bd83fca36b05fc2bd83b50329171e0c0859d07ae06b22e2c5c70a8217128d9c36507a60ff28d8c685074e15ca8d7c47b0955) (ReplayFast.packedGroup 6 0x4e9a9b2c04501211056022809281b7436406d84148bbb17742ea9335863a0802991c40900a24e3a06dd0cb2646435c0b980daa6474edc06dd0b52146021c03080db0baa175c1bb8319266a3ebc9b2909326464dfa99ac37906ee0b4c18c80611c8639049cf902f02c2416419e833921264d449bf82c3059a213414586fd0e2e21b499a90dca76f036c0b6902f26db13c4279936d217d4ed61848378a73f4e7c0cc81c106f20ddc1f493b386020bd41d653b1a6c24d1c321c1d10c854ebe33986a2a75b1c5c86e53a1833203529ccd3a105950cd619a833b26a14e5e334866f0c3e11b206dc08701b6432a9c9c19903814de626d8572a6cb04048518ff911d70a8493140db91d64d94017803700664c6c85f902f2146126c0cc827701b54d969bc9364a723018495d537991d6186c325939091d7020c86d88eb26cb4d94849537388060c9498c937f268f4d1c4485365a6e6438403092f1122221f49b290d726c205cc44890b5117e212c1bb831926fd4d960308403273242d41bb831926ca4dfa475d37321c21904030807d0c96428c931935f05164de486e88910ce622fc47586db0db21eb437e90e30cd219bc30f87d90ba211b29b9c64927264dca9c7c49b08594dce865937321264e3c86b805f02e642d49cb8376a74b16b42b953a38a36056a9c7d3732126436c8518649271e42d49d28376a71f4dcc84993710806017c9d1937f06320c749c753a3908e244c43f939982da4e629b2d36510994e5e322840306320d049bf9059109a1434436889308694e362008416a6934d2485a538b8c7a1b629bcd35f122f43743fdc63d2571105686c8415271643843fd93792126428c10e90b500be1754865938d0e3a4ebc851821d216a4e3438e866f08c642fc30a90df122e438a991d32310994e36870805f0bba175486d860f0c22437c85f84ef21ae4d8444888bf10964d64947d3a1251d4e2e3fd93792126087485a86050baa19249d6866d21b6184485f846321ae4e8c86553798ff6181432586690cda4de485a926520b24e2c85f8611271a436a9c5c46327394de6851871d272e436a9b6c61521bd4dae0309360a5e71e743e9434b868a0d2c1d647fb8baa432c3fd864b0c92424c9bc936a8ff74e4c86d8611217e183c86f90cb0ff6192c324909309de4daa3fdc06121b6184485f860f21be13bc86b92f30ffa21b4449936121c21cdc3fd52f3811e05cc0b4816f005e4c6c85a9059205e066418486ce8ff7176c2ea87fd0ff621b445f8893109610d49b685070a1a4e2c8494415a1b22cc497993ad21c2432c0308641272617bc3259093043a42d4851871d082a4ebe86b9361112222fc425837703a20c64947c20305160b2a20ad0a3043a42d41bb871d0cde118c85f937103a2438432080610806186c7218e4106324ebc14583e70406211c426891310da21fc4498415263211fc82c86c9066609d494753afa75e438a468c91311a2178a3d0c6c50d921e8494753af9c863904162837904ea099416983ad07d617443ec49178f3a245a9d6c61b0c924e429d5c76911f224064888900a7530d041bb539b8cde4e8485152f3a196018420190db272e42d49cd909303a2191497986470c9243748708673010a4ea486b936102de222c817891311a20de42f183090e62437a9d4d0db0c8e4374339864921c219140e884032576222c48988d110fe178c9bb873126a54bce9cd90932146191497990d727470ddc030831902d205bc82c902f068243841bc93610a160c2444890df117e1cc44858768a5e74dc49cd909300c24e8c30f90bf25e6100c20b53a791164aea9d2d37100c2100c7218e4106820cd419d905902c240bc1bc8301075a4e7c7d793a30c3e42fc245841525e74bcc43e53a38cd24e8639090e2a73f01340cc80a304c6034a9cdc0610806076432592650426416419f90e12632222c489887f27364e760b490d6a737100c9b8816127334dec8175397a1960184201807d043a424c85181d90c9608449af82a1051643747fc86730c7a10cc448888d117e241c47588070db203b437e81a70cd219bc871861f08da17440e452bf83a2017c321c643257d4e5619f8212a727186c9c8d38d0cd14e3e0b69059205e146c929538d8e36438a9c5c781069a41629c4c61f0cd94e1e2009385806e105a9c1c24707594aae955887ea70300dc992537f83a21914100537d8c9649929bdc4f126ef105c85f5373a6e641649bb833f02ce42d29bcd37125494dde325937583b2084a9b9c64b03b20d341095371806e00cc81784f1217d4dbe01992a4a6db100c0e88645040210d418c85070f014dae865864503a2435c03090e126c2224444488bf1222212c3fb8201011e0c64192816f006e416481790bf022e48c40ad81b509d2147a9b4c7b70c8a074420192cf0efe17dc28386fb086a0a2c9b3c891268e07fa9b2c86d11264aea9b1c17321694d8620186410a1610d29afc2a324c54d7626b8528a6b7074437e82cb0516080c9acc31906ed4d5e2e8853ea6ab0584817535389de437a9a8c27304c60eb299fd33f0a7d4d3e0b7902ea69b050421a534b882e485c445531d92264c729a4c16720b14d1e45f884aa66322449988658a68b4b7c43e534385164d0637e82caa67f1744871533d8c9a1edc967933b8bee1bea99cc27726714cde99b865d21b6182c13b90bf2673)) (q (ReplayFast.packedGroup 6 0x424c0ec8229216a428c87188df20b1021606d8f3f2196112c02d82212126076411490b52146021419e8079041a245c4468907100e428c06d8f3f00b60884849807903b208a485a833d041a0a847fc829f0516390c720815902b6069c0118015023603b414c81011f5e4d440cf80d2810b3cfc82c939d01b63cfc02d822121264164871902f2196112c2018229216a02142ec931d867e0dda98dc1d9067e194410752f18272039a962c4750955084e0ec821304220cc414c50e382c23cfa20bc1d926ed016e79f80db00b6112c86542918802182c20b405b80b6141c14890d71e7e036c86584030c6e018421a888b1122244c45f887f11ba4e8c86f816f205e036c27c90e3217d016e96280db00b6438431a829121ae3cfc865806126c2224445f88dd25124e8c9e690bea58b3cfc148934f21ad016e98e92f121463cfc7218e4106824cdc817811724a6056400d801100b601d40d990cb1ff24f6498d8199258a4d4406953378522435c0b78f3ea63b4c7482c5335a3f20fd298ec29121ae05a479f531788064ec2978c29121ae4d8c79f52ed8332072a27bc4f725d9496646d84010c164c72871c60b270930e60e8820089cb074431c93348867182427242919e7e432c030829101b618dc20184330a0e10d444489110fee224445f88dd1096428c7218e4118724e8c86f90e30a4e424c0e8820103fe0c64145837306060bdc2e881c9036206cc7fc83ad05264c6c13190dd0e320b2261ccf3f2196018414880db0c6e100c2198507086a224445f88dd20b24e8c86f837906124d52219d0cb0866424c92c8891117e237461c5259a7223cfa61cd31701b510ce86582910866416485181d911bf0cf403c9265041a193c15084ae8a4f0cf41bb4433886643848658f3f00c2100c06d86552632144c44888bf187223749a9846e8867432c21993a9052114160e887fb05264d9a219d33f20b10a4679f806127b242d414890930866416479f806101b618dc851816d205e141400d801100ea3fe4978931b24b24cda282c11701b6149c426886d11be4db497a44339e7e018406d863708061414426886d08650a4679f806101b618dc20182910a0e10d444888bf11ba4c5e9d192f509cb437c30584ef217d0a4685a8f3f00c2428c7218e410522416403c93d710da1ff40b6902f022e4b8c98b815b07d206c41a18ff9263601349a8819901a613b427293aca7bb1edc3bd531b9f5e4c6c9edc101011d10ce4498432842b01e40ec834d0429245e1518916a7b31ff443693d79126036c9eac63725714f4e2eb865aa7a3066409a53cf8c124f3627c90dea79703d401653c98b06174a9d8c50d08694eb60528572a6a74d4c9d1c60925e94e5631b932ca6ef19449ca533f9e7e036c32a8161205e4ddc99f539b8cf615ca9ccc26b0759483e2008037241d4dde278846ea5c31ff4970865aa1b31be493440dba1b2036c21b939a920b13942b948e78ce61b644738907120a1da29b8c58b09fd49be2cd926e8967063c0e044af895e158c25953498c2a1d22947c1a702ad129625290be900724444014867920e239a410c1b102ad149e03693a2894b012c04943fd9246219c1c7433b8b161292148d0b502ce3cfa06dc0db00b6436486584030a4e0a44038807300de41648498ff90c8a428c18b90d70a1a10d444888bf109607441bb831904060a2c14993ad05950bd61b882f506020b2c153829d07590a4686c80db21964d2484986451e7e149c02d833b21460a4486b928f02de224481788bf12160de41bb93a906120c6487090df0a161cc43b44291a1b23cfc9b8852b01b6149c9a490932196191419d90a300ea3fe409b81d106b6100c02d8e431c820de41bb93a905a60c6419c9377023e0c040bc83ad1042243c4798873118a0a4410193b1108d0a4629590a321b2390c14582910526437432387170d021bec2d987c30ba21c2c1fe85c51ac94dde32281d108064e641018847109a244c436887f11261fec86e86470e2e19a4302861f26ed4e66145829321ba191c38b8669058a18749cbc3c506294a3e86b90cb26c21fec87090dd0c921c5c9cb433b9e7e41642938161205e4d2403d90cb212619140e8840300b6428c1bc837705ea0c6419d8435112222fc425928e8677149c1bb83792196390c720851321c20cec9cc53c78b4e174a9e2c1d106320cd410193c385160b0a9ccd39901ee0a6c0e083c707594efe39b877aa6933cfc03c905926924e729ddd3bb0ff54d2603c90590a4e432c02d937102c240bc1bb8403067e176687093192762222a293c527216a01c482c83170bb1149e85a90cb1e7e4d24293537b8836035240ec86d10394d2685a805b269201e48499371080605b481792f1122221f49bd53b1922621fc9bdd36d26f54c9e2ea92b88a0b0c749bf45018a02156428250db813a4efa3b5c06d276117660b590d681b7432c20180db1e7e43649e293c320b24df4849806d0c8a0264234846721ae42fc0488015005e4c9c21a888b1122244c45f887f12164c9420b90df0bb2184486d837706320d04870876b0f5a438c38d92f2a787026423490d702ca4f0a993c5070a164c9c0ad53c5a16a026423490d702e24f0e81793c1808e02429dfd3bb26c14e8e9bf864306324e8c87053bda5724eee07493b9a62622329dbc6490cd14e9e2b485630a3d4e3e43f891300da) (q (ReplayFast.packedGroup 6 0x22a444046618cc2175432f53859f3a14347d8537f83a20c74272821f0402211c2ed87e0a6fb236432c53778c4a48e29b9c7210cdd4db62db81bca6d711e405553699c7a38fc2b9520587ce4812830c31d063e4182402c06726a64d3c46f864b04220a2c07688052626485c44692b90baa19048648fbb26cf121c94d534f80ce3e94847934f013a039c993c8052626485c446932725354d8e0818fa6a6b71f7443e5355a512039a9a9c06724ca223498980e7013a3e9a9a7cfa5090e423a9a6d20b265d4d2e997860b0082236c9a3d21727194cfe8e781aca66f11f4258532f8c16196a98fd26526334d1c95d530b8c36199a97dc48725214b3601c9287890e104a923d24724c949ee312842ca4eb00e43f052678ac215a4256525b91be400a923c893109a07fa91dd0a7043e422a8f9c2a323e3193c10851b18aae46c28f3c5a725fd46c62ad84aca14719349b447a18c461e82491c651259924663c392749227013485146438c72190a282c63d0a0924461e092fa921f01d4923490980ea496a483c1d9247523de3c891b091d30f048f948d780de024243fc07910fd177603485dc91ab102498f48d380da4dca465c40326311eee38c87ba9193073c93348bf8f0e49ea45ec78b250d06560bf8194835306040d441af830206ba3cdc7870f35079e0e781e683cb073c0f2419782fe065a0c8c17f0321064e0bf81928823100420844138802104a20cc401083122ee1ae91e6835b06040d641ab830206aa101c1d1040510d6201843483ff07440ff47b18f121ec23d9c7890f651ebe3c487ae90f71e1c8f847978f0e1e5a3ccc7870f311ed63c487b48523114c148482d90f620b240ac87b1029214e46588529143232c464486d919622823f4c86d0fd1202643688088ffb21b43fe47e7917e1f9a448c8bf1121227e47b889e912f23dc44b485191ee2142408c8f7102104564878114912b243c44a4861921e2182427c90f109d205e48c88168fcb24643f2489d92322272434c92310d1218e4918862917323a448448a9920e22a211ec91304791ffe48987fe8fbb24443ee45e391ae178a45bc8d50bc521ae46985e28aab22f42aa4869916e1552429c8bb0aa9205e45c8554871f21ac1c747e590d20e3a11ec8530479045640b8114801f1f9400747dd8fba003a3f3c7e7001d1fa63f4800e8ff7019c3fd52ef80e24d9295dc06d26fd4ab6224936aa517075c977528583b24ab23a1c78f0e85078e30981e2a5031e34985526580da4aea3d4c78b0f514926112928aa3fb01e4932411d83160472124c1db04911f063c687c08f871e343e147c58f1a1f12108c1d90421083e0ec820e834b061c0d241f583ae07d20f9c1d703e507be0eb81ee83e3075c0f8420d83b20832342c7910d091e9e3c587a68f4b1e2c3d247a38f161e8a16ec1dd05b907b60eb81ec837b06240de47ab8f161eaa8f2c3c323c910b6204842c91bf01e446f50d98b66436286bc07926f923ae03b88eaa1970fac94050598f1a4a127fcc409249110ce2c891fc81b7019c0368fee80b7016c82c80710122036c86b843300b61954025853908d510ce865843300ce3fe402d9059264701c40d8932301214cb626b851ea64700540ab5289900621f248bc453122d49162eb86d892170d0492242018c72074448582009e7f01c479f428980e60764150821085070a0c1ca8288a3df1bac39350598866416403590caa1bb1bfc32c50d78132016a85ac09d01d10a460208290a147066409a802301a5129633c86c48867016c06d86550866129482c8071205f0264048804b08d5390e0238e4180e20242252c0db219610cc86b84470c6e100c02d86550a1a059421a902f112222fc04c88dd08d612949e78658894b10cc86b90a301b6432c31b8403088e143421a8891117e212c0b590b526b61292444c625264510ce02d8433100f10dc04c4433900e10cc06d90cb0c6e390c72090a306ee0de416990dd0cb21bf416583e71111437606d93952195222616591ed059921160e8863708064bd446c8911108a22249a68200a17f0b2c166909387ce47ba403d0cb00b6036c85a8807086e10f485f804b09e240bc0b1929520b1201e06d84a5216a087c21990cb0c6e4cba252c807086e016c849807301b6432c21e84a4900f424c403805b205e011c7d7c073012121fe08b9288900f016c849807301b6201c86e888b122621fc9b28faf00720a4485f90e18096024286ec05b2656438403980db219618dc20184352632141c82c833d21b9201e85a817121ae058c82c805b100e432a219c43301b5201e85190df100e42fa995c073082d2136436884ca63b1edc3bf44e5843e1392954c3ed03914a261a6815aa4b30cc41d6523988ea1282871c64d27b9437e02584652529437602d8f3f82b600540484917808249649444643843e190c485d2a90cb9237e0ec834d2471201e02d80710082036c30584032696076448b87fb0422193c86e45d9a65a196a042d32b0cb5016e79f805b00c2432a02dc0db1e7e016c110909303b208a485a90cb080618dc22580850a0e10d44468907100e176481788df21ae05a40439059067a01e491881b1041a069c7fc828b01d9237e79f80db00b608a485a85d9205e432c31b8403089602142838435112222fc485822121264c7487084f321be1cc49ac87688bb33cfc06d805b0442) (ReplayFast.packedGroup 6 0x415c0b590b281cb00f403281d100e24c7204fc099086e016c04f80e51bfe38047f78ffd1ff63fdc9f0846501b63fd4305938f25f63e4c97781391fd223648f1929909ca232c7f99003278a0dda163c3eb075904e65bb86590c863ffa072c09f013210dc02d902b08d604e42018067058e07449f0926501ca222c4498103242e213417a90c31f660114977936520b6006c2eb90ed04ee034c0cc90330082044c3f080e104060c6418e8377216d175e242861108210bd603382c724ca4a6446c888d10ce222c90b93e116ee0bd42eb860b0cb21bf426082cd252209dc02090f5206a174497645d7a18a09dc16682c30dfa1c4c1458659218e175c9c542f580ce0b1c932929911b2222c90b810327c23eac305865909821042163d097211e18dc30592b911164a6490b88d925f62ddc32c8fa50c864262072c13900ce10dc9f092651116223444987ff262622a442680e505ea430c82d85bb1f660b1c076813d04050b1e145829321de0b1c87684852682133a2ddc09d007a121c07380c1099a069c0c785b903850bd621b813901ca499494c88d9111a4c4c445921727c2019c5bb82f50b7603b4145829305962cb437e860b0cb116ee0d390610382415445281990082406a17ac437273a418417a44958dfa0b32072d26525322364449884d111a4c4c44593e103a2019c201807125de12540728b7705eb039c076809d05160a4c7da8fb70e260b2a09cc437219e424485e863900ca0bd430590b30272040c7d6866111b24d648f1820305160a4c16590d30e32435209cc4372122433c85e905320ae418430580650c7204e47d6866111b6236490b880301da039c145800305864a4413b848521a104e603285bb02721fa2829d0bd212201940e890cf00e24bbc9478faca05710dc0258465212a439486693e100ca4994446929901224c4c46c801b16ee439c99c8fb102060274074828b05260b2c38990e8965b431486382c784ee1c4c16348a5a0aa4174948827708fe0572072d21700ca07440d3815702b24b8c0888319040603943f088a51f5601047cc48a5a5f600e4815484f8e320b2a3f4c40100ca07449ad466196ee196486886438dfa09dc16645bb813a4d5497d42f58c16087c32e88db11b2485ca0192fb00e24d94321409f813210dc02d852b08d6012c04f8fef1ffa3fdc9f080db1c823fa4286843511264a6442688d916ee3ffc2728ff31c0237fc0b28fe7095e1c4c165828b04060c6417a409f813214ac235804b086e016c04f90972122019c31b92b9253223645bb90991c82413c2dd81031f4a09dc24d815c8b774244286807d165a05ac115884f10e60ffc5b2409f813214ac235804b00fa016c9f0866106b6027c8678091003601c482d850d045e040c7d9816520a640ca117cb2d16ca08bc427887307fd125603893651f66027407381a702ae4b8c088903300721fa204fc04b0132024400d8071086e016c04f81030b7612540b288a524ca143444788b50a6922967d690532059125682b849524ca181c38293308b77016c08185b90992072c2dd92652532236432c86090c0e12540b288a503324ed47dc48a5a06a4ce47cc45bba0ae3eb40cc81652059027e1ad8065081e10dc02d88a524ca22344499299262622a442688d9013e134437e870505960a2c07480ed0406027409e84959f3a4ce482e409f8b7216ec0e481a701ce03b404f809d05160b2c37e8659099e181c24a88a30fea0ffc2978b64914b10dc82b884b02ca40b44528fad20a706649bd48a580b602745c18065028204fc07388032626229442484d12686080a5c0d1b1278d212e82b85b90392072c0b2902d0b6a04c40de83e906e1198604c852b08d6012c33090b7012201c48514661813214ac235804b012201c400d93e1086e016c33090b320a64994286888f253222d446c884b02063ea499c90b916ef181c3828658909710dc02d84af0a6a42ec38c841b170212f45bb4661a7c210dc10f884b0cc1500e03291e3253213949329056a80347043da53ff831e072a9fec1651f314fee18484faa51f100404e92fb007a4a3c43e531d8802040c04e8487251e21f4209528f90061f740738111251d428e0b5905aa0c7160c27e5061827e2e0a82fc4652179234e84580632142234c282931f215e42ac18c931d2161021695c87030109212e03184e51096224493293dc8cc3417c21b905724ca4a6446c931f20c20c64032905b0cc21bf48519062a66718dc95c860b26654fe6020938ca7ef11fc24280d7265f09dc87346439f5a3e947d580670c6e4994282860b263e4a647db8643063223647dd932f0dfa428c7de53f5834e039a9f9c47525054d6e04e803d26b54a26074928908254fc682b90551f3a019c04e8487264f4c9c07453efa05605948605345a14e427c9a28fa6825704ac08e53ed8c12197297dc03d25f54fae852816520514f4e2da83e90379417e82d904f20be0194149870303fe21248f1886711b24f4c36c53e987220d62007c00f01d14f9e02593e58c3e10b29f1c6eb095d4f8631c8645219d4f7e324866ca7bb05ac86653d980824c929ebc31d263d4f3e16a811ca79b01cc04a53bf8c924efa9d8c2d9023948ee91d909ca6b74d6c97d400fa626003a9d6c4fd0ad2127a9a2c03d25f618dc9a253a380e647ca9cecf9d20b6415c82a863700ce00f49a292faa723)))) (q (q (ReplayFast.packedGroup 6 0xbc02490f30c323ea2144d38f2719025604a9163013210dc03788eb05120a848d38631041a38c48ca833d1fc2422403592b91116485c97d91a0812b02546ff90f3103701bc40d4dff844a085c8d388eb220502560378f931bfe46040258465012937fe7c988d7013210dc2349195234e468431b8dfe9f2701bc7cc904d1f26469c47591031f4a460402088d7009243cc30c8099086e3ea69c6938f23293e96025846701293e4e7c991a51f32413448b91811f3b01bc8704f9980de4f027c9c6310c720a248814e3180de4d926ffc0451fc213b438191a9120b46b489982a9109d234e021938c9037012404848058c7208840ff4641856247c2276d34d25f5002e2768904800f001c7fb8007001601cc04c843700b60244017804b008a3fd47c984871fe247cc800863d0c823ff42348ffb082621f494c842f01b6142c92d8fe88c8318f438181118c16027c97d40db80d64c5a003c00b00e6026421b805b01b6192c233821105164d94003810326c602447d68fab103600bc31e87fb1116223490b886708264e342609244800f002c06d807326ca192c108828b0132119c234843700b6234c0338007022219047d8809d090e00f4993464180e6192c108828b26ca04440338641270a3e74218888b111a485c98980e902ca000c7cc93251f7205ac9da8fa88c83019c04e803d01d24fc4989850d111a10c2088c067022237fc9dc8430800f234c033805b0016036c03993650c960844145809908ce11a421b90d711be12bc9af80071f6243ac04e86412779001e0338e311f4a4b8c0d38007100a4c4c01e888d26c23eea7d2cfa51f5205c47cc4fa580ce3e92718c0671f56436c86448d38016036c03984af26be4282088d0c10a1a415206dc0db00b6002c0398099086e234c718846502213ede13584118cfa10427d9c5c1102e230a7d2c09d007a121c944411180ce4d949a240e58ca2084206dc00b013210dc02d8e310a56036c08880e5214138f60cc831281cb01cc8f9936521a63eb4381810301c938c60058073205d380616d87429bff41547d5806321692cb6123860281db15842b484b081d714bc5c1400781da001c07548d38016229e03991f3095d229619e81589097159c2b884ac903701cc8f993651f6d200e598836916a9190e2da81bc89371a04208c0a30491044686784692199039697d848701c9027e90586588017027c7f8809f21160264005846708d210dc321805b24ca222c90b809f0222429484f905109364d8c0b2816b008a4d94814909d003600740cc93a1026a11fc18490ad0c2a104224dc643013e016c04c8437022241440058469214a14345c1400b813210dc321805b24ca4a6446c8893109a222c90b864500ce027c853811120a2139484e800b26c601149b2801b1006429c21b805b0a5611ac2958b772152126c9d093ea8017027c04c84370c86016c9328893109a429c033811120a2139484e888b242e002c401d0a508ca427c30590b10ba24fe41bc81cb026240a2005c09f013210dc321805b02224144286843724ca019c44788b51036223498988d30a6a1fa40d380ed01ce07e400581448fd316e40e44111a4ca222c0e88067080601c4977936326a63e9c0d3809d25c6055c814811124e9190e04f90a08baf191c30d870f0cd116ee1bb90bf06f113361f481c8863b121494840e5a722133a06dd05f2199027e04c843700b6027c234846701ca37fc7008fef1ff63fdc7fa80db0c8a0c747f4850d086a222c90b81651fce05ac7f984cd273e3e4a266c03d250d0c769778e411f2600bc17ac487271e104a117d265254e1332072c099013e119c234843700b603947188e33212242548478067045e413c2868431111622343ff931311520bd47d2816b02ca42349cf9026845f01c49778e411f4a0054017810302ae069c9a740e58132027c234843700b6019407292651116223490b87ff262622a418e822f05ea3ec4022936500364fdc2dd819901a609dc2eb84108b7740c42dd80410e3a4a6c2ebc61121cd16ee818804125360b34308932e85eb040c2dd422f80b6026421b8469063a499444788b5111a22a4989888b0ffe485c322806508ce1fa411781030c86011c048801b05ea4e1429a84c90bae3ef2321c05b00ca026421b92651116485c3ff888d262622a444788b5063a19143f4822f0206190c401850d02ca14d426490370baf1c846d4422f80b602642348655086e01f42dd85d7008e024400d822f0332035423f84cd0b724bb2117cf9d270a08ba2ebc0990caa10dc03e805b0c86175c401d01b0082104c23f848502ba09dc82e4643a7fa190a3f4c893109a2234454931311161ffc90b806500e24bbc7208015005e056c992831904060a4c40181030fd1200e99285bb0fd33ee47db861d0cc31c5c95046439f3a4b3480d431d813210dc02d9265111e22d4446931300ca119c23490c1063a040c7d592ef20aa143429a85b925da4fba18ec09908ce11a4860865500fa0c7482a85d78a1a08be0b5822e863b01c49778e411f56005404e93f502ad039604c809f08d2433471f8e3d01ca4bbc82b93dd216605949cf902c85eb066406980d504ee04ee2c5813988ea1272072c099013e119c85e840108d2433403281d10caa10dc03e805b1f5a040c04e803d090e039409c835b20ae016c117884b099a229c09d87e08273) (ReplayFast.packedGroup 6 0x4432f8717234e08a4113916321e60cdc198826d075a09843f0c6810491197e05f82a30c9e083c32f85e70df616cc1f5884f0f85197e05f82a30c9e0844008820f00723e347858f09058a469c114822722c643cc19b83311ff50b1695080be84f302fc151864f2032197c8d38717232a1f8413c87f910764a8405f871700723e34302862121e600d494b824b05891f8601c8f8d086e10fc3f0866a8cbf406401c8f8d0cbe3fd413cc0391f1a01740748fe104f243cc01a8fe684f302fc151864f00723e347858f09009e084413c807922c6059c844465f80723e3480c805d00723e343fb9299232a112c9ea45d99fe603a6018805d27b502fe07480391f1a02fc0309194817f3ffc01c8f8d0bb23f8401880bf011e041c8d040e99ffe46a407491a70c6602fc1ab88dd23421c0c32f5003860e07ca800c0310c66041c38192e1011d3ffe07491a71ffb00e47fa8f8c8bb303a48d380391f1a17647fac45d23413fce1ab88dd0cb93fbe02681990d9e0b7c24a938c9fcf023c7ddc105234117662ec91949f73066408b83050269176601c8f8d00c246a407491a70c6602fc7dc802f00a2013c8c090f30c1617648d480e9234e00e47c680610c663ffc07491a722661bf405f88411192092c1664fb9a34200e47c68061235203a48d380bf010a181430690f3051244ca042c63301093ec68798619271903a6074913289cb00e47c6845b08a213948d2484d83324baa424c6210ff70c140f9461785d2185a31fc6192535185e30b81e4867318649b340e99fce03a47f080bf235200e47c691a1232a07fe31e8031020e4a92074d1a100723e3419c916301d2440c4759019020a3eec7dc80391f1a23ac80c805d017e46a40ff9181006e023c3fb92990ff646520ffc0391f1a13c40b6904c81d3458c05f91a900723e3402f863f109a4064082829303fe212498980e900060bd4228845b02da46047d891a4909b458c0508fbb232a46a431f80391f1a017c05f92b927ae224c844884d036201d40ff828b01fd3eee01c8f8d088a465219cc3391fe6440a19cc0391f1a46847f38fbb04de43cc01a80bf23523c2c78482f5203202847f79089036201d41bb837901fe0ce419991ec8fc3187c8c042f58c7e017c0828293011e4ac40ff40bfa35200e47c680bf0fc2469c7f382f51fc2013c879821904463fd217ad1330fc2469c017801100723e347fe9103043243cc02b9181232a0bd48d04fff91224ae27fec0391f1a23ac93190190516017404e8101277646527dcc17323491f8600880391f1a088411482272206458c89990f300ae014c0279181209a3f8422b919500c21f84844833d041a0a2c1509019013a04049dd47e1807205847c640bfa3523ee47f087e1017d3f9e01c8f8d1fce46523f0c039011a3e32109c451234102fe01c8f8d0062020404380bf234e080c87981cf0432088c881913322c623ac86b9019211202740b08169209a46942789181080246543fd888b111a1f8498992f0840700e47c68f0b1e1218840f981f1078a084c8448203220608748b1913304c23ff2101c07904053ff610990891e163c2417983ad06720dda109c0391f1a059c0b09163060a413205fc0391f1a021c0188f0b1e12088411482272206458c89990f30426007403c8077232a422480c8161013a1fec826888b060a1ffc0f681350496063c05f421384da084c2f281f303e20bcc1308299075a0cdc106426d84da0bfc0f64ffb83e607c417f8ff784c20eb27dcc0391f1a3ee487982270432088c8d38ff5a20644cc8b18ff3a1ae42247f7c0391f1a3c2c7848161273e41327f4c0391f1a3f9e22291a09f770b3439091ac9f7300e47c68fe722c63ee488182211f753f9e01c8f8d04523eee89991a704de3e927dccf0b1e1244cc13cc27904de07c498185e50bce0bcc10982990036083c1248337075909e617f82789f6313c48264fad8c5607ca7d5c4f1062537fe6ff88da9f530f148ff4fa58c4207c27ccc4d72749245e2c59238914f010c30c938d05ce125644387eb03c900e601c913284f309e40f642038c9618849ba821103e6424c0f840958c5a07ca01cc0392206025445340658c5a07c201cc8070406413401c91a700ca01c47d29181008246848ca92651116485c9c684130c0a186424390f31fc20124144c26f03e101968448203209a0a240b291a480730a248d28203209a00e410d90f3009239040b29088807318e414491a5100e025480c80650406413424a90f300923e648b18917230218b40f8826f1fc2027401c8e412112044c9bf4f99812a4064101904d100e12548798065013646ac30493590401125631c8065007e18347cc88c90496125446c91e3278607fa24ac4950cb53e6631c924a8513201c101904d013211942349181232a469c020860b05113e4e0f290f2840746540238faf2206080c04c44e589e24602101c203234a11948c08469234e468404a901900ce18dc21b92b91116485c97d8fe11126213402393c100e2422427291631f26086c879826f060a07b27c9c0670c6e4ae4449884d03fe14141458f928407011c1018e41211137fe41d81e4840746540238faf2206025480c80630c8a37fc04c843701b6224c4269359012a4064101828b05263e4e16591a90e3246b26ffc16b22c50256037809521c2460204ac06f012202548818099086e)) (q (ReplayFast.packedGroup 6 0x2c4090441980a638440248dcb0316061c0c481611c46055c29d81c480b3157c2b8840f094637ac742848b131a0e5c1d3828500b201240298dcb1c2210640b68e6a88331064708830725be31c220cc40f256101662af8571081e128c6f58e85091618444c6802f072e0e9c1428e351082372c02c84191b9638d42458e6b0446307220cc48b03122f843088419110e1fac0f1808d0432324472990b91c4604fc0b48c990a7239f2420ce35030e2e7401780471c22048c0f3888510814b86025804709f9048609087dca5bf061c0918b9ca563157c2b68502a2670cf49884a038b3a44ca442c885083126361cb83a7050a15c42af8e851bd626342508e3504aa4ac42448e78931b37ac7428397074e0a142b8818b030e157c0c681d724a200b42518e710916280c4c680b512b54b4621b92dea59b0f5c1fc52b1831606345008a03005922f62c683c9117907be18381eea52f02f40cb52918d4e1acc301528f881a1482946c6250c4613ea944c0fd27c54a1e1e9832724eb0fe44328872a4b71e4492cc67f0ae549160ed81d9056948f62bd8904a45705240a7802ca417135c29c84fc83eb0c2c0fa51f1848a0aea8d6c40908161272358c6b10d4a180a3a6c74d0ea6180a8d5c087021d358e2cc859b1ac546a61e785950f161adc23a87ab234f4a3424e51a58af643bc90985c0a34317140859195902a23328c0c0cd0349458e2b485630a4544ce0d7825fa456170212dc25f06fe096a881d1cb239e0f9486181af0da2037425a50f389ae16b429c89030a421d6c09b930ca1df0efc05a8196a1db0fc43ec50eba2ee3e0421f9184a1d310e42288f6090a71e1c42950e7879e1e9a848c595212143961d9909883eb18ac0fa42bd8df20ae615e839d057122fe2bb8fbb117d436e35b849ca1ab1f3437490d490a7214c3cc50d587de1f12869d1c10f65434642d8294a19f194410750cd84662442864c4df0239431e03b820ca18b1b4c861c3e50b461ed2860c47d015542fe31381f09ffb047c7fe45f18be24cea85ec57d0f3142e619e80792461046639f8118a16b037491e50b3a16244d4854c62703dd428e1c682eea13308cc12e50958d4215f43cd5091879e4862847c57d117d422636887b48fcf081497245e38fce178a830c76f0eea1aa635a86a90c05417e1ec87b2a0bb188c36247f78fee145a7dcc8ef0e1215347dc88f0a0570f34815505b8da61ed282bc2d30621214e429891ca0ab204c3cb5053a3d21e62827c5870f4d4136320848ca06f0cac96887b2a057161c81550358c9e083a819d1cb0f6940c616c902f89b60472816c21921f140ae3e78fe0a04f09fc80dc62703e540661e185810d0e1e627ffc4d70a413ff63a283109ff7047c1894ff380ee00b27f4c6d311dd3f9e26089189fc31ae490c4fbb923a22842de48ef91de1ed27dcc89d09253ec61f287b3239a06ba7c9c64d0ef53e363b28da8920b048c0ca48af8a9a124a436c4e30ae521263b287b29087050419547ff891e227c41447f7915e24aa320c86d1239177631581ee8bb3246c44f84928bab188c3ac85f70d89139602981ec871f04dc3ad835286eb18840f742c5902220d2136c3e724b20afa109c621009207c2101c07523b9046608c82dc817f18e402f8805040630e201cc039120a02fa101c2d107b60a5c42e838e818301dc320403980723e341369103058a030410c84e500a643ca060c0c1042600e47c6901900ba080c8c080370bb2023c3fb91e304da440c2ea8c3906320dd48d3860b06e6030410980391f1a406402e8203230200dc2ec808f0ff220ec16282df060a3e4a1bac26d220600e47c6901900ba084c1019181006e176404787f723c6175461c831901821fe441d82c51fea43cc1ba861905be07922eac21300723e3480c805d0406460401b85d9011e1fe490b85d5271903068b185dd042600e47c6901900ba080c8c080370bb2023c3fc87ff058a063c0cc8fe1013a030424391a08bbb084c01c8f8d203201741019181006e176404787f9242e0b142ee80531f61177610980391f1a406402e8203230200dc2ec808f0ff2485c16285dd1e1643cc9c6830b0c2a46aa2eec21300723e3480c805d0406460401b85d9011e1fdc8f187f9242e0b1413691030d9e42242ee938c8bb3406401c8fbb1f19084e10191810072084c7c64203858a0154272820309e24692272c2c504da440c01c8f8d0432087411090f322c621248d34203858a406401c8f8d2342041427285d904063f84162805500723e3480c805d011e05a40b980352112458c7dc90f28bb31fdc94c82c504da440c8d084e524ca4652101c2c504da440c80c80391f1a080c8d382210c7213e48d586091086469422f85d8908713c41624203a03200e47c6810100620b1402a826d220613c48d291950c8a11249528219040643ca330c04f03e10b16162904c8cbf210c0f242c580723e3480c8fbb058a469c01c8f8d04da440c1108ffd0c724dbc8ca42c5a26600e47c6919504da440c33090f3043200cc80c805d1fd23f9c05f87171fe602fc38b87f9242e00e47c68033058a181430f865e8cc302fc310866122653fd602988489fe710dc3374f0b8c32234a784c3ad109f1cec16e426d84da44ca32fd38d23010cde029862b061607ca13cc249075909b605f864f00723e347858f09054609e4108820f0036) (q (ReplayFast.packedGroup 6 0x4f9e09881a4a63743ec0e4931b241d4f8e37a8602a7c341640e453dd8ede180a9edd13303914f5e26c84faa6b31a849ac53c5a41e07229e1d1e5023e1d1428053bd8da21c229ddc0d124714ee61e580d105094ed60688916a74b038c85f53a1876e423c488891f070e4e7e3fa83fa97a720942c58d9b1da6163c5e9539d87d20eb2144c04f05114e4620d8138a717050c2d081aca3af1a5426091d726fd4e162b4849ca7030f1409880d103494dfe34a90bca6f702b491c53778b0243ba9b7c87b0b022484877536d82620c4a9b3c36f07fd4d8e17c8286a6bf1a5c89a535b85060a1c11f82caa6b302e412e535583320c329a9c6df0dc6180a9a7c5ad09614d361e282c103d608fc14046e5817246aa370c6e10dca180a937c78924dd0cbe21e832e9d17110c74552f38e3e4bca4c6c639131946a60c391a8810b110c0425333887a4cca82dc3e320b54bb623a92ec9d7318cc75c53478c120482040c61f010124161dd8904904301d4410433980760ce208ac183022908f60e9823ca68b0efc94b531d8b464c72424c3df10914d0e2d3922ea683169c95e50dd8786437299dc585247118fe021863e83df18ac0f7509588aa4e02465c3c1212901ae03588caa527204c949530b8b6a4c2a032c05700c9439e2ca90e6a673119c9f3528b80ae4a2a998c3e5239e472c2d1931d035a1d6c09b8522a65f15dc25e85c2a147428c12b52978afe4a5a993c57f266a4a5a992c12f03494c761f287b29ffb0f0c2c0882523aa06547fe91e49093167c42453178b520fac3e1530d87660fd2190c5a3239e472c0d683210f653b4e2bf8ed2a6170fb407e81bca5e3166c2e052eda6ee127a972c7db24414b8e09e85c6a5bf16642bd85c0a5ab05449e952bd8b0a174a958c36307fd0b160d782c50219494e2d0813f0359491e29785c4a447170493687b2a41f16dc1f887c2a36f125c2e151338dce41627f9c2b7057602847f950dd8b02065a85fc13d0351400e0cb882d123e1e62800c5370ba53ec603b92d49dcb1b0c3d44ed3816e065a1c2c12725850c6e1f8936c852b0e341e983f506360a5202cc62300b10cbe305920f25e90cb619783850659201602f88049d9f485c7854eb98c0e4372757c58b08ea3e6274ac07124a53a3e09f814117e5394e0c5818d1ca53a2e03680849d0b010c9a34e819d023b4c767844d1d5d3a067408eb908823aca740c43b08723b9273ac06d1ce9141603685049cfb14e48714e7980424af273ac645248d394e0eb804f005938d691187989bd7013c6f544ed8c3613b26e5ce531c6a08646e54e7180ae31c2735c8ff0e91388e028846e9c231ddc1ac471d8e3a192c9854deb8c4e09f40f84c9180de12b2638c271217d3076315900297c315c40c3855f031a0364069805109392ef606e84ac973b01e419e820c9733400c0f9830509fd2a7e2d181ae931b181c110865a914f16041e18798910b47441fc484588ba183411390009083215c43a47f9a36e2c62367c1870acf06240e041ff888a07fa276c71b0cd110660c38189038907d62d18fb082bf014c0fa406980aa1b3a02cc679256500be01780591cd6210420c8e81005e016473587f900d2075c0ec8e351ca6183411286390cba23640af8e7480d31064740802f00b239ac3fc80690a56062c0c6802d081211ac20c8e81005e016473587f9012601a60258049008e39c471a8e11044a229a02cc02f0316062402c815702aa0d042b6852b0ace147a02cc02f03160634711805909da1024034802d03b2394a276c52b09da062c0c3855f0ada4fec09a40699c4601a420c8e81005e1fe40c5818d24a238d4306821b108a39d23fcc4591cf101660178e2300b2011c276c1651c21016602c8e22824318d432e405982d2372a017c4191d0237ac0c48059005e39d431b81211b96012c0248e711c6a10f4112821b1cd6394c73c932b25f644cc747887d1c464a640358513086904861138229044238d47358e5300a638440c49133024100be20c8e8100b200bc2768dcb08ba39e2276c04b1ce2113c73c402f88323a0402c898d005e37ac2b881870abe13b40258049008e39c471a8e111cf2127c97d8487110e1fac0f28123173113b620c8e8100b226340178e7d1bd6372c44287f909da023a4c6c60b0c1a39c402b8e348ff31fe441d9217005e4e347388057153e38d2442c0611ce913b60838e7880b339f420c8e8100b20e9c0c58397031a221401681d703b217b42fd827f1c6a394c31c821b131a13b254fc1e509e213bc70882ed1d1526360eb8e35072e0e8c27884ef1c220c5474582ed14a513b673c8deb0ae2157c738849f089e13b437e86c8910b39e46f585710abe1024738849f090e2b12420c1731b95057e0ec8e5300da19140eb8e35031606248f1929901b64d8421a8e231d1e141c0af8341063239ac10b92ba88330164420861b083219a2420c5710ace191c25544198e363a52040c4630cd901664c680591ce2020402b80551bd63a1471a82551c220e5c1d382850ae2157c1d184a11cf212242778e8b062a0bb4638412182c2388a040c0551c22012c0908dca80b337ac742898d0ae2157c20786110916128c02c82551c6a01240298dcb1c220204090c16f1cf902c63158502810301246e58081087e39d2040c0531c2201246e58401005e061c94d887d08322a7c61b8bbd0102) (ReplayFast.packedGroup 6 0x6243c6920110c650d42db86e727de08543ad941b19c21dcca22884299c30b5c1d0940f0d520a048d781eb0c0532f639b87bc908733844218cbca88f1d143cb5445a22239a487b828f07f94fe620d920a833b06743ab860326ab163c8fb50d1878a099c9aa5061850e1c7c13f4ff387aa497411990d110dd18be37381c9031216dc9f787750ede503c31781cb19564e846cc84751fe6164c9fc462f87d60b4c3c683c524020eb4830824327ba19940f5862ea42b48543515443824e04b4016543f883a36dc374943ea88316cc962543f839250e607e84aea86b0d946a053e1a3a206a29e2d1f907f54b6e2c593f8990330446d383d724a631a68e883fa8f7f199439347bd878e4b6a24ad1d1035d107619a8d191b6e50d43ed93e10fb60edc9e2849528360fec43891d51b624dfc3de82c9083a32023dec78d0f7e1ef46d882cb08320edca0d83fb10e247549bf9117078a07240e594390b2603448fb81a5024e04b430283ad258603e497f4605878a0e8417c827e892b4f143de87bf0fb61e343b78db1287e0b2424a891f0fea497463493a10d2e107489a4495876e4dfca17841d886e1b2c90486050c4e107430d8494a87f0b4c20c83c524020eb412182cb0c9a10dc20c83b703960674a1f891f0fea4974674419d878a0c3c18881eb033a47dc301543fa6fe1d1446a87950f2e1a442ba91f70c0607ac30e8494a78b1f6c9e2543d8262072a483c0f30059085610a890700ee0c6aa1bcd3719b250dc623543b83f243daa1cc3651a6d50de0fc836321ed50d69728db6a8670e841ca830e81e303c40165431881612d2a17d1350d2e32aa640d135222e1a5c6405131861e0c4402981f08c7f28245058602892b42c488b9119226218fc0218225092932061b28c809b2f365c9d08ca8a85b0fbc9f7823f01fa4c2c9c2c8df057d448e1e281310b1e069413e8312978b11ec3424ba185aa00b2395c3c523da480416b8602866b0cd46b346b38b16106c9c284fa8d4f037408443359b6e3464891833517421a1c1db835b0e561a9c35986e707fe21c48ea87990aea072c36781c9078e1e342db83f127de47dc90093dd06ed1cf62c981a488ef0f1c2c9920123ee180c16b873d075a11dc2b9472b8e561a1c1db835b07fe21c442a91d50f3215d42be858119b2326c5e2813121ca0f1c711c0ad03491cae3748e230e561c7c9f04ff395d62bbc948472b9fe61caa9d4cdeb06291cae37486b30e564ea40e553fb8e8a0c529eec77527b94ea62c986cf0f1a0ddc9d487b923ee15c29d4d3fb24d1388e711871f2441388e0e586cf07de1e341e392010dd20d6c7118ff38e364882711c3c70d0e0edc1ff887110aa47543cc87950aea15f43a28ab9193604c40d280ad1bd6097418a823105aa0aec7f993151c451fce3f98876974336dc68c9123066a16cc3738ba1258a4ea2a15c58b09394ea61db835b07fe21c442a9424a3df15a42554ba18dce16cc96286e717424ea41bb4ba186b62e8486c86e70b66503c8f786650ae20dda5f0c2b728420aea2b8c3c7030e0b4ca15447788ee11e4124455f8abe15c45f084a0a8570fbc3c687750ede2cb29d4c2d307de0d6c3c68ba1030e0f1c1d6829b039216dc0de93a924d150a60288472965b480459683aca84f0b3c1d0832903ee0afaa12cce9195636641199358a847013c7d2541b87aa506aa10c07726e950768fc83fe97430edc1ff8871104a2e845e2937719352e868ea8825211e3b4c5d04c1f983e4e8462353f580ca0c5219ac33527ea50740e450618dce16cc1f590610f8d507637385b315022a0c1f887c720c20dda9fac33527ea072437385b303120fc489987c70e421e341798a8115060f141bb82d30eea1dbc1d682430c5e180a9fac33515022a0c37387270cca198c0e485b30f1a06241f893f4866b0cd40e486bb0f1a0fc4367941ca83f0b54093902ea83b1a1c1db83c506b60ffc43891d50f3215d42be8581178a04c41bb81a505a64e62a0dc3d31979504616b83ac866b504437383350391506607181aea82f07e46a0462f88421d5c31743858bd217943c043358b66503c1db835b03120fc489987c70e420ffc43891d52752190c07c878d05e60f14900837703960b4c19a876f0eea0eb41218603070a18bc3a283090f2e15d40d2438584860f1446a8425070a0c52a0ac58f0349504637387270cca198c2d9940f28220722a09c3ad2402090c30154118b660f143c6818907e248049fad3f50f8e090c301876f06ed503e20584aaa7eb0f149fa540d810e315aa05c88524fd50268fb92c2a80f07a49288ff7812211ba179c3c505e63fdaa02c02302b5500e39e8602a7fb01bc18d53fb8b6e0722891d1231acd4fde039820ca247448c3ed93f70d0e0edc1ad83ff10e247543ca87990e8a15d420c83c50f1a0ddc0e581c905a60fac2db920f075a47dc9d48269037a0c5407c812d0709448e1db835b0fb6448c1ff887123aa4884164913503964ff49bf869727f6326a9fecca92742365c9fdc59327214fe620d849ca7ef1064340d2210f1a0ddc0e581c905a60fac1e385b7241e41641d693a90d0206f498fc0a70491448e9109122a63714e47ff5123886e0b2c98d837703920c641f585b7241e4ea40de80f922464c7c0438f5d26ca02440f48282a7eb0a049f8c2f307594fbe2db83f10f8d4fae3a488ff116d))))) (q (q (q (ReplayFast.packedGroup 6 0x516a9fbc3e11ae517a62f48668a7cf090c5e2482b905643729ddc14d26fb051c9be81caa70301e4321537d83120f149be92c3005a0eb4062856f036202aa9bec3c503d204b4186403b8076359a9a8d15f210e059c7c44f4b81963d2a9a6c07102b50cb6432832ca39b08fc15a867101ba1b44395c72b153d419679f90649fdf00540ad4f4b878a06640628ba106193d0621b865c8087010c7f74d738da65064395d1cd21850cd63ad86d10f6100ee01d8db481170fbc395403b8076022c1ec83b71ae60d6c1fc887123aa1eb43eb8f410396061c1e2837707ce424c2ae8565066a07240438de11822032c97788d7037935ce1db808b07b200ec1fd887123aa1eb43eb8f41039652340e4858f066a35cc0438f6a9ae70f1460892ef26150cd61db938128a5022e9a6835b00760ffc43891d505be0cd404c8f41076e072c0c387db06ee424c6b98f4b011637829a6d34d123e1fd4a4683fea69b0b7c19a803b039602641db87db291a3dac2c79381245b021ca294f41876e00ec0e58f4107b20fec4378871239647546d8937f0b1e48b42c7938119b148b69bf905b0a821e646cc8687277542f60438f5ca06b167c82d4f8f8596523488b4f41a91a0b7c19a809900760b2c0e583ff10e247547a087db1ae602247ae4f4180760b2c7a04f4ba8a63d162c993809e830ddca274f1ba6223902574c2c1047e132a41ec3ed23d9184e35a934c807700ec160823f099b0724265c3ed24590bce065827e84cb05441a94261827a0caa01dc03b1b6906760568c10807706743d68c57206a0b4c0e587d5007602642668187078a021c6f08f5d26a2304201dcce9086e52341db83d907f621c48ea82d30dfa061c1e2824b05be021c13081c907d22ba46f08f5d075a0bcc9a882651e8a3c6c7c7803b0c26079c41e88a91f06505c2654c118b1e4f9a574c437078a2ba496a80f927824d94a0a4ae9876e0f641fd886f239e506457483e918212ba604383b707b20fec437948d10ea2144408887123aa472c16983c515d22bb46d3859f0f661ed43ad863b0eba1b549be81f705260d64084810d1c82505c023873d1b31320609881a525de4d945e9c06f0c8509861698187078a3dac756911703920fa41d68261061a04b47d78e41069d0676a4683ff10e24754a4682df066a026462b903505a60edc0e58187078a06740438d73190236143ea81c91eba37845e983e9217936162d683eb0eee523a640c53f190236dc6d383e90b6e1e34a1f86e70a621f1c7ab833f05e61c847a58f4104363e126b9c2d3076e061c1e28d850f1a0fac1d6858f270204c40d28d7304ce15f4a2383148edf0faca1f419d85a6072c0c383c5010e37447b58f530faa072438c83eb0b6e4fbc90083ad0ede1dd4121819ca06b0ddc9fb4f4da06a3d32a4cc5a324fd505e2be84890f314df6116822b0c1a1f7c9be4f4b9e963d3a9fbd49918ae021c3d694350faa3dac9fb90ff282e33a2a4ed2670a41526616f8335286a52641bb80991ea6021c0448c3aa9330ddca4c4f4da18e12ba7a5cf4b08b23d32a4dcf4504363e2aa4cd43505be0cd40e48099039652640438f6b0faa1c847b38dd1030e0f141f882151e92086c79e826104de0eb417c9414a93330ec0448f630976163c9c08c46a92f0f4c1b283f8a92b47ac8f293fb823e4fea41fc83f0e91524e1db8796a9231ddc3e3548f8dce1f1aa46c36f18ad522e2a887b2a91321bc1ff50d1830e43441d6522d8dd648b2a43d3350321521626086d30e110ca619487b0a9070dfc1fa4cbd997a095a395c6f50dde1caaa40d0e507662154a2b48419082095aa3fc4c11b1951f61d681df0462095aa3dc247178947be8f78520a8f34f147695477a3ee1f8a5f0d0d917c2194415b54758792443c3d5874d0dea44449f786ff0c924432a39c1df061d51c61f786f5056e19449f7546f87de16dc8fb860301e21bd415f546d8eb64362a35c0ad050d08561f885b7206a08549f75469816e46eaa1fc6e7287d519e2d9922ea8cb1f246da47a98d6e1ea2a31c3b51da551869bf8d98a6f7162c9bd545f8b66517637384aaa8b747340d6438fa63a0e3c0d654558b6a1baca2a54598ab215a4251545790e20feaa2ac0fd245d514e62a937f188d42d686190b5153d5146245913ea89f1f6ca22542d8df250b2a26c0dd0c85512e3c88243075950662d19418a8931fcc086473d81a21cf2a22d435222d50fe2d987c4a3f747ec41a490781f2241a1c6c6870f290ca61c6828f065150de1f081aea80f47543cc53cb81f64f2a96cc18b05aa47b2421c5810786210c0ca40f181ee03c2670c12d230132f60ef830c908724848f247bfa1ca18be42b8828866b0cd40e4441da5b2004496b4335a87e36dc68c8335083a18bc0e586e707e216dc0c4878d078e1efc42183ad235e12bc0798248908750d41f8941b076e0fe443788630b6e1b9c9f782150eb61e1c1678cbd10860b0ca224cbd895e12ac48785690a7214823dfc3c728360edca1a83f910e2475443783f10b6e1b9c9f78215281e06243c3878d19c21efc33184ab0ab611d465e90bda6a24f9a65ec3b70e4e50dc34390bc8f7f1e341e383ad24021efc130813106191efe12186e7197a1aa43df860299c30fc40c4878d078e480489986e70b6e503c1d082d519c21c7c39084af01f203cc016940701960a1a670c2cf07e2) (ReplayFast.packedGroup 6 0x24443c58a8307e200ec23b87c905921654655902f0f561a1c6b383b3283637c4a1a88711cd239b442a94c7059e1f941198ce89113135c28184ff0a722222541c1cb12221ef467481cb078e11dc48890d104661f646a18d67076637c4a1a8871205e52ec54180b91b3140be3aa89109be30ecc1fd47bd85a61d543de491188ee1f6c817847712225192541c85504ae077c5418313033237c2488cce9205e07248688233122216dc37392c51b311a9e353831a95732adc55c802ca413061c8fb8593157140be3ea8476a0170f1c01d8e3d9c7a30421c7c5a307ca0e3a71ec3c719130664273ceab0cc20c321c7d1cf23960e3a23bc1cb078e061c273878d08ee165484881c907e241649008679298911de6da81cb2016139c01d81c920b2483c32683f10b6e1e341e381870dda11dc64482d302623aaa644cc89007638f41649444a01700ec71e82c90d9650bc6d84eab861a18ac1884c8989ce00ec0e58e3d039241641648c891d564824311862726d93aae6b4935f1ac938f69ed84e7917a139a6f7c75b0a5132f61f4835089cf36dc0e58ce909ce00ec6558d67076608cc1f18789290a21bc3de82cf05a60ff4a1a8eaa950721541e3946f04ae37bc0ef8e3c941311ec36644e79b6e36d401d81cb039233a42738a83059236c434b8a090c4644d2541c7450466232c1e083e30f122a0ca42886f10e221548ea87970f2a163c2a4868707fa0b3c6cc9239078e02b40cc8cbc95070f1c0c38a831502354c2c985b508ea1ce46568c11036206640668caf920e0b548174cad88ea12c436f900a94131a5c3699135241244da273c745078e32246568a0b141232bc1ea83b724ba21bc43891cb23aa1e5c3ca85750a8215f434385b50f6a326c3688475182204c4258849d019a06c448384e7279d4e76169939ca8df2154a3787e4a98f0c3c1d681df04620962a61c6071d1552fe0438c5890730f1c0ce4115822a20e2a5dc5910d6e1eaaa5cc92b106e494aa59c62f04b94be697c8798a9530544863525f815a1a1c92f54a58d0e245aa42c3d907f5178e0fe81fb0bc551ce03a815486530f6c8e5886306520ff2a37c2cf28e6095aa04c05125d505d60438174a70b0f6c1fe537da3d20fea9acd1e923c9099616982649847021c61148399072079297cc5410f69232e1e088cb25f24d628f6c5b5245d434601d8caa9a870f6c1f18d42a05b089487c479b905a1e6a054c56f015211ec13c4f4f8c4618743914f399e923ce41128f4ea01712c43718603252218a424e4fb98ad6157427e4f1f820e3c7a7c7c5b723ed3d2e32394a898b713041f186d31f710c2e37694b285f746e408742f998463154623948518b5083e10790a7205a3d6213ec0dd0215083ea5d8221044e422a045c1b5029a051ca04403b811600ec3c583c506ee10640e581c905a60fa41d6820f04d63042107c03b039616541e294c08117083c01d878b078a10640e581c90b2a0be4900827d047e0b0496c91ed29720b5c3ec85b723ee0bec3d586bf0d5a09c4045860306264fbc328812d28dd0bee3c585950b6e47dc8f692d9047e0f14900875305fa022c0d293ef019603c49c2831a8413430437b802d04120afa13ec03b078a072c2ca827d041d0be601d81cb0b2a072410783c507da09f6a6182ca841f083c01d878b078a52fc20c81cb039247b4900859504fa0bf417d81a505f216d48fb42f98f16165417c86ad047e0bcc96c80f11e961d3410482b4841f52fc01d878b0832072c2ca827d05f21ae43ce8f8f007652fc20c81cb04fa1e2c2ca82f90f3a52940e4820f20150be61e282f921a20e8417d828085f30f14141830b034909f62ca878b078a1eaca6383a104fa4df4189427d878a0be413e54c7878a0eb4134830ea94b529401d81cb21221ae47c754c58f16483c82c85b70c9a51daa52d4bf1862332410794a4a91b52346b354bf839252fca6290eca94b529469454c58076072c2ca83c529871ae4a60c7550f5552fe1ce839b00760f140e5859521ce4244a5f937d061952fe1e2830b04fb09f40d253998f160f142ca90e721220c2417b939903492f4e7208bd3012152f67ae90fb043242c2a5dcf3b04363d1a179c3c503d20bcaa5cc3c51dca1e2c0c3859521ce424435682770f420bf40d254b78c9e1beaa5ac5b30f8a1f0c37693dca9671bcc3a645e98c9217a43be4193816e064a055c0c5015552c61e18ed2a95f1b4486154a3878647aa5e2c6a9178a180aa4ac5650379516e37c82bea7fb0f942d1945b21854eee07e82bea6fb066413f531b887a3dda8e6c3e52399431e169834ea17b01c49fe500f87865252415c0ad1055400e7ae903f02c241ba7aac3c30b02400a3cdc91f0f352fde85e8c56841f528c10781c91eaa0b4c5408a83042219449be8352841f3324618820f041a431c3258079201e038c3218bf6a0170b4c1a78a8115064eea7cac9070c851ee63c087b926353c7678e8f95020e402aa56c715095d403e78e900f200d4e066e68e6f04523a0a7aac07727013c5678e8f1502063d52a51c0732945403e114900ea95739bc72a821d1b9952a632487c6a94f16b425554a583f20d9c87b54a3878a4f049b2809103d20c341d0827ea937526c7a851ef8b5a47baa50c3ad0ade02aaa4fc65100ee0842a23c06f288e0242a29c6490ef9511e00980fe828716841f288490286)) (q (ReplayFast.packedGroup 6 0x483448254d38b66180c9ee86f30f8d4f8e1e193e2a9a31d0426f82dca99f14fc2804c1f87ca307aa66c2d105dd532e1ec9410a50f0b4494354c9820e44a243cc8790f694a1e1ae9286a16b473c8e590b4a98f163490c5479876a51e27f7c3bd26fd21e61e188789ad30dac99a89049a3735a468d4879924a24b47f788789ad30dac6b454c182824b4aa32d46510dd52768e791cb153e430c06e949ca94b20940c854a186d6359aa4ec6d1057d35961b58d64a92b1cdc3be5491840e0afa94bc3eb292142663e491328c5f4264317929685c30b8412b5407a4ba474c4388541280d5136a2681089fdf0f0c7f7548d815a5292156c4db09b20b72053c2ad014d4b4e1ef876525a621223d7c6d10eb61ebaa3ec343056951d631081f2a8df3f2498190b0a8cb473c54f5461844e44321c7d1cf23960e3c1d090b4a88b011c5e953c19ed64f0482252758fce15a494148bba4ea22eaa10c64b2841510638b9058a86b135ca1a543987a60fe285ac3e5216950d63ad8522a7c752c4490937ea7170f749c551eb80763462809c11b05b9025602b80949fdf20948ea91eb05d64792644c61d0eb1244600a801d01211e6e2c083c30f36437237ac04f1f591bbe012801701a915c6206840909f50bf6027804d0619091e6a08db70eca369a080cfcd1ec6040480941b9876609620cec6ef27c5057e9fa8fef01ad00ee9e681cb030e091c1e4878b033a07241f692010b2a50d401d82d30fb216dc8fb815f0f5650e40d2812d024e06e4a32814d0635057e0c3878b0b2a16dc8fb83c907da0b4c81792010ea61d342b886f527dd00ee12393cd033a072c1e4803b286a30441e4859502be1eac16681c907da2444a1c415f85320b340c383c90f1607241f692010b2a1e743ec83770b6e47dc64481a502be0bf4654902f28e932260c3878b0b2a16dc8fb82cd07920fb49008c88a87306649d4543583924a240ce540d87660972644c59507923224a1a940d0f5550d616b83a107361d4c3ec8f1d17c1405e80b8fd702023dfa0dcc1b923ee03c2a06c1991bd60c4a0afc1a502be43429fac01b0022035a8b5c77f22d54f3645e8246a6db009c00c80d2a6d7168c1f281aca5f30f243aa92458b1a1eaa190c3e5064148de02293cc953f0f9454f51318cc611ba88cc58b094615a42814641892219048474c318df2510260fc3f923a2526214cd4351a520d9c61842479b6a067460f83e705a6091c01d81c9031244640e582cd078e0a64898878d0b6e1ba41d693ef05360d040de429983120f9c19e8298a263307c88c81cb06b607240c4819d07ce0b4c01d91311ace0edc1ff887110aa32ac2c783c7182204c491b80ad062a15aca3e513195d600ec60f91190392491465583c10e8a0d6c0ce83e71ace0ffc43891d50f2e15049d081cb0b1e21bc8e58147036a06c489881891b6e0f643da86d1057e0ea412291f7005a33846cc524583924c2c0ce5237878e04c49fa8502a263307c0e4819d029a4c2a88ccc1f00760b4c71e81ca85431a5c78642998542525414c4c1f9b6a072488c8d67033a307ca1a83ff10e24754898922581fa44d62da92fea2630edc01d94611b2d307e0ce803b183d44660e4824700760b348988247033a0724a4681cb06ee00ec16687d51ed651541e3803b02ba30427fdc5b701fa48da60fc41128aa021c60f4c9b848a031c9b54725849e1e52340c7451ff513362d6949c848f503401d84cd244a10640e4819d048e1a043ed86e927de0cfc3924247899a489401d81c9033a0f9c3ea8f5d01fa4c2c2da824717a64bfc977804900961b2c7e490b1223244d412a848b193548961bb84cca3fb1a1c36892f8a2630674505c6e928711c9607e8a0a848f515426580fd26161bac12382b921ae47f439285e50d99282e37582b8919717dc2f787808fcf106c91244cd9b6a072c266819d07ce0b4c1e38187007607243f38745288a1e342db83ad046244c450588cb241144c60e4936d0fcf491416987e707ce0f1c0c38311025a049c0cc94650bd644c2a32c02d01e20914a50524587ce076492281b1218d513e3ea8e968fcf05343f354458faa50bea469116a0171f5c88b44cd899a513c6b344cda0160e84266819ca84b19443c0500ba016072aa08c8cf0f694e0e12290c0a6db43643ab8570856f076c0ec82b6a6bf08143f380750571443e23d8f98a1a3443c84e82551f8138f61e38e3ca05f1e449c14f1d8de21bdc3014f1589ae14e42c5841b09f539b60a68147005924461d080fd2616244403c82b486470f7c2d1931d064606b2734c78f28213206026804f0625244615d82b50fc3193c9ba44778b16493a053c0a70fc110460438c30833b11dc1e481cb182211dc3c581c9033a0fc41e481cb030e244416983ad0076165420894c0833b072423b81cb0b2a061c01d83c90f16067416983e905860eb464087ab082219f40d282490036029c6a1d3c119d33c5478e8101020a3f120ced0d119d2350c23b81cb0b2a0f246b38c810f561a1c0ce948099031d5423b4bf78b2a061c84894c50cf2416223bcdb50076072c0e48477030e0d6c5fb86810fb6359c1db83ff10e221543738e6897ef00ec0e581c912220b0c3ea8bf70b1e0fa41e38c809cd32a0ca124ce18b260f1c6704a838b6e4b12488c37708ed1ef69e09365034911de48881cb0f7a072c0e48187078e) (q (ReplayFast.packedGroup 6 0x3ce284bd0fd04323d9a7a1d0b7212e08747a14b2b898a12dc595537d87420e5418a50f9a6fa43dc87c82291e8d4df69be8f59043e3d4a9bec221043a4432992d1cf291102a6054928b8b72072a938c5790aee3022919c3b3076e2852916c579292548262bc85771aad47f68e7927e97430f1c0c3920117420eb28f5c8a10b8547a68f483fea2331aec9da510b8ab612aa859c3b726fa524a81dd1d5211d40e67e38255214917de1e381870bee4c7c7344a0387c2280a7abc4bf186d02a605487e8995f1b9c2d9806f281e00b2054c3c7030e1b9c2d9878d07e2480405481310b1e47dc4a884ae964b0dbc1b28b24990304b47ab816d207525460d88cae915b41ac7ab8161207502a66548a0b115a0f1c3c6818707e248043e480a905a60eb44a88c810dce16cca1890b2990303cc98f85f9120e39b4a0f495185a61b9c9f78ce11c7a0d6c1a0831b01ba32041ff887123aa2542640c3c7182202b41ff88751022042c08484bf010e312a054c6e7150602a47ae412da2163d4c0b7903881530f1c05492d7182102a61f886e727de0f1c3c6818724021f2400c80a9025a1dcc3b68c80a0bb0ecc1db8b40825b0f1c0c386e70b664172054c3f10f1a02a409642f78a6602242628460825b0fc409686e727de0f1c0c3878d11964c7c73483ad0f020bdc88c8c10a2d351241ff51198b724c540289131299d25465c68b7b211e2cfa456c6e727de254416988ad26160d0471e48ada23222b2859d0b3063544660c383c70f1a0fc437392010b6633842c9922f23ee06c4a0f8906a1674cdc736495194162542805c52f1abd254637385b3258a1b9c9f783c70f1a061c1f892010f922544805831b18224b5c85987730eda446464048ad915a32345b48ccd219a3552640c3c7030e30442c78c811f321d5c23d8602a2330fc43c680a9825a0f1c0c38c110b1e135c0288f990a060bdc05450b3a0160c6c3e485b307e21b9c9f783c7030e41761c288cb263e1b3473487811e960b0c393500b921e3d72804c01b28093d7637384ae92a32a5c51289ff14f643344a84d9787c206046cb4e93a68a47e46f84e798b1a16cc93887a3243249f41c886f30f8918be05e86990c5d308e0c48c23037936de2c6927d0f4d0ae610386f7057136ce2bf89049b2f473c43183fd03520a341934d65830e1654a3b4d1b876e474a655c62b0eb11046a6d84110c05311e286900898470be41d6405980b20722383c70728e5016602c93cd06f250ba5fbc58f09f92f4e1f881870f1a0f3c9008bf680b301641f885b720b2483c0e581870f1a0b2c166823f05520f2c1d681bd279a0be2467c34106e50be61a382f891770f4c45d473d8b5e1f12383c023003a03fa2f8d1f7280615ca208ce79004e03fa199c1dd0052007c0ab835885f3046c16ec73f05b90a664678848849b0f2c39e40599b6e47ac0e4824d03960f2c20c803b06661e2c2ca90e72122188c3568059047e0fb41d692010e760fb42da930b01fa47dc08d86031e3a524416e405983960ccc8488687049a439c2ca8ee50f16106401d82cb0b6a47dc623829907d22f4c7ae841118460f641d883fb0da621d489b87f10be2016417c8707044243ea14cc3710532445a5e9c3cb17a65114a724c47859600ec6b2874186f2445a199cdb103961064126803b19561d041998411297e0f641d883fb10e24754916433387da08fc1e5930b06660dc414c8ead1ed60eb45e9944502360124822884f1b2d0cce07e930b07da08fc1e58db31bc20eb419983431ed60afc68d836d0da20ef47f38c469b674c2c0a680fd07da08fc1e58bd3288a4bbc00c801700920694143855d075a0b6c1998343057e3c7431194a12782365e85d82ed22d11d0665581cb049a1d0420894bf07b20ec41fd886f10e2472c8ea85b501fa11d49da91fd09611d060e5824d1956106401d859307961cf423f83ed047e16d498580fd08ea511408b8de1075a4804a7f92090ae61d0436082dd1e3a0d0c15f4cab9b62072c126803b059632ac1f483710532402a655c2cb1956365c7ae8411297e308c1d886d31fce021c6234d9787962f4ca2280cb009240fc14190b104fe0bb433e905d227132ae1e580d10e7a3f24a2294c91eb932a62c78c598796032c9924c5580f248ca162c0e305891e961f19418871f16c4990424d807634646b382cd007609340e583cf0f4a42c462b81e1195509361d883d907f621c416687890076072c62a824d195509461f3838e849b3a4c1268c5903c242c4859946f0bba13941289139207e0b943f2424da3aa3a4c34b90b30f2a0bb412c903f049a06647e44c55859a00ec62a8ca91b6607846cb90a9a162177485493032516139488c5503a39e494a3d2c5dd21521e92a80c29321f508d61d882f0815f08d4057825ca9ff0f2c0c380d10e7a16d4a7ec47529f713dc25154f98a824222a7bc1871d5d53d60a8930aa9e706c415f548b84ee0b22194d1cb0f12522c19454f187620feaa77c3b70f3153b62c78f98a9d712ec08754e984660ee43f253b98d764ee2130c2d106c20982a73c36105e1539606581a484b321543f282e304b13b961e68ee4a9c70daca0e8904a9c30d7444254df879a0eb245dc35d1175537631386c4a9b7009400f80fea9b31ab435f93dca98b0fc43c681892402531490c54d786c20caaa62c6ad298953560c48eaea41b) (ReplayFast.packedGroup 6 0x4f6694c87910f1e2764301865124ca396219fc78f0f1a194419f877c9117222c90b93d8a96f15742b5850285471e443c682a3296d562e1108e66a7b33c4476693d91c411fee02987faa57f3a8c1148ddc9bb3087495f4807886e201c6ec8ff92b16563c222843f1d69563e6eb84391ba5562e40384371bb23fe46ea8eb108a23b42a11c56f0aba508a6ecc56f0aba3764a11c49f1bd612726ecd423100e13c46ec8dd51da2116c76a5423ab16188421b855d0f161e342b5866f0cda191cac78deb284609bcac887292b2613fc2e887d4ab27201c2778e771bb3564c6eb84411bb1564e22284491dcd5646ac584370cde563c6f5856f0aba1272ac7c56f0aba563c032849eab1f15bc2ae86bb0941562eac588072b1b376c76b84451dd1562e4038ea6aadb55b46ea843d1ba53a9e7538dd708963b42ac4d5851ff1561eac395891daa10e47735589889a10ec76855879d623ad42208ebaab0b15bc2ae8e712aaa1282735c7311cd5560e33986ff0d4556067758e711cf538ae7158ea0aaff3a8474c8e150e0a4d2a18ec03706393bde2788ef6aafb146cabdc78f0f1a19443bd4e5f91b6485c72f53d9887a4f62abccdd708b23762abbc78f0f1655da746d5792ace017c73b957d2af63a32abec609268e3a443268e89010a39eaabdc4f909de384c0b78e7eaaf3017c46c929927aa39daabbc30719554c663c7878d0ef61df4283831926313bde0b98ef6aaeb05b470d55738f1a34cc6c58d7d0eca3c4a98cd319256d4e56027826f25ad4e1e22580612729397e3058457270d383e72f816f1c1d55c60188107011d39d63c8878d0df60a2c73a556f89164a6a715c1671c5555b622584571d6155ae766843f1bc1514e3c7878d28a555a6290877e80db39740368ed0aacf1e443c781d7081218b430155659dae3af421f8dda9d87182c3048ec2971318a48ed4b79aaca2e243508b78aacb1a6434b8b7caac7182c21e92f4aac318e432e4d9787ae0ec416883f51b2e21baa3ec3a128f9557e24b9438aabb0fec1bf8296aab71b4c937555987ae167493b4e3587821a5c71a524d88ea493237ac3070de9555e0239294a2ff45fc8c59173089a4642aa8c16b1e6d45feaa8917f08724672aa8c4412aa155561378064aaa7014c28052b78c8a4adaaa8d1790876462a8dad3c52369434e1ec859f21a63d5aaa7c825294547ae2cd91eb20bd55362c184faaa9715a42ad84faaa9304d428055478b4a3ffaaa2c5610ba52dc6aa28b71096e2de2aa2c4c5097e35d2aa1c4c309922dba949c3b10d2e4a4aaa0c13d07ba42329cdc5890349476e2c1853723b54a3694686c50f224e6aa60c2d129815196a3283feaa7f0edc34b90531be1527e38487f1118d1aae2bd8b188be311d42db81890f1639e482c920f0d7a1aac37985f0a4db430c93685c4a8f71af43a887aaa4c701dc93150cfa93e433a0c9c57f032548f61dd923ca70703d49c146f18de251ea05fc221017d428e1dc90a290a70edc42951038b46440a993c3bf264d38d62bc8e34aa7b0f7c65d5335876a4cd2501d53d147e280c4e8553daa4e0f941f189a8aa4f166ca9385c099870f641ea83d3198554ee7b8844f1f0954e61e08796a66b4cd40cb55378aca12b2a9ac4f128552486490908ea3930f5c9294ffd9ffa43741d091c8a53f0f5c94f543781c650daa99c5650ade12c2a98c5ad0a4154be27f84fd0eae54b6028842caa57237c28f51319ebe10f47b04bc5a28610fc8a642438c06090c5e245f7815216e489885f7095d507ea0f8502aa5315a42ad84fea3d747ac4955527a06623029e9c59b20bd433e46f93d3219d549623e84acaa47166c1ec83b324ed54862cd83d924ed547e2e2951d892e0ffa3a1c023002a035a16bc2d70e8544c63889130aa0b075ca82551b8b2a1eaaa8cd0f9165517de2fb8711015216e48985517841e0bfc7418dcd04423952a8ac3d924dd544e05487d4aa2315942b784aa98230f1c60845f78b7217dc0e4550f8a662dca095c4db0255501616b9404a73b115c8ba495183124e722fbc5b50b72503c2fb8951039550c635c92f892a30f140db8189026232a44a88783240144c697c87d48bef02a42dc81cb0b6a503c0db80fd031217dca8783c71822163c09887d50f064be43aa9201111250c4358935700a244c2a87c7d5078e304409892f90eaa50c40288500aa1b256c25b8954aa1710342fe85f30efa147aa84c3b5032d541e7bf908102c24122a82c1db05013d5e1db948496572cac7ab8b28a9ff059c84054cf897e53262628d76a97f1874310830ea83350645b954918eca357aa44c3b507662e8aa3bc3d9216551ce9088796a8df16d40e4545187921d343d5510b8aae442a911c59b2445512618f8c2ca88b164424e54318b2a1ae435b92d7034950be2c9849ca83f3fe41895419896e2dea12fc2d307d60d3a095c2d5025506ae2ce825f0355504e1eb83fa979315e42bd8577179150163a78742a80715e42bb8b7c90db14bc2998d7c81ff004c00880fe89d713ac4364d4b897e352a9f8c3c528254f36a289156a78335546469345177543f68c1919708963dfa85bc39b212f0e4418a508d8b3a097c0d64f4387ae125217fc2ff27e10b1e3c682d3058d3cf60d8811c9e733d0c8468f3d0436089c79c508d9e8608a410f8f389e7b3cf4110908c9e873d0c84b82170446)))) (q (q (ReplayFast.packedGroup 6 0x12608880491bea030e1378e7a80930444775824b00820a8c774860b0002201c2b78565073e00f4245956f110227b44008e5d0442375c024881b1c0e0274061818f1c8206f40e041ef8c16201c2b785650c5639ec05882891dd637d4245956f1102238c0f7824b2b063bb44f68e5d0442087c23441ef8c5607c40f780491d3a08a46eb44699bae026c74e42a3aa22044415187151de90a8e3c886470ade15943c686fb095a0aa473d41118082508c3c8856f0f1e15943c681d72a22044431086470c0600647d282a308d21bec25680c1055203f4743839f0f1a121456791cd136d11a638b87151d2d0a8e3c8878b0e1e1b12088c0410222121424382a31dfa37ac6fb42a388d254440208111090a121c15180012846201c2b7856501621c644f68efd1bf2398c1378289272a087c981862b1c123a8c182888b13cd0a8ea11856f0aca0a1477e8df90c4e306a088d5110082508c0888b771d060a1477e8611100e0a8c7308271272a1d846fb4b778222508c4038b771aea11bc5dec04911ae09c25bbd511022211a41519423050a00042b785650e0a398c1108ddd103612b2234cc1b2a210446a88942302222ddc6f580b11bee2ef42348de296ef54445bb87191d0654445bb8719183715bc2b284ad08d3030472a8001044211a25bbc1112a220004a11856f0aca1cb44f68b77177a306c9ca8de90442206c6e14c1b9c06378c11095971b892ef62b7856517792dde2b785651bee189e027826f25ae12b2088c6fd2a220104403856f0aca189c4f681111dfa39843088761a71e55ba088c041100e0442313c0410dfa544440387111e06044631b811088d3206c6e642858f221e2ca6e4041a8461e443c580411d7a188423480411d7a3ad43c8856f0aca1e3414286fd0e023b0473986470df60aa42564285aa221a1c0208ebd0c423ad4a11879107521e3c1cc81d70c8e180c00c81f10c4e37cc14284890e2e2afa313c0411d7a18841448e7284e315bca9b40419d6a508c4038637008238144f3889111ba39cc0588b771d7d02c63c8878b0c4e09c436640418002206c6e982211cb20304a884001a846201c0008eb50162385c19b80411d7a18dc76187611be637ac75f87050cb6236494c89e7259638124f3c06727a91d8600080411d7a02c470b80531d6a508c7398c711d7e12243828c491d9a1c64a8840418002508c3c8878b0c420104234cebf08d21b12058c00128461e443c580b11d7e189c36295110e223b32058c11f00023ad4a1188070f221e3c3c5878d03ae1a1c0208ebd0c6e181c382865b11b2279c4ec8c41186e30f43508489183637cc137872701624f649598ec50ec23962058c55d0ad602c24f3c00100823af431b88071d6a11ac23789e70bca313c7628c6326323962631c11f265655f4abf81631c4d313e00080411d7a181c31b88071d6a1c1432d88d9284615bc2b2878b0f1a1d84a888e5913db030425649e78082000475e86070c6e201c75a87050cb62364a1187910f1e1e2c3c689e71d8a54443b08e5913da4aca3b0d29923c6100c0e892bb256e1d843b287df18c61a3462749e78002010475e86071d6a1e443c781d713ce180c328864d1cb23a2c76049e7808211ac0008ebd1d6a1c1434394230f1e277c4f384891be60a243968e7d0e4d010640381d70c4201043c8878f13b2180c4edc6472a21010631080011d6a201c3c8878f03ae11a402087011d8239cc32382a31cea3962234cecd0e2a5442020cc5d0cc627b43014001a8463794aca89db0c42379430880010082047c4038f011f724e34abb887d1d3a4a640b68dd7009211a494a93df1c5201ac7784f01823e52da4edc001023e15742b580b11bca184400080412846100c40387910f1e1e2c3c681d71e0e4d2c7748485189a277c4ed8c4f25363124344860310fa1c0431891e31dfe1f7c959864d1cc23c043af92baa6973c1c6f29423269612143828c48a697379430888071cf60a246fa956f242e236cab14f078002201c37e8f070dfa379430880010082508c403878f03ae3ba42428c3713be4a6c23788810092238c0f8824b275e4d4c77f4de58002508c40387910f16379477586270d8a1bf4ac98ee91e0f18dc9a54de58002047c7dc8001023e508c403855d0ad6140c3158de50aca15bc25581d70aca1e3c2b78791100e18ac9f69577095a03041cf878d074a3c1c6288c610eb61d941a88c2ca7db14e429b89d9186e30ec30184bd187a1b8c2555333a5665442783c62b0f221e2c78386cd04e23a443c693bf1d053c1e3c68efd277e00e26f2c7910f161e3431b934b0dfa1b143e98f0c8003508c9f68001090e312a000d3ed1bca508caca9591100e3c1c6f58df70c6e00049994f079dfa18dcac74dfb9e0e37ac6fd559180a6565431095911bd60a247435595890a312a9f6cde5066e15ac2ae84fb2846201c0eb93ed1dd21884acd8eeb2b2a122c6fa82891cf556563c8878f0f161e3461b89df0a7a180c77a86630fa14fb66f283371dde508c40386372b2a3bac73d93ed1bea565cacc53ed8c2a55bc90b88db27d9566e31087910f16564c3625599a846201c3c5828904de18842378c41186e1a8460d559784de0572ab7c03d2add56560298c711cf5564e38d8ef4ab2337e46388deca6674ccc6fb4de59c323794a118c4a9bcb12142438e1d1bd63792ac7c0012665) (ReplayFast.packedGroup 6 0x118e947950b02a227421d5c59706ea16741d5928f081624ec0d884ac875712fc26480c3157d0dd62cd85990b2e102c57384ab0dce2b5c264896085130a242c085c1060b14bc56f428985120c1219fc3c3104a4754a0b90dc860b030c56284bd0816529c58786e715ed0a262048289124a0c1218ec93b097e26da182c40b081a240c3d794a68547230c144c82523aa4f0ca51422f845e13ea142c409081a160c100822f89fa08763a2811f10850806204840d2a9907fe3c685a923ed04460568f548187102c204840d0b1613eca15849f0e8a1a1c056879a8163102422d844922d9027e0229428813744b4289906a810b4bec227809e80db17942f786c880af0174082845d011d00e6306865a80630f0434b85790f31000601880851d3a00e477380012ace15941cf83a50ad6015c77486490c96147c1a8816b02e238a40b98e191d2a375a02bc031010a3a7401c8ee700ae0cdc0b88e1880af00c401c8ee70002559c04a82df100e3bbc30480571dda01b475c958080db00c440380012ace025416f80391dce3bbc3048399010a0e9418886551d3a236c46c88fb25321d243988ef10ca23b4472e806d02d6087c10092b71c520c6473d85071d2a11c4ac44085807202c202bc64f0c9a3b44036809b1de1012601d8b2e807303240188ef4806f02646f040318002015c2b78565006200dc2328048806f0004ab380370c9a544201bc5650ad600e401b851f18a100de01b951080830f0c40988a6806f010404280370002559c403864f022239c40618e7e8223398c10f8ea2807300dc00081ff022239c401c41ff800200dc77c8e711cfd010601880010c5a15742b5804080733b642858038822339dc748850b1cfd030e73b8e6f1caa030c748409b8e624d8496387488083026c0204085806200040428467006e3bf47388e82810b000401880570ade1594024cc91012d00c60008031006e3b647388e76806300dc0009567009255547388ddd1bf200c475180851e0a07fc95f821d1dfa192c73140859d4637741cf83a50c8e193c3268efd1cc60d4401c8229289100c601b80012aaa39c46fc810700625624ab38631100e02c42318efd010a3c143278e6304424a92042c0011ce200dcac480b108c63bf431687fb1c3a015c60e80850442058473185271c590216030803703fe02143048dfa80931e4400084090f1e18b49998048819317443c140499b9a032402486fd006e201c743828508fe395437e878b0f1a3a5c11785b90fa1012601b80012ace201c024811101923a1c7418e551bd6191c6f68e8903fe52ac9328ff5111a384c454816f099e39fc23f84631ff104464ed8dda819300dc0838e871bd637b2024cdcd1caa000404a86550092201c7464037806e03245de8dcc81930004ab389db02220004ac485650aba1e2c3c680c90a7a1f4c2e940c980025614088878b0f1a1f440648db1170e07be25f8d9c8223000404a955518225624088853d03950446000958900ae11c47d780012b1211c40588057022215941cf878d074a15ac720834f2ad1044600095670c5a10243c781d726a6194a061c21f0ed500de34380012ace01f401b80c302225624331847082230004ab389db000218b4204878f03ae4d4c39340c3806e01f434380012ace04440f7828913b6030a144c7011d06191c74441ef806e0004ac4956713b601f42384111806e01f434386550e0a030e23880010c5a201c2b7855d0ad63fe4ac48c3d09424e0437a87fb26e102c6000862d00ae15742b58b9880831fec27f40378002559c3c5878d006e118ca88864f008202c4aaa95850a7a1f4406480c32b163c0a064c7051e05030e62484891bf902c600095672a22193c01b84630c62025440380b10e0a181c024865b11b24a6473b92651ca902c6000803708c63a0a024c07d07520eac1cf95172701010601b853d000200dc2318687012a0104aaa87830e59010660881ca806f00041d280372ace201c1cf80412a22193c326835926ae55ca020d511000200dcab382710dee242201bc6870002559c0328057081215bc2b2855d03ae00dc25080c901a254d427791db009219340204049800200dc032856f0aba1a1c25080c9073213bc04a83a52a6a0c448ed80d12b0a01f4ab383a907560e7c0588649067e0122058c00100ae10242b281d7008301049ae40499d0639dc72a8e892a2e530a020d22b038500de29c8ff88003508c00080371db202c473b403780023ac401b8ed70082030c03e846f2846201c2b78565090a0c7461b92170442236c72d89ed1d723b6a01bc0c300023ac401b80412846201c0eb862102223b643088485253622044718049049607c476d81ef0dfa4a820f8c701275d01260008eb10082044476c8485018600dc4038611253621f48f1862108021e443c781d706ea3e9400c86030c92192c0248edf1cb63b746ec83071d3507be3c8878f0c8e180c55f87151dc504460009423050a1c6c77140c380022ef46ea40498c62191c324864b1db63b7c72d86730e6207443ef40419da20006a118111000237d473d856f0aca189a000d4230002010408882a31dd207bc06180491dd6182c403856f0aca55bc90b88db296e13941828e9d043e397475c89ed1dd9030e0588e7a8093092c020811105463ba430588071dd6012477686730dfe030c6fa848b242a55ba061c1110185)) (q (ReplayFast.packedGroup 6 0x2f14058852b0da2102c2048aef0992199c310942f0d0e1f46a4f85c48ccf13242cd87d124da10242058593093e02b4a17868717ee199c4d288f110aa23bc1c3837b04b91f46205840912d2171446091cb21862e644b2466788161024a1786870e111886205840912d22e642e741c38162070c333853d0ff625bc31087d08ff72a94550895509820a123e8c9e70976131c55f46678bd617cc29e86668e57000414041c395de13940e185f90bd61b143e891a30ff62c220e1c1c30b4e16b405885f30bd6008400c84090a7e19a47fb41c38be617e437d840b095a1e2c154872b23ee161c40d8bc50385306e1bd937e8dff55b4ab2462f877e18ba2e7c5cf1625030e06186fe816317cc2f58409016219a423540b181622aaa5fbc40b0812164c068849e978b102c2da80fd09592ef68fd81ae97331b0ca2249698bf217ac205840926da127c19d85910d8d15c62c7857089cb13944b44b7782da408a272c4bd09c92dc61db937e965f0edc2a24ae7a39247449664adf8a5e1512567c57b076a556255cc0871e6d25a655f84bf12d1009e2d980210816009c95184aa94a329444b484c51549294626484c312a91cb63968990944f2dc425e954293cf10244f390eb087a27b62258f6e93cf10248b685972309278e2df889f118d277e297813f2119276e94589d9830e1e342d9935493a3125c1fc497d815250fa3b7c7c90edd24ee0c4893a92cb25944be49b78d6e42424c4c1870b2647da4b2c0c313990b161f082c492c313cc0d2493b8f1a3e3a49bd0e70e3e1eaa490c3cd1fc10a8e2c882a291f723ec5e28f66881b10242068bf692130f3c0d248fba262112c22b913c91a7102420687550b1a140a445c7d900b122061db905490371e2c0c3859523ed204e8fc819490030edca4b402b805647dc1cb87a70ae2061c20c86158c5a14f4400406b87b2488a015c57108123b340008e510c2a1e342f985fd081a140c01582df026201ac21b853911a61dec4418e6b1e2501ae3c58813100100ae52b80011ca2102476686151dc61e342f9802b004217f41748ead103610dc29c88d30ef621f4789929900d638bc0ad833d24ca399a40dcaab10273b8c20480210032024cab54807881610347878f110ae51d8625f85c28403160c10042a38816102486d4201854608042d386310e2a174a151c5a705464f222e7c0c3133d0a8e31885a7081612b42fc85f30b9e0a8c37d80fd0ec21e2c8fb818703811d8615187d28e57008400c92c9005d159e2c385a90f96174a151c1ff0f1a159c15141ff830e16240ff4201881211ac0588a750162102c2d38631095a1b4406e8201030e16240df81ff13662ac41eb872a840302c420585a7095a26244aa83b5081207040d8930b144e201c769876115421604a15820126821e74557480787aa209443883f506de27623b0c195023e1d82400caaf018626223ffc9d101c628fa3fdcaf70d2a2b1204dc09b22391ebe2d285208f3714cc577476ba23e428412a8fc28ec3102420690628163006421b8021012602c420487611ee23de421c8f7e8ec310243b0844508a245ba3b0c40922ea10fc8c1472d899224da393c365076e1c16aaf85c48dff2bf426489748deb16148d646318b4e503a061c0c3012e18b6316840b081a18c414285d10b92173421c8ee11dc615ca318c4090dea3a0431846f58812561a318c409054645fa316c40b08121034315917f0b9e172cac38e810ae518ae20485d10b9217347668ec923ed02c605884090c55165e22b931a867f162c24f4097818610dc0108019012e030c19f85968c5718ac7b684411edd18ae226843b1eed165e21b85f30bd610242cb8f6f1eee10f43154597886e17cc2f585970872113c3368f7a8b2f10dc2f985eb08123db4221866d1ee50cfe06184370be617ac2048597067e230c05885c508a2111422e866d22e102c622a80b0867f030c204882523aa0cfc86e88a7015a1a1c19d808d13bd165e061808d13c50cfe06184370be617ac204833f0b2e45b4225862b8cda43aa313c921268918860108019012518060e981d50fc9118e1608fa88757160482688a6850b17442e485cd1de63bd48fb422f812211b2061caab018614f414240c381862aac1d584a1045d0eae06183ab05be25940c7802b0042006420480270b16118c55c94b1105a247c8f287452a91118e06184a1155508be204840d045d0a2616894d681870a242318ac50c02171429580c28c03118c5628409118620948ea90dd114e02b4343833a88c7180423188c30b2f20948ea90dd0916229a231c2890b0217142e1852b0b2e16742cc859b08c61884205945c88c7118c573462195ee4f8c4b74611816e1ffa300c2890c021604205840915de184486e8829104a20b444f88c3123e170c453854d0d0e123ca158ac48c232aac20580ad0c224a0c5624611816e25ba300c40922f23ad475982a28a4f047ca51428995560a241ba84a18a7a2bba1bac2890a561604250833f11860dd2250c2890b02149c46184a08a4f102441291d521ba229c056868706762b12272c4c912b5128629583758a720dd42e0446987b20fe2144c2890812063c3c985eb005600642fe828512ca00ec3ac95488757259401d8a508547172c2e791f6851310241d582a305110eae204846d0b2e16742cd83750756118c300802b0032102c0138caf0959) (q (ReplayFast.packedGroup 6 0x394401b860d270e4bd201bc0011ca2089c01b42a985523c0c30b80991bc23ab40008e511dc61834111803508964bd469983611bfd0aa675680991bc20aa40b98efa8553185c15494531e250aa600c8ead0cce185c04c80010f221e3c1cc83a505520c3c6848cf914a60c7c733864b0c063b8c30f956a8c2f3b8c00c863103b21e443c786171e06192c37a86028c2f0004728860d013237842258ead044600d497a817302da236c77d8e211076185c2798f108c630c6475680011ca202646f08223006a0e7c3c683a51cce0d441a78ee32576211c41d861702e63c4477d86310a3607949df860d1e051bd675680011ca202646f0822307320e9430e861f297e3c44ab582e9184d0aa6000878f07321e2c1d282a88ccf0004728878f0f160b7c1748c891e210aa61548c888c63000472882e905ce3c442798e208c5b236cab0449d8032000472887910f1e3a5c04c8de1044e08647818e6711d60764325871d1c16180c30f8ecd1e1a15bc2ae8ef5093a0414228848516dd18ae1eb83b50af64f140cb462186d62b9a30ac4d70a6e13ea24cc1a509fa13fc0288629093210b22fec6e7150517ae27b923e8ae349748e887a48917132493b440d8d96189424f437598560dac61a402f8032394c0174305802a4c3a151c2a3060a3f5c2428fd2860b12242459174854746647ee848722f90066151801915dd0a8e30a8999054614ac2b882a30a560c14098840c860b0a8c2dc85eb0bfa0c143ac881b0b6216bc1ba45f38992547a19fc5b103910a8e548833f0b920a8c58445c987b2166c2bc8b2e854725bc30a899907b217cc2e48a5707620fe443b88a125e217142bb84c9158a0a8c57b44978af64bc424b85cc8c2b16e49ff45f9899217122f9c13111a5173e1fc8577236d17361da84688b932a441b58a5689cb0fac3e244a987c63fa2250c59b20b5102e1f1955a88134044a80913686eb2bbc3cd8305161e27248798aaa863b166c3b04285a32a16fa117c95102b508061f2925283ff526c10c82272201025e91d8097042e40b2058c255224d00ae3f68798804f0ea43954021888611747b640198c620064577802103fe00ac54e8589030e0dd48fb800107520e6418e80270da2080438c871101620a0437a89b113fe29ec8619207211d0806015801915de00842c4818706ea47dc10084091d9a3b8c77a8439045d00ae00c8aef004206fc01540b180322bbc0df8020805700ac00c8aef004207fc100862d0a7a2ac2015c3d9063a0dd400c8aef0042162410086d10c5a0a142e8862b00561d142058915239602c4861853b1365102e1db82010f2a1a1c24286f50a7a2a821bac01915de1724100431d9612006457780210402172440d402b8056201a010c0270042006457782a30c2a0802117c53d14e902c686187b50b3e26f204bd0f704364432010c02112de006456284bb15562bbc25082008043006457782850401006600c809701610066368833f063a009c04b895b0dd625141f185772a4e0dd40108019081214ac117431d867e166c04b80270da2102c25f86eb14560f8c3da8929125624b442e88370fea1e9418e85b5095a0374aae8a7a86eb543425f84c515410cfe4ed8b0e855313cc18641c3a2aa44fc21e914881870dbca8e40b193b61b445628a91161e15dca8a4097812e009c2058409016250bc3888713225102c601382a3012e276c368840b0812173c2cd80b10af649bc2e1837b118620940cb80ad067d02c64ed85cf0b36025c368840b0812266c2bc926f0b860dec46191d50f321a1ca15409788161024a158097004e1c3c35d86870546276c368840901622c4c4bd8579098a2ac423586eb0a561ffc50140b1804e02c44958837018627344ba87a50dd628e2061c0b1125620dc49291d5004e15e43cc83c1134a25043d286eb13e502c62cd80270da2430c3da83e30dd626a204bc4090816009c15186870d76025c0588593093e02b44ed81c301862c4c50b86eb14722a5c1ec9480818715e4061879883871024205802705461a1c35d80970162164c24f80ad13b6245448d91cb10ae070c50e8a9d21ca515451f41c3804e1b442cd87b507b20f8c3758a2481870edc1e089fe8163009c4ed86d1133e266c4c0859b0af20f043758799130a24541f19032812f009c38786bb054616e404b89db1626285c2cd840901622abc235852b234a25d2058c4c512e9009e0e184a90162164449d802681630aa457780b1018612a41548aef0162070c3c684e50b6e0dd2272c027038512a61548aef09ca02c21bac9890e590ace1eb8df08163070c4ec80b1050a072a158c3d507f50aa60e180b1004e173449d41c38da217e42f984090df62f140e1862105520ac45fb82b315de169c92085850dea09dc73d86cf23ed0ace4c889c316060f942bd926e85630aa42f985f90df62f1431089c3160602c429586d108160ac425685a724da2bba154c5f90be6102c15482b1095a18842d68ad70df62f144e18b0307ca1b44a5c90c28563070c2fc85eb081610242548969285e206c36342a98be617e437d8bc50c42270c58181c306ea0acc15882a923990dd65fb8991081610248d884ad093a169c3618aef15fa0dd45284621838617cc2fc86fb178a17ac20586210b4e161437a84ad05660ac415486cf23ee1e2c3638bf712ca47342e7462192de070c2f985f90df6) (ReplayFast.packedGroup 6 0x46023f6c3d929e11f8e11f80c501ea43023d2c3b5102617323cdc11f2a9d01a627f806909f51e163f9810e8ec316bc3e0475f87b21d361d885811ad11cb641291d5294647d43cb472b8f960f243d3471d8b52161c3e1805f0f8909ee37986ed00ad09a6134827b07591c3e02c89628dff0a9c16546f5a4ce240a050c0a1009a0062370c75511124be2358d41d21dd017e32692190cf2017a354c12306d650740c84667821246e40cb465f8b46196a24fc823122a197220fc41f019a127a32ed0dd114e02b4343933a8cb70f948e791cb153e1ed406e86598da24d0a31cc5a52659080e3c082c70ef5006600c82028be300642f8463180324fc2121c019048518b600c94508c0f00645d04603803236da2b2c0192885157600c8e78893b0064a6c440d803239b21afc01929a50d5e00c8f1c833b00640ce430b80320c2a1a9c0191959082600c8208867300649a9432f80323e5218bc01929690bd600c93ca85d7006448340f1803203c2174c01916590a4600c93dc84e30064354423b80321b82114c0192455088600c86b0841b0064948412180321d32072c0192451032600c92c2810b00649594081803249f202fc0190fc5015e00c8602805b00640164043820a4a9201cc5790b36488c2e0837b28e500ae2bc859b005500de026884c804700dc0648085007200043c783990f160e9402b8019010a00e41108001074a0e641878d0900be015404081d90046010c03c91dc8087088400083a5073200e41878d090f1a362c0908565073e15ac021852306a635f4699876506be3aa2021c5650f1a02043c7856b1245008e00c80850072088400083a507320c3c684805f00aa047c3c58d890f1a362c090808103b2010c2b2839f0ad6006c01182291f2a30040729383041a55ec9988823294606645e0420d873e08842b2878d1b1600e41d2856b0a460d4c6be81431a6503960728353041908a600d86550ade1594aab938123e612aa090c221187d036e08b93d0810b08840218039010a3aec0008e451d3e089430682291da902161108081008600e4042860d02423a6475882250c6e4bd446d88d910764a6492480db02e6385c7138dd3008e01e404941218c1a048474d86370476089c7378dd127463a9413886590e063a72138c63711b6236490b92990522036c70a95571c490486112860d0f1e15943c6856b04e23b3c46d812112463b7a138c22504771834114c31725e90216000856f0aca15742b58e391c764da431b805b0452371c0428e36845308a419740858c16000491b93a31bce392c381808484431c3c0214081808602643188039008630fc0008221010238e2110c001044a087c71941e3a5ce13f2040c2250436395a021c081008502fe1b28c1e80bf000402f8e391c9a0bac706405f9c3e0ba41768e14808700e404c8ddb008638aa02bc4f90c520c343ac40439d42376c0218ea11dee55d475040439bb63b5c03080011c8e088c75e86ff0c3205b470d8057008637da02bc0011c8e088c7748339255655c201cc03700021e3417a80390c1a181c3338e3725e6392201cc71d006e09c404086f5093a0bd402f803904420c640008057017e236c46c883b253208ec0f18e4e847700043c6877f0a0e4adc71f81e3806a197a05fc6390f161e34395865a80af0bd401b827101021bd424e871d00be088431681e3017e0bd401b827101021bd424e871d044218e40e8883b00ae23420f1c49d155102fe138849d05ea1c7402f81e30071015e01b827101021bd424e82f50e3a017c110878d188618e400087850cba236446e91e306ae201436a823b1dda392c6e0803503ca232402b83b9017d088602f8e5d1cca1e6c0308e5a83c71e343af8d8a80bf000411082271c6500e638e82f5093a00dc04082710dea00043c5878d03c6392c732863900be30e48f187d311b21bf401c41e38e3a0bd424e803700021e2c3c6863303c6017c61c872d23c638dc02d88d90e0626343e9871f1c91078e17a86330e3a1274138803700021e442b7855d0f1638cc72e8e550c1a00d4381803911b620ec0f288c905be092c3b08de903c61034731476184e200dc3b0871c8f37000471980350c661c0c01c88db10762324125860d03ca0b7c4228de90ec303244898e0e8e5b18cc61c91e311b21e2c3c680390e571bf43e9471d81320bd401b808104e21bd40008dd71b92377c6e3860d04363a2c6ea440d8e3e103436342f581020bd404c8dda85eb0204774803704e21bd477f80011c8e398410c849d006a0bd41ad87830f161e346178c4118862ca47ab9465020e21c45ed8825037e43745cb449d8102026424e470f813218c237ac6f51d0639ec38784590e391c3e37a870e8e3b032473f470f9d06000471b8e55043630fa37ac78b0f1a1c643e94667800218343048e4c8c6355e422e845f1dcd09c6a8880c104e1185e81d8870893b3a9cac6431f8b024cd218bce8511b50aa60008e551c6e08646e64081806e1e2c3c695110e2a1f4a01bc49d187e00dc7818ee3055215942b583170c92514c30b83410102148218bcc3f006e3c0c77185650ad60c7c28f8529062e437c6f084451de902060408316863f0c7c6284317862e55aa18fc0371e06141c30b831f1e25185e3c7878d0c921dea18fc0371e063b8c61f850b1df63bd4a8884390c8e020476640379dc602646f0844b0002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77409a89e7075a0fb41f486fb152e445c1819166826b06244bd878b0bea005c01485ff079a0f2409a82e7208a445c7e88941059202d405c898b1d5e3fec985877b13510b9e0148017026a075c1ce8fbd1f360b9c52946b18d864cea06ac1c1031217442e587cb0f9e1e2c06a879b0d6248041e487588d6307042fd85f50bfe0f441f683e9036e06cc37d877d0962458c4ca80b728f22a643588a5d29223f9206ac1890f1617ec2fa801703b6077401280d301aa0f344d883ad0f7606dc9a1479b83822b040c487cb0f9e1e2c2fd85f503b6077499d879f075a0fb40db86fb26851d664ca8a8d14a602dc1da86a88d632a1c51086d31531155e0ec81db0aad0c0e1c883d107da486416483030d860ed41fd868190e22094a318ac08a4f1f3c4bf435192b60fa41a88a66871f13241a8c5c3119a1fd48d9430fa45e12fc2648aba8607260c4c786d313390c0641288c31009097e8f4922c843b097c29b825f132a0c04582830312ca07640ee81d7071e1a0410e830f07220d443bb8a9c861f075c340830f13f229c4313887b14c22734533430f876a0f4ca1c830f14a10e3e1b789e886270fa4a54430384be17b400b80290bfe1d64582830106262652180c25f0bda005c01485ff0eb207044ca825f06b60c040c4875b03b60e3c181878d07e2279c9d989bc871f0d6c5268b048607076c0eb8b1112ee16043588a19078a0e3c4aa804114564cd2180c25f0bda005c01485ff0eb2265412f830311b6149c2d284d70a462554180879a92ab0f4c1ec898102a229c246dc35b076a0fe452888710e8a209450b43038a4e097c4ca85ed002e00a42ff88db06061d6246dc3d707b20f4c4e58b11147e29b2181c35b0b4a0ed41fc8871104a135c2918137060605444e588850a8225540ca86598e8a2832181c5a506b6135c2918583076a0fe443791cb03b6007c0148155031225c446d8ac70cb22a0c3c689e707e215cc9d983032a512a0e2c187d3144919664e68b11036219643d84a2b8d0e51aa293cb0504be26542f68017005217fc3ac835b076a07740eb8a830eee0c044f38a2b07f229444388745104a149c18a4a8386b62c2c526ca9106030c044dec30323b5259612f85ed002e00a42ff87598eb204d48ed4955876a29445824933945226d4071895686270f1410e425f932a24cc582825f0626279c2c0895514220f14a718a5292ab1604358896a8627279c1b58a53078a28445418af326de25aa12fc01f0052055c12f87cd14f60c4c1ad836512aa29a2189c25f076a07740eb8313137a269c1ea8a5112ca0fe24dec3b503ba075c1eb92cd14a225964388745104a528c08f9097287d097e014801f02ae097c189835b12aa2592189c581076a27141eb8ae71ad2293212fc9bd2946047c189874523ca247c3fa83ff0052007c0ab81d906b6097c4008a68937b00a400f815703b220b448f88a7283a0d6c12f821d078a26f2189c1d706262a941ad8aa107ae27044d1887ba3d221ea550c581076a0fe443891d515422b9c4e0953f13452a960ee81d7272d1e6e4f381c0861f1d14438879b062508760ee81d7061e08741864aa1940e21ec56a4a9d953a2862340c3d9076a16043404a9187b20ed40ee81d70b0229449fd87a48d03294434087a4926726541da85f5039a17fc3bd8a9116160f644998b0515b6167c550875f0b9a0104528886f0c1e472c3da905f0ce61d8c3ae93ea954307641ad89a906a92a762c086b112ed2a464ca8b0b152e173443791cb15212a5e1b28a6895232b6c4248a68939b16a44e64a838f9a44ca53dc5a921a929d63ad890294af1c847b549cd8f9a4af24dec9cd06ca26f2528d35907f1279e0c489e69483197c4374a3f87d207640ee81511c2128e6a8987da94570f5c1e989aa944b16948004a1d8af2170250bd4a3141b047c8ed481fa94a207a501c57b12dd27fe3e590e693eb15e485949f380463aba4f3c78d07e248024edc3b313b302d435449c98a3614fa484c595121125964b289c8939b27ec1b289f8939329041b58a5c938714f49e347018f6a1c042e149bd94da1a5c53349b3a13a3d4c10c90f693631b0c1e695049353076400f802903ba055c65e815a934b29b44fc93a114c1267e506908f1575266e1ae83fe933321c432ec82523aa19724b3c96701c628ba4c8c1a703812636011924c93133abc23a80230fce26160cc928293030f5c1ec89ce92ff005c012902b0f52035a4bdc017004a034c77286ee92eb272c1f68a3692df0eec6b449698a3e14843ad8137206d25961b083651489256e0c3878b079e48024aac5f503b217fc0ee834f06aa0fac3bd494590de150499f494193ea048c4bf46859e860ffa2b1c77721b1155e1f382be873b265405a8a10872b1a941ce87c50aae158c90c83950d090e761c8839d2432156c342493b8ee61d82494c6e90f8d248e5bc8b3b167a1a545a04907920e3ccc839816d2041241e4838f2902ce4102483c16302c23d8a15bc2bb056e03c200dc01b00220352478c5ad25fd221644281ac91d7160c20d921d0a7a15a427e48db8afe02dc99a48d387ae31a4a1b48d18eaa448c97c48c98a5a213626285c4908f15dc25f9558908b21d41ff483b899a12bc09b86d127f9206e29785c0902703449f948078ee61db402b48058a5e4b7a3ffc59d286d1fee1db905307f51fce1e78595025e) (ReplayFast.packedGroup 6 0x183c3438aa514a61d1c17283fd0cea1a8c4708917039a2adc49893d310f218ec3ef493585860e7449a894381a21aec53349359eae21c48ea886f23960edc0d082c30dfa092c0e6893514522adc4ee89310af24f4c9168a170ff618ec398860f0daa47149d749359eae21dc450857d063a2baa497c1d903ae295c79c41a185861bf412580d3039a25c44978943076e4974437887110ee472c41291d511422b144b1859b0af217249e9922d0f6a1fec2e1852b0c761d1430787310da21b5434387df11c21a8ca0b8197126a299c0cc81a109fe54a42b084aa958b250c4b8925d10de472c00f8ab10b4e24e486186d125ed2afe2c1853d0ba52aee0488de0956306fc10e4aaf8dce519a555c13d12892a862d3946e953b21bca4e89a0952f132471a4a45802e076c00f802507de275c30381e114892a462d181d903b60d8c95881430d0a21bc57080dd239e472ca4e85ad26d6417c15380ed150704dc6f74a698d2a15f41ec87fa94cf076c0eb83cb050d29862bc87fa8a47135c29b8522949b1694a1a4a4987da201251fc1d903ae26ca1a4c0652aa50276215954a80c70d241a183ac801f018c04e800e94770b648644a3391c623f2021c445008528be26c924c8c831a843204a2d8b560702515c2c123fd28961e7951a944316a42c1866d0cd214f43e685d2802b0054008815a86630cf4198811c943f0f048f48798928b0f5c6f889452a7d285e2cd83d906de5042180c301247921e61ec859b10f12836206930a94030ed42a249f9876e31a24edd04302c23d92058c0b11f8927460d387e884d30004134441f8b26107a370c58d0dc1270e1d88620907b062441e4597889e165a4e0c39b28f926f61b094c09363160c51249a98b06270a1cac7c9072918e629b863892530fbc49446158b06185206dc04d01b526762c8947a931f187497440278732009a4c5c0011ca109661dc82588f731ee43be45e383a2178a1d3c78b1ac90ca61ed8328841317d4104408b874e022a1bec39b284d0a561be829482bf40240af498387aa5202121c339048522ee1d888ba92ff0ec4943435f87d60d7a4bdc18727310bfe00082fe84c30f741304967879a531218bc3eb062d25962d788070f85258626b895b8a7254c24aac78b29ed0cde1e784330d860344126833726b5250687989f2926f15e462f4933847e4ee243dc9d10b810cce0ec83328e3b1f2c38e48058f16537a24ac0b71ea9102604484bb1f05034e069896a871f0fbc1d643518afa53ba187c5f50bda19a2173c3d729c24e2a11ad1e1218906ee1ae82d1046903561da83d70b3a2b3c1fd81030929034e06a878b01a60f340dd8419240106ee1e8887b01a60f342fd85f503b6075c40283ed07d206cc0dd81b712660b9c37d830f08120a1c34386c3126e0d444a08955071e28a4a3c898292ab2b2ca3c899c92832aeca3c898e926f2a645108a87071f166c254435190f60e3c585859b09520d442bb8aba86a3166c2548350871f21ec51d8a29143e28bc2cd8577071d1bbe1da91b4881320141f683e9036606dc0dd82e710f617ec2fa86fb01aa17fc3ec877d126e522c0ec90fb20de44ec2048325143d0b9e49980d3079a076400b81db003e075c35c82872a0a24dc38c87210dde0b9c0cc809106ee3ce44ee84bf120d1bbe91786ee926f42444bd493381aa2baa46dc5770762122a43dc0d3079a279c40242e7879a076c0eb86c301a20a1a069c2e7002e009406980d710f620144ad81bb235121ee00b802505ce034c4ad80d5255203540e48017004a0b9c06b847501a6256c0c381a1033e1e2c2fd85f513ce06ec0db86fb01da15ca402c0d503911eee1e78595126d149e2bd91be85cf03540e582e705860354954895a86770eec76942e7802e007c04880d5039607244ad81b719d1035600f858701aa256c1e782e72056149c0d281bf06760f9ca6d82c31a850cee06a83cf05ce1f3c3d48587205606fc8738527034a2a3419d84f30acd0cee014801f02aa2a5c19d8a71139e2864565813d01720ddc7d0433b952e1eec19d89c48f772a5c53089f901720ddc7e8433b983e0ecc50842e7951a03544ad82e707da0f9c1f78a97161627141ff886f239e526453443098a761492173c0d5037e00a400f80d512b60cec1f581550f96536c1738d45138204f44b38fec85cf035419d87cb21221a1c546895b07d62a5c2d494db05ce0f441e7858707fe21bc43a91cf0fe20c2436887090982174c3dd880501c6040c49994811dca268a402d011291625823ddc9a7145247244788a2c861300a400f8155152e536c0ec87bb06e60c240d2948b20de10243cf47bb83b243fc8b3901520f60a4c3cfc9a7027a287a19dc0d50676256a173c0d512b60b9c1f489ff06770f445198b0b15e635cc4e242e781aa27fc4ad81bf07e504d6184837281ab2a3409a80d512f6161c3cf82e70d6e0cec27787a285cf04d406a902b05ce0ffc4388825117a1eec4c58a0113b629223ddd46313291e7e0e085ab01aa161c2e9479b812252f2173ca97026a40ac06a897b0f16076c0e082e70eb30f244a8439d87b20f5451d4303898251a4a314135838203544bd85870f1606242d5813506b60ffc438882506060ebc1ce89951da62b021ced34108ea49042708572860704d40c4878b03b607741d683e906ed04d60c480d50b0e1e2c2fd85f503b6)) (q (ReplayFast.packedGroup 6 0xde4154824f03b607240e583c712a1068611e89e90456075c0ec8029002e007c04883791b96093c2e887d503960f1c0d0424f86ee08f601489e9002e007c11e8091147d08f64f4836f151900960eb802903b6471c00b80251822035c96d85690fcd08ae4f4802903b2005c00f81d70f35086e0b2816f1e5d07fe054913283bb1c84a2041cda4fe47448d941a387620b9a0cfc0bd0f7e4d1206fc2172201034e8b090ff043642ea061c57d0ff500a601480c3033e1bac12780df135a2a640698475034603741528a9f03ea20dc3ad892b03fe29f4424833314b9068e12789ad0aae4d3c52e814314f9034e01480c30582037c4fd89d7129a073406985fb0bda076400b81d7004a1b3406b8a770d4202e47da8fe31f7e1c8410d8fde81bf067c01480c30dd6093c4c081a3039a0edc16080d307f621bc8e780df03ba273c0ff8ae30b424e2c0d78a7101ba155a0ffc0c300521bac11540df876e1bac127898107f621c48ea886f03b2076c0ff823d293a0f9c06f89a4847b28649d08aca81bf06048e591cf0dd6093c4c083b70f0e1bf41458a9f263a430c19180df0c760ff433b86d911ca08f49d08ac0849f07640ed83ed277507fe4da908f134507760e68f5710de472c06180290dd651540ee81ff054a08ac4dc90d310921d6c19989aa845711d4a5341ff88ea4d0c2ab934f137e26ac4dc876527a507760618475039a3d5c43791cb239e0f640d180290dd60b040ec81db0b4652740d6931d0cbe0f9c152934f03fe050c0ee8a0683ff2994531850f0b9107767ab886f23964c741ec85a3239e06b454f818110ee228443a8851076e1e1c190814306460c9456889e107fa15e42e18a61049e041411541a3818600a4375819f039a0b040ec81db12ee24fc7ab886f10e24754847895728aa11d449c949d07ce0a944a4934f028625720cfc0c30052488438f8a7b083207742fa878d0bda17fc1f782e9039a0b042fd8275038e068c0cf923903fe2a0431f896327422ada0ffc0c3005229ec20c81dd0bea1e342f685ff07de0ba413a81c70346488438f819f24720b040eb81ff129a27ec5228a77097e016a0ffc0c3005229ec20c81dd0bea1e342f685ff07de0ba413a81c70346488438f819f2472073416082a110e247540ff8a10854300a40618a7b083207742fa878d0bda17fc1f782e9075e0fec1eb89c483ff423c56041cd81a62c12061c0290516034c0ff85b9039a2be454989ef06c62c443eb82a101860f9c4ba8a9114d90a860ec8017003e0a82061c9710b7210641b48a932402030c1d7839d038d0da6549828b24660da44e58975073a2c4413ac0fd04e90e760ec81db0b360f641fd886f01fa472c84482be86d3285491984c90b3a474c42382b301ba2b1c4378877239e472c45085c70b8a09d45888941263a143c570427583b2076c1f7945a839b07343f481fe839b00a41f6818901a607fc1b182750b72076400b801f0fae275c0e692010543262c1b48e66839b0b340ff85b9039909d60ff85b9039209d41db81ff0af216e401480d303b2005c00f83ed06c61f5c15080c30122262c7338de1043224f44f8841113c90a862dc87d707da17ec2f6801703b6007c01286c7073e3d5c1ce8aff14320a84303439f876e15e443891d529de0e7c34b893f143210462649520873f21c48ea886f2396267c57f859b07b21ed436880fd23d90e761ff8f5706d6296a1b1c02903fe16e406992e485cb0edc2bc84c90d2e476213ad28b03ff07fc13a80d30fb509d60ff80d30fa600a43c683ef059a034c1cf41ff83fe488401441ff8e1e034c0ff8a9916222bfc5588981076e273c1fd886f10e2473c8ea91c926fe2b8c1728aca83ff034c38782cd073a09d40ff8363073f030c10ec21d15190d8e06980290bf617b40eb86ff07ce0a941b18a8715264d0c3628a770d2a43d21b1c1d706de0ddc85d42758052034c4f789d706c60f6413a86ff054a4d0c2be89dc83ff005c00f80910bea17b40ec81d70cd207fa1cec02901a6076400b801f073e262c733836306d3086455d436383b2076c4f789d71eae2ac454e42e58a6e4d02149d1b3027a4f8213ac3b707f621c48ea821d0ff61a1c53380d115e64dfc56041cd8796072a014c029059506863c683eb240100a60148a8c8187061c1e59200805325ac06982c3018606841e589e70f1a061c90083eb039a17fc2f685fb0bea104400b801f005209d43e6809102aa0b9414989a113aa04f40718fec8527021c0ec81d729363d44790871705263e42172c01f005205544e9879f157109d63c68187079648041e883b707f621bc8e789e712862bac13a8a29108e269a13ac7ff138907362ff85ed0bf617d420881d912e228dc4f789cb14da038c1b181f90d0a40142ce87cd15e1068606182c301a608740e389e7078a09d4139896b132a294c48b89e906d21a041ff40c396162a3406982c3073a06840e68a3713de0b9457880c3132a0ed4a3c857b07f62b1c43886bb104a4deca8440c3946e0b945788943158e15dc061831c85cb2ac44e580e306de51920e6c0d305860e740d08017003e0734558821d12860244172857d28ee1fec3a2868714ce066455289e906f24c14043892e85cb26d42b88a28839b3d5c43891d5104a21bc8e583b705860e740d087890dfa092c49a899502fe51e486e94a323ca229c056811f0e8a) (q (ReplayFast.packedGroup 6 0x100c0b5904689cf21dc17e84e386de27aa092c2b90f0e14f40c085e1001a00142ef811f09c60a744188833239e20dc8ea839f0fde21bc495857d071a0edc1eb8801110a53c40b88125033a2064480876920be2c321c6c98705fe29e420d87e701a214042b489fd0e8a4b6c1e0838c89c705940b1813f026e2a3c3c3853d0302101c20283b7259a21bc8e588690afa0eac2008403083645ba1d5cacd156a293482f42ff91d629e217ec3b725990ae63c38181080e10142c083c310d2205c411886f122a20c4a518797023e1d1414e813f02c64b348ed8a7e853b4dac0d683d71535099e133818f1321099e29e82670a82168414e83d70f9a2bd415c87fb08ea0bc634392da85731fec34a8ac2853b1f342d4878d130e29fc0c38589129e2a242018eaf09ae29e494684c10d2a461a133c96d151e1f341db83d711a6346c06e83b7146a1be41fd934310e24754133429b8afa1a54429426795ea4dfc56142538b021554434882d093e52c453c41e78d2a0eaa0efc3eb05e906762038403027e145208ac5b11ffd013e7208228806b00d443081cf02e605bc0b482f1022901262d9948e807f03c40de4039853a06fc0ef803b0af201241e382d30262304412f82df030e00e416389510faa0004011898b1c420c5421b803f0e8a013c77d84ef0a723b346b186191e16170444388c30fd64754a9c81e6809f0f1c098803912a2008c1f4852b1f72108c183855d04e900e60df81df0076012460883c70262163c02780390a56067412981512015094e1e3858f0262304402783e9060e4c2c0288fb704a613f20cec3c70b1e04c4608804f05a600e43a7875701460ea40df81df007601241f481870196022c318812b003e082c1ac8779201503de6088131078e38f4133830c809f028c1f482d3062a013c133806504ea13b4281812b0bce158400f824901ee06f201cc74f0eae1d1414e81bf03be00ec2bc8049182200e415c9539123a22842e08599053606743bb8d5e853706fc0ef803b00920f1c16981311822097c14d8d62833b4fbc0ce849a8573012464640398e9e1d5c3a28c1101460ea40df81df0076012414e858f07d20b4c0c380cb011618c4095801f04160d643ad8775007235ba0efcb6900930a740df82b900920f1c16981311822097c49b83b7015a0fa40c382fd20ae0c541ad81df05fe099c1ff82311082308217ec2d30e8a1d5c3a79477216631841ea8c25205e09c215cc29d078e06fc6088131030e0edc05683e905a60dbc15c8b8507fe21c442a91d5245a1d1482b831503be0bfc118826704ae2cfa15cc36f015a0fa4169803b010e0ffc438887523aa204491681090e8a037482b831505fe013c05182750c850a7660883e9053a0ae4608813105a60f1c273835b05fa097c14e84e3015a0fa462f8087289a204442242fd878e0b4c0988c1104be2e3215cc0cb060d0a761f481b105fa0cf4608855d04ea032c1698131078e013c18a87570e9e15942ab8187205e0ae414e84ae85730ae4012456585a604c41e38c110aba09d40278315019606d412f81bf0b1e061c16185651f6e092424d868304a623da2b2c2c7289e25422aec2fd067a06c460883c705a604c412f81bf07d2061c06280a3058e254473482ff0faa0c543ab855705863a5a2abc2b5057e075c16642fd98220b4c1e38e3d05fa031413a44e3878e0b4c0988c1104be35b2183c12b0451097e97c87552751094e3a292f918220f1c0df813105a6135c27184e705860d6c18382530076157412f803b1b5a14bc2ab455da5f200ec805855780760b0c51c912e84a72e14075912b0aae429459c8b6516d6094c2cc857928e617022abcb8d0af242cc1ea8b4a89db0b4c330831485373044098858f0752061c2d8815125aa135c09585730d0613b4053931f252e03dc14d87d526ca400a276c0cb0419127611f839305b20a04515804f003d10662c780570a0510469828374881b11d41e7899d0fe6061c2c6878b0ae628bc12784db043a48ba1d3c6b90f9242421cfc405080e205a1cec20d24cd0e6e2c5884323ca047c48e882b27590d861b083651a010da62c387aa86c73abc99c435f88ea061c2da8593079e3feca2a80fd0fb2486487386bd0e72093c917431d8aee0c7200ac01525290d5e287850b20e10d4e0b88f2480a7014ca3a4339843a0afa199c23f057d0cbe1cd9202864b21dc450886f23960f642cd85790e022982061c69501850c8e2d392c4864341c483c850b20e90c5e41f81e4802f005c4b2430f802e2832050c017014109ee00b827a8617005c403405f802e017a17ac0170e39006600b801885d7005c2f84243802e090a174c0170c590b9e00b86028553005c2b242a5802e0e9a150c0170ab90a4600b849c84eb005c2064271802e0d7a127c01706ad067600b819c847b005c185423b802e0d4a115c017067108a600b832e8443005c18b421d802e0bd2106c01705d503c600b80f083b7005c14841d9802e09c20ebc0170475068600b82288243005c11040e5802e0832040c0170241015e00b80e4805b005c46a4029802e0202012c01700ad007e0168017845627a40eb81d90052005c00f8091041e0c3c0ed87cf03b608f44f4822b03ae07640148017003e024410783790bea17b433684ed0342087412781990049093e11e8c1106f1076e11e89e903b200a400b801f0122) (ReplayFast.packedGroup 6 0x1fd4203840507163ecc1c483810bfd0e2e1c583830bff138c1fc45fb8802101c2028ecb1d8e3eca2fac5990aee17b40568c110bf6179c52183e9128e15dc2f380ad1822163c05c85f513ed17ee056858f14be253c1f480b913fa17d665483cb034a04a411445ed8aee0cac4a7894b0072251c2f3c3b106d6127a2b2c0370391127e203840510f60e241c58fb2865710042028577097e127a14ac2950655145628a8a8e8abb136c106451589fa166420184070a2a22c43fa84e307fd155e08f812f025205e409b82288a47129c9bc820c89fb00dc576449f93c6123a230c7cb244100de01b8a8e875f1f2c45e42fda3aa2094a51865923c90ae63e788bc85371694291419d8cbe127a01bc29b1586118415c852b006e2aa44b6819d160e1adc81587cf0f52424450983af0792265c05a8a5506d6048c044881f02f9067617e8add033a118427e81bf132e15741cd44fd8ba20ae217ec5370571067615c8537057214ac56e819d138d0ae6230829b0572069c2d58ac3139a4af427e8b0d0f9e2c1c2ae858105fa2b7215cc9c708c20a6c56189cd161a168c9a087cf0cb60ae45834461853600dc57a896d0aae11845548ac3098e17ec0e085e7030e27ca230c037155225b42958af5098e0224230856511322254056881511e6043406e85ed26764d0c34393bc8bdb0a6c561455785362b0c57a896d0aae17d42f684c70bce17ee20191828beb00dc23a85850312169c01185730a5600dc2708aa92482131c05685648aaf00dc01194d489cf169c07e92fe85ff008c2b9429b85362bd427382ff0f9a16a4373910b0ba5139e2ab84e70b060bfc3e793c68be315fc4b7455785362bd2273c4e7161a2c1c2ab85a3138d155e2be89c70f12101c20281810aad139e0df896d006e2aa427389968bcf14c456e45c787aa25ba273c4bb09cd11862008403011211821cfc6230d4a0c2c9404135826a451a17fc39f05fd1596044856485ff00dc4e38aa912da12ec27382fe8acb1004201810f08c22254407429b8aca0a6c1cfc52b0a6e067456e429b8aca06042e385a30536179c0d381c1079e061c1eb8587006e008c4b693f7073e2b742d384d71f324cc424c886f026253c452a429b880e101414d45e78dfa171c3d68037155a12e43e984032315171e2e38555160e179c2b28b0d13fe1f2c3aa8a5513620ec43108adc8bdb00dc5544555880210142aa45c7806e171a0cec5a1033a49cc8e445e7932215962b284fc8b8f12e426089528acb15944b6456187de0bd22aac3b70afa1552129c75b024b050445d4037806e04920f3c423241500de4b682530a7a063c0f385830ac22c1c01b87cf15862bd42b2c4c109cd158651685d2806f14f42c1818f083607042d585d3247e00dc09c41e78a7a079a2aac695209a4dfa092c12509f9079e09289c7024a079c27e439ba2662c320f3c25312da16ac2aa85830ba60444561879303ce4e84a31882510e249741cd87cd147a2ba450d439b8fa628c4a168a0e8223106c1cd87450d66552c3438111250515762c0855c884b54c48f784cd09ba137c38a846b04561094106455d82fe1e1c20384050b3e155e43482b88aab1554129812509fa167c3c38407080a05fc2c088691046518ca5190dd1586047c05692748aab2b7409285550b0213f22aac253024a0bf427ec9c705ff06fc4cb42fd89c60f641db87a50cb22942129c94f04a616a417f89870a7a159c54a85810786160c2e987cd1512079c53c82fd083620b41cd891f071b1d143cc86870d650bfe09281bf135d0bf61e1858121ba0654056811f05fd094e54d82fd152a094c19dc7d31351079e20084050982079a129c33b14fe167c09289af037e261c3c38407080a05fc129433b824a26bc2d5853b067604540d884ad295a11f423584710096068219dc5ab0ba615648d881b10a410bf654d84fd135204944d782fd151204944d781890f160cec41188292396227c1c685410afe416c53c922514450e360bf87890802101c20288690b3e29fc7578a79098202dc247433b824a26bc29e833b14f211d420d92db250600de3ce86c30a0200dc89a433b82fe1e241c681930676167c08f8a4714fe1d548ed44fd824a26bc2d587cf157d0bf60df8986824b049429e856705f913b61e782f489cf100420294630afe184217ec2fd16190eae3aa952885fb25b42d183e5024a161c3c5853d034e4f1c3e782fd0382061c1d58a9f106e24ac3da8add073e1b4c57a43ab81c62b741cfc3e50286494c5358a8f146a473c4e1886f14aa0acc8498a12871b100420384050afe02dc43488231136518c24784c11511049609289a885fb168c1f281f5907603740d781f5106e1d6c49594af04cf4e9ca534125960e099c09285a316190a7609891da824b099c092829d13210ae64378f56853b2a3c1eb83b7057231a414e42b9827e06043c382fd073e15f48ea83b715860ae456e42fd87ae0edca2b42b9883618543a281990f2a1a1c97e412584ce0ae43c38181080e10140928a9b07ca0bf440b892510624c740d692530eb604dc1848a7e85fb261c2c4853d0afa29e41c693f9122a540c53f412584ce049429e81a705fa0eac0e042fd87ae1e1c0c08407080a21a440b886f10620bf427681ac875715f42c483d704ce049429e84e7106e06b4929813709da0bf443791cb07564fe432d8ae489db)))) (q (q (ReplayFast.packedGroup 6 0x31cc1b585f30a5614cc36341fd83fa335c65b836b0be614cc4098cd283fb1e342da857903120f548598a610d0e1a4434481fd01a209342c994fc83fb001492e887510220f2c3c687ad1566342c2c78ca905de1d1c18d81370d7a34d445d81fd12fd1b163628ca31e8a363a362c6c518ce3d1466b46c59706497443b88a10bf214ac29986c519321b1e17b8c928d8b3d146c84693aa4236aa345c3d519cd18d631a8da883fb07f43b346358af21a543fd83db87aa3392179c3db05110b5641c88e8824f0b0411f83cb07da06243098e6905e6075c15d82b7024e4b6416a856b1e790bbe2c780dd01f203cc08580571c4500d600287090e161a2c34986350ece1cc401a82ee8d7b09d404586b388fa02aa17bc475130a0bda351d483052d1a16214855c8d0709d41144681a6de4f8c64c4677a6ee52c464c4675994a189c6c842039cd2080a334c7450d0e14ac359886c8cc3132425f8d8e8c2318442648ca28cb700148e583e304660ff43da87b304ae075439a86d705c64faa308cca718ce102c651460386ca502a2fdc3d317e117d69d78a330e910e361c687968bdb303409e8d3e893b076424e45e7879a0bd22f0c55d2269177e1ec91c320b517761f692268bb70d0c2b2c11b0ac916f63e48bd28acb01e40ad45558d7216d43c58189086611d427a94448a2b20948ea90dd291a229a27ec58d12cd0d262ca86c3086611d4068824d09f2128a0f6c1ed0bba0d22192c3251ead138e9d38f98831f0ed4a4b4005800a063c2fa44df87d61ddc1cd449f80be147a00bc5af09ae16343c587a324321d441c88397002e49643e243958dba0e52246c4d70b6e14a2203c4270852101613d855d245d100e1ea9478800b001427e44018fb601621cdc5b30c210e2e8e58176871306c42574383823e24221c0c5b1030e11d44788573083e137c106432b8b3e532a17bc4750fce136c20f839c84cf16c40d081bc84cb135c47884750fce02849414005800a265a128cdf104a221ba0bbc7b50f661b443ad8266828b192409ac0090cd1031e06380cd003d002630e861b144900160048b07000a002413281350a5625545618577073e166c3c48177028a170a0bbc407080a230446688690fea0e240bb41e788fa05e209ac58f030e14ac299852f160e2c345548add0f160e7c26b85af14aa15cc54783b106d604d44e3847d022a05e62c7814f0342015c0f341358b5e16741eb8885026e04f4990877714d500de34b8a1e80130bdc4e38179161a00140bc852f0a660bdc004840315522b74547858f09c600dc57a839b1b0a02a41b99148806f2a3c3c9803708021bf42aa87db1586432c20d93f9026a3c52004c52b0a5e0cac5728979097e0024566432b8f1a061c4e38add0b1e16dc26b896d0ae612fc23a8ac285ef069c2b2417982f20014132c52f15b905e6002852b028a135c2cd85790b8623048e58405080e1e1c434838914ea1eca0bbca5529e22a3a0a2c009158612fc4b6400989ae061c4c44005893e265c13284fd00120012006c4d70c7d00263c485790012166c20384051f660e24911875b001a15e44a785c1118e225c26b840108060bdc31f8a72801b15e420384050f12166c7d983810b82230c8ea8797119a1fd41c492230bc2177c2ed85e710024eac3a440098af2166c0048a4f0bce29fa004c7890f5a166c0048ab50af2180c2e089bb119a1fd460880ad0bda200453f40098af21e4c200840312be1704463889705ee2a8c01b841b0faa17ea002c49f15ba2c1c13284fd132e127c1958a8f12aa0f642cd87890802101c2028005001215dc2de88c1118621a444e848d0d0e289427c84f31d6d00262e288cd073e1fd4a788a4a800b0f6408f800509ae0e7c525836b29e221bc43991cb24d64f4c0bc875b026e16b429440058aee12fc25b859b0f1214542f0800d001200142ef85c100d60e0c462836506de49ac3b4890d0ffa2074047814502ed0cae4cb826509fa0cac4aa838b0aee2b0a1c5c26509fa166c1c5432b921202b43c5859b030e0cac7578a7886570cac4a746598ef200a2132c03704ca2bb231fc539120515d64848595111228921cfc1310dc22422132c49f132e09942ba8b07161a265c547839f15ea25b427185f2873f1f24848839f21cd18c62d784d7034214a2316c59509ae1d54098853909fd15d624f8adc84cb2b7458684fd0aea25b4547878d09fa061c1db89c704ca29541b585f315ea3abc6c28ac314d612fc382426587e218b41ad836514d60fc43bb82648c5b17cc4be8af48c231f0c3e386e70fb5180e2038405030216747d945ff89be052409393ce8aeb16742ba45f5806e072a2bac181080a101c3c38579102e230c50e4251859a094228ac407080a06047d9449f8a2a265a1c1c407080a170424f88c107060e04434451589fa14542b28a8f026e05042fa86110aea15e40a080370bfe180c4b98ac914de00e452c836b0be62bec2fe87d48c07050409b84e30c0618b44ac8acd0be61f2455e462d8f16061c3f986310c5a25e2318c7f30f16061c2f98621160218b62db831b0abb157492646218b6a46a2301c0370802100c3d683d90fb225b45618a6b0d6e00e452a94f110ea225c17b9391155117fe2ff8b070c060f644b68ac314aa53c44db887715ea186645085f88c2316641c5460397a62c322ffc039117a29ba1c5c5c1119a) (ReplayFast.packedGroup 6 0x60c059800f06760e740e0833b17060b04265823f076e0fec43780271b2a300c05f90b507ce34d2013c6eb09960edc1fd8875102221bc8e783cb058215f43fd90b30d0e28ac01380ad0196196c60682f109b72a7c06e84ae85e31d142d38589030e35fc178853d033254a42b9439d9b220e74265c3d907ae303a1cec3b707f621c48ea886f239615f49bf87fb21662b4c6d58c0b0d1a1a6c861931d017e18ec398876911721c121c2c3d70bf50cee19d837f87ae303219dcd91076e0fec43891d514f64dfc6d44183801e08fc0c182c10995060e059800f1abe060c5c142598dd2424c68a4183837e50b40c1837f07b251e46c8418397862f345348bd0801f357c0598385001e060c67284f704b24974437869d04662e0c92e886f10b611d42d383d509561b4414b80e31819096623a83d524ba136c437887510b620440df8b9f04b24a0c96d80ad0d0e260a12ccb9f046616ac5c18023177e022412c80dd25fd09662d58189052e042436880ad26861a149204183801e0e146af80b304b233945c184db0676060c5c98b9f0d2e1b7219dcb8324ba21bc42d84750b4e1aec6518c0b0466038c14b86d10955060e35d8ca524ba21c442a82330d2e23a40c186dd0dfd09660078b83016609646718c6726de1af212cc00f1abe0e14059825909b606fc1ea83b7173e2f345e8953f062f15042ef425989b606fc5cf8bcd0d2e2e7c4c180ad0c19003e1c280b3001e446434781c0801f02cc1c285851abe0edc2d3847504b2003c35d8be907f621bc438865f0cba339c5d3878d062d003e0df8ba70cba21c400785fc84b30e74059838504b21e3419d802284b3070423a85a704b10c5e0c383170ae50e766af838501660e7426dc99924b90e7637080b2801f062423a85a70b0a1e343068573019e136c1ce4005800a003a38bc0050fb91c3e002886a8e0b001445b4613800a1f7a1c2c0b31abe0e14309470197864e845cf4385870a2e0c6c8840319c91bfe0568c1117d90e1667286e10d762e0c92e838510de300c8e7857101c606a46ca813d0f9a50fc1f58d34870b15f45c187fb070a36bc2b88c0c870b1a1c3e686e7250250fc39183eb0c920e1451046e986ca34fa370c1bf179d184e6af861301651b761db80e3280d1b166c793a11945184e30986c51b521aec1db83fb10e24754363d37f1b211aee1eb83d517d1184e5c186bb0c262e0a362c6c5037e2f32362c6c5076e0fec43891d526fe06fc5e146c587aa1af60df8ba68d77363c2018ce28d3b2f8c32f8ca68d27303432f8dae8d23339469f83dd2749184e9f18d9086ff36ac9f18d9486f71a5426089190e120dfc1bd91de88c70fb40c486bb078a08fc160861308c639a401380cf03ae4b6415b468f88ea16142d581890d76245c09c92db019e109c011855d145e08ac9a1465b811253aa306c5ab03121e3492684db248210a41ce45e3a3f62a7a27bc47528bd0fd61f587cd287d0c5e068824d09d24902178c0ed09b60872171c5d12441027e04f80d725ae4cda12cc18701a2093427b924083cb038c085880b101a473c44e88af286d02ce0598da6830747543c394ef03064a720dcc3b707aa0fd443887872a7e1a5c11992930307152412c40b39b5a072c0e48b831abe02cc0f284bf062e060a0c2c2c11265060e5c181b9098a12fc2bc85b505e2178c23a85fd10de21c443a885523aa2044a77868703064b6c6694183800a164c2bc94ef0d0e48e4056869d0d1e48b48e58475076e1e1c1ea823304ae073c306859b0f6a1ecc36886d70e62196c91788b70306061406e88b91fe6042417187688c1b4b6c6bf45fda4ba3d5c67345e3970612fc6c842e38106178a0dcc4c5097e0bc4171911908ea324c0dc8c6685c7001425f857919ae365455983d524ba166ca3b8a6110de183c8e587b50f661b5c36a81f10e6247120f2cb8303ca4e841718317a8aa3642171c5792a464e841db878705e2339c6ca83d524ba08cc2c990b324ee2984437887110ea1544343869d10aa20441fe92390e6602b48d5810f04ae020c171831685e317f46c841e585e207921edc23f05820fb40c4878d0b6e24a43749471075a19c439f834b0f010bc65748ca483cb2e0c0f283b70af254846d742e587d20a2632180ab8d7a09d42b783a9015507961f8804912fa1d6c65283cb0f1a339468a83d524ba21bc43a88631022163c65482ef063604dc35e82891a7d02ce6d68d5f076e2e0c0e581c90166132425f84c51b1e35ec2da8475083e079467180fd26163fec64d922f04ea36ac3688d450b3607f61b294ca83cb11d40dcc3d505e22982059cdad1abe072c0e481fd170615e4a9180371b564e846c78ffb07b500de2bc953f006e0b940188697070e0dbc1b5891b123a215c3f888a1281a06e438685f9016618340f286330a66492a1edcb8327420f6c6718d8f24ba21dc45085c50a5614cc17b8d7a87b715e41ed953e8d130dbc1b58c288c6b308c9f741fd9abe2e0c6d681cb039207f431a86910d12328c1928ca68d130edc2bc86888d2350b47fd8c988c6b0edc2bc92e50d260edc9bf8325123e1fd41ff861186de314a0fec3b7170615e431a81fd0c221a263498689064a345c6ca836b0be614cc4098d7e8d130c947a28d9483fb16d40c4878d03fa338c6518d8f07aa0344126859308ea298434394fa83fb1b145c181fd1932)) (q (ReplayFast.packedGroup 6 0x365432d8d7e85d732642048c9284b306fc2c387cf0b4e174c873902b14f61b9c257841d09e62422116c22d1b5108e61b58123290d08ce20d853d08d908b612c81c1045a00d42738d5f1706003c01a822d04b20b5411983d9047210344388825179e329467283b5062e43ba119c23917a2329c27380b5076a05fc2518ce7237a37c44c1854710e21a1c41292f9032208cc68b423988ea169c2c3878b031208e216ac5870f960baa12ccd5f006a08b40078349037e09646068ca505aa0aca12cc4750b4e061c3c589ff09d6159a11cc4330d86469a116cda91b222e0c00780351abe08b411c825907b251e45e7425984b248846d742598f161f2c5e883b528c651e44148825070e132c42b8871023606241ff8ca706d6096211ccd9104720f3c2b081bf099613041af868907fe21bc8e58c0d28ca430c06e86d1095d0d7e0c3878b181a168c0e68d3f212632942068c5110ea20443724239879e15846d7422d9b522e0c6af822d04710a2e0718182845b2e0c01a8405001e00d46af8b8306be36bc2d38bd30d760f3c0ef8c0d19ca038c69f86910dd208b441a91cf0eb62174437828b0f810d7e5c1835f080b10149fb8ce4880b06fc606435f801e1f2c6d7423b8cf612c20e3c565056900d601a8da681ab11d439c823a806b0d7c0e3835f01aa00d42028d5f0a4e166c1ec800f0d6e164491c85b502720144975922f0da21b8c36f87b505d224b40fd939e8a4f0d7c06a84051abe00d40078b8328aa42646738bd10a4e329a1afc00f006a0d7c20240d5806a003c2028d5f17060d242aa8bcf01aa3032206cdf1194910162028d5f1706103418e8d90881b23343fa83ff06de3142202c1cb006a003c1708dae86bf1adc2ca9239019a0a4c0e442f780522892170c5bd039108ce42a83b107aa08cc17094e8851f032c00f41fb876a0ec45d74035970600d40fd8d5b0076344c65083b9051e27645e5428f83f62e0c147888a852716d412e428f801e0f3c0c381fb170636943c5828f052611d42d9899d145e09ec255428f839207ec5c1800f0f1600d46d2803b1942344c1dc8d5b06d60ffc438885510ea20443f883cf051e3634177c5b7079e061c3c587f3133a28bc202428f87e216dc05c86990236042c384823101ba1b4431a41fb839607246af803503f636a45c1800f194a0a241af8d9085130ecc264857701721a64147932f0a9a124c45187f510b20a22147c3b31186233442a87f50513046c1c38df083f7357c5c1803503f636a212ec1870f1617820fdcce5194a0f5411983b31be221c443b88551142046c2fc8d910a560bdc436415b8b6a103208dc0b90d32097201ac1cb0392056c6ad8b830076003c01a83371b4a0a4c147811a82b7003c01a833717060a240e481fb07da357c3ec815b1a2a0ec46d78d910aee54820adc2df12f6183208dc187047e0fb440280fd2616046c0ad934d109e01e451282b504ee0dc43448100851f1f8c654830e851b021c1b6817a85130724a16803481571afc3568024806b369c0e480351abe2e0c00781fb059636a43ec88bd1a2a0a241b9836b222d00d66af8b83001e0b2c0e481fb1b5233942ca83cd07aa00d401c8d15076202ac1fd403587aa08541468d1506e634fc01a86e9287500d601a8d3e851b0b7c1bb860c851316541e6834909460a246738cd7196e166c46d4289851a0fa4a788875102232a41778288851b345c6858577081502ae43a881119520bbc055831a847333946c88403179d07ee1a48660806b0d741d8943910ee228443a87f1102221c442f85f310e60b4426487ad079a339456c834905de364418d932f026e152c2a78551117625fc3f281fb04720a341478035021918364688d148bfb0d2c39f9424865b0cb449345fb8776065a06ac0d50c55128e1ec868a880f1e342db8a2f080d0e762bc85c32422423a1c2c8251ff90dfe04a84a2852b0a5405c80b7173d0a5664c80b517850a4e264947e85171b44351422d87ae0d9409e81a9106a20cc8e7885d10ca21bc14a418387ae0a4a007c00f1b59009e2d183d7018615f41db87fb21660fec34d868d10de472c82f90c30c761cc41c2400f8166357c0078027030608b4618828b099637c416ac69310dd0a2e6538f570d3a21ba116c0b30306009c0078d5f17063fec65281bf0bf621bc43891cb104a4ddca2a8bd107b22f34a9f94f90739060e5c18d5f004e02cc007818305aa0dfc145822d0dfa17f49d08d908bfb0f641db83fb10de472c64c8a0517c615f4861931d0ff642cc339863b0e621a6c1c2c6d910ce1c3a116c3d9076e2e0c1fd887510a221c48ea886f2396473c1c286cb0d8a4dfc64c8c030d2e251454f90c3263a04dc06e86d10eb648141668c4503ee021c1b7822d0e06449a1c2c3b7070a4e8469a80bf18050e1663f80bf17c50dfe5c181bf0cea1c0216acd952742329a0c1cb83076e29ec1f785fd21b21b140c183850eea0dfc438882510aa47549bf8c9905aa19dc5e142d5830e0f1c101823105a90dfe1bf83fa870b0edc1c283fb10e247549bf8c991a6a2aac60145fd94f62e0c36281bf0d021c020c1c3b70d8e247c3fa868907fd009e059800f004e060c27381c08bf70ffc7ab861089ef1d2447f8704873b03f49a1433b8f1e49820c1c0d1030e16142d3818325da093c178c78f145d060e12687e3268603ec02b40279abe) (q (ReplayFast.packedGroup 6 0x16e4033831b03961f5425887d880cf024c2dc87830d0a16b401f814900ce12bc25687110dbe1b9c23e86930fa9019e0a78149031210dc3c185ad0a0e1f643ed90ed042a072c0338f4b0269019e2ca83cf0f7a0dcc1b090f9200e44348838f5321ee019c21885051126224488887fd11ba4cf407491151f824d1c489849b1e1219d2049c5b903921a3c2dc809301521f541cf81ca808f011402340938126062434785b90d161c6c28c87c9039616b451286610ad2159429445198d1e1a2c38a869101f203cc04985b90b5a1f541f88049131e072c8f7910b235e146418580570c3e140a345c69101261a142d6868b1f624d72348c5b901260c6c3ea81cb0d1e16b4258c4af26ba1c4496e8a248127243c0a7868f0b7212c405485f70faa024caab80451212072a258c5b90d0a1a3c7ae87d5029e05243c185ad007e1a4434587150e3612c423e847b0d2709240e58189079e289442793288d2348d437184ae8d170dcc34580992a311a3e51385b90d0a1f6c0e5839f0d170d841b991088d13200459b4685807e0b0a017c23f005d12360a8877709190e168ea83848d032e3c8798b1e870b40641c246778f22443a308c84b0b5a12bc8d892670c2119d67ad911302da40f226ecb8b097a2dfa16dc4dd0a4900be10282db005e0eb224ec1711e510b6e16d8207093919863c5858d1f3118d62d792968c6311c4236861f254118ae0d8896089bb13743be460d89ae4b84049835380e23ffa10fc28f0332052e0a58a3a81bf16b425784ad274e11ec32692c081a7034c06f821f044a426a06fc0df21e105860b0907a825b3204096817306a515b62b6860c8c23496c37d460d8ad653441d646058af215dc66e427d84fa4b522f5c2d10246539a2f0c45f08a63dba2c8c3d307aa2d122b2c6492929157e32484708aab0c2c3b041778a5605da2a5c77706a9151e11f8a488a4f355405b8bba8a47108c235440d81e654921d3c04b24f50e3e3d58e01015500fe01f928a860f1e3411f838e845b1034126403f8b7207240c3803f0f1a16bc26b858f0ae611f423d85231b0a1b9c75783a719520f2c1f8942d226608b49f781a1060e085400e81290eda1dcc1858373034a1ee420a89071656149c20c8c8919563ce2293cff90c3e3ce2291c5b9007e07240c3878d0b5e135c2c7857308fa11ec65483f10c62099c11687730a4604a482c87db005215d227dc16322bd0e062c9838089e74fbc38c920e881b061c2c980d108ea17aa116c22d04510d8620683611a5907be26481ee881b0d8420644db82a6052c00f440d86d633e219fccbf100233ba0d5c3651a8d04760608358822b1a54384403f807e2e3c2dc81c9022a0e7c65484d703560f642ca878b023a00fc0c385b10ae611f40d084050a5215dc3ad840d29e22d420d5c03f16d1045608a81ab0b7200fc08e84db2a1e500c19f8b6d17222dfc5ba8b61096e1c9a08ac5b9039214e426b81ab007e16c496a811516d22e3c2cd83d916be2d541b082d112d10456608807b0229136e96a81c8867f166c2e088cd0fea2da45c6880116bd06ae279852b01ba16e401f811d2806135c26d84fb03561d6c19f852889f72e3c0358b6889b732a42c783cb0b72069409484da89e716e40e481b1022906ae01f813700f606ac58f44db841a0722265c3a126c50d66169835888671b04357802486ff406c1bf440da3824f4a1afd0eb0b2e27b48b640c987b20f8ca9e407b818a103201fc5b9039203242ff85b11952304406281a1003e00fc08a8539041a4d74867809900f506f62bc85771b410326064811d81a2061c0de40c9823a16e40e480c92616061c26b858f195204542958539004610cc7cc85c508fa23343fa8d6f06be4b5407c820d00ae4ec21afccc306bd03260d88ca9029e052406444a382d2454a219c4c5097e35e201fc3ed007d10768af907b02d23daa204c0951f5a13ea15cc5c5232a043a08ec187023a03440deceaf27e6008a08ec11d0af215dc6d0811d0aee32a42c784d70b7207242d881870f1615cc23e847b03420ae401481150a5214ac29c84f30eb619343bc8373095e03e4049840927a624ac45094c90b89047665485b9039204740a4822c823b16e40e485b1023a06f41e8840589ae16c408a85290a561d6c911411d9952163c26b85b9039216c41e580f301f2083402b81a5023a0b6420281150a7210541b98408881b032c0d04409920e13146a54047808e2422202d5310a5214ac3ad806a866f061419b428f818a0a3a1afd4f11a450c5e16c880485d718ec1db922d29de122c39888e68573439c51286b90fb10a561db952084ff08fc160827e84b32dec25e8b86845b08340a780c98342032435941fb85b208720b0c161208903560c382a90c0a09044024035801e00d42c3822d20561f3c0fd86b7136e1e8c2af85a724720354a04813883f709640e08035045a003c1758b83205609641af82b925120a540fd868909460c5c9938bce83f707ec68586a917850ae601a822d0572003a1afc5a70f9e40ac14a8d51190e2ee49a288291022196c55f8d4c862f32645cf8c7318ce15fc2e342eb801e08b412c9099038109666af8035045a003c81587cf21ce424435285a70b0e174c3aa868904b206fc1e78b8313520b9c27986e3121202b49fa841509960bac986886f10ea473c408831709b6300c32d8bfe862f) (ReplayFast.packedGroup 6 0xb6465480f105c905f60648b69063a230c8ea8d6b1a023fbc6b6412788163332064d28b006e00d429785770fd205f40938039097a0324911417d96d24a2c2e78037006a0c74462926b097e05f461a436d85ca06c407c80f3041a015c818417d8a5e0db4043817d023e242405682b88b9f2da42dc87d5097e30d41b6837922b116b62448f188b231d943fb45058dee02aa25ed4911a590af61f289de838b1d8c27b417790922fca033c36b097900de9458067007e1fa401b81770b7a0af20bbd28b038a00de0bb8505007e1fa40338b7b1b42327401b92891b39147664e83b3180e34ec2ce851b87ae180a282c1771aa913764828cfc897b0d9467a44698d3216420bbc7e900ce05dc01f82bd0fd2282c03342bd8b624c2c86c80fd0a361474a9581fd859a0af20bbc7e900ce00fc0bb8469097a12fc2e784dd167a03f4a7a859b076612bc5ae86d103f911a60bb85cf08d214145c782891b75141601f8cb488d316b42bb817708d2548c01f85048bb3134c434446982ee00fc2bb85ad171e166c2e188cd0fea2cfc1d98b2508d105de2e78177097a12fc5b3417782ee4a2c0e2c5cf0b2a1fa43c5803f0b6206242dc87d921ce424431186c90cf6493a0bbc5d9038a02e40bb8d6c838b2db42cd81c48bb300fc64645cf8fd24a2403345af8dca30d22d6c7e929ea019a2c8c3b31d260e1c05e456587b237c22a8c3e7256914661b28bf289370f6460c439d86d62fba036c595212201b4040402f800200ba1c2cd21211e31da1bac37506db0db498042eb85a215449c240bda68a02f4a5942858a660a1432d42a5814e46bc98f41ef8af62f1a0f3d36f178d05de2bb839c829733bc8478c6a81d305440a582288127472c8e785ad22064dac98e85691505019e28c80e900ce368c04980e921e6301a049c09302ee533ca0c4177807e0bac07482a503ce07bc033838508620fe40bb827d8af236820bbc877114221bc8e58da30b3605dc97841ef87660edc64f406783ce16e426f82a501d2019c24d8c071a7636844fc92e280cf079c049806703dd096636f827c83df07bc12c42658a72099201bc4c9006d097e1e4825e875315a41d440e988fe03a22adc18729d90eee1dd85ea880f062420344cb878a132a07bc3a101ed0d0e1a18c548a9b00fc01a435d86ba365a2a2c3b514a112661eb88848753156c24c4209843a0822045c3a901150ade1f682b683cf079c28cc0e9012635dc2628b7a896f1e2c0c494ed08fa16b40a8865925a9079e0f387e889370f541eb8be683cf1e2c0c4928b12c2079ca76443186ca34ea1cac4af0c22193437a40e9812612fc25b8b73012612fc15280e908610e2e1ea83d717d503a61ca838b012612fc2dc80e90d010e2e04984bf054a0e2c218c03f171a2d2c10a8b3e87170e5484c8577012612fc152803f080a2d2c5c78b3f0b360ecc2fb8545071621ba202c3d507b22d321cac093097a12fc5c3438b8a560e2a1c8c579076e21ea1c2c3d507b2337a18cc57b076a21ea033c5b909be019c899427d8dc609f2152c2a51aa90bae0a88960854b024c25f8b6881030f2404087a6838b00fc0e2427d80521c44512421587aa18aa074c6e7072a1f242d7876101d21cf20e2c56516c506f61e283770709024e04987e881d324ec1c882a50389024e0748507012600fc0de860519de085413e8319080a10c41ec859b2a2a47ac2e1921105d510c666f93a118d9101659a8b490c5a2d3213ec49b0b222d342cd827c842b12340de849b169506f604984310a3206f414a8da2837b024c21883d50a3208540a8857901d210141ea803f037a18ac5a142158a3210c42bc803f012603a424d821510e221dc8ea88a129de170c2cd8b430d422dfa10ac5f70429146607485b909be10c404983d5007e03a4033849b2266248c5304431812600fc0748431037a2e44a01905d2a4110c607485b909be03a424d8b8c812703a49048093198a333c01f8b4718ca10c41cec39d211e1a842a685d8812703a4904803f0a321a240a8809307c61012049c09316d9146601f80e90b72137c033849b20b244cc5b18b6b16721b4428c8b6684fb00fc24d8b45166a2d241b283b30b9d03a607485b1031216e45a5868b093503a634785b1031216e413e868b007e126c074857716f503a62cd83d501d109f601f86750d1e32d42fb8da310ea20445c7827d09351a3e2d881890b721a24345c15125aa072c079865981f2165426b80570cee14a432c85748d13126c5b4427d817209f2342c5b90fb222f233ad28b17a61234033462d8b360e72315c6a114c117de1ea8df08acb2dac1ce8b38881735ac2058d6e8a330f0448c44b1a95a148a24dc03f00ce12c46468565093614642cd839d1ad9126e01f8067093612c42dc93db0a32024a2b2cd550963019c01f84b1037a146645e836106e64562282ccb5193a0c7446687f52366320a0dec1bd0a0a548c6d193a11b7d14166598295196912c624d80670b724f6a14ac5790529126e01f82c900ce44a2218cc650172331210ac689168103a693b83b3167d02a61ea925d1be232ca049cd7119a2323c8668d5880cf16e40e48067007e16e407480f301f2024c05485f70faa4c540e5813585522422074c0670b72024c05484af23621f5437187110dbe0ba2049c067012616e43ed862d0395019e2dc81c900ce18ac04940678b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x16f40f7417d9a4e05f45ad414b80ce01fc2978c071a7609f4aa0413580ce01fc01b83611b2214bc2cc8d3b1aaa0f4c18c8bc681ab01fc033803706c203546878d551386301a06acd351806342c6a8813d0b3a0ec424c40678fd24a2c01c8037011600d4297806700fe07a2045c07f006e00d46aa852f0b3236846878a1d06d65472035c74b0ea209c2033c76f002708f4035814b002601fc01b80350a5e01b469c8d2707b2022c5d9806725f21d545ad85f90be623341ad87f5224637c463e406780ce17cc5ad408b87b2166c040c57b140101b6297859b07be1d9414485432445004e08a814b00fe01ac09a83cf0b2a061c3c585b90fb2424487381e107d207bc16989510cfa01b404087a1002609ac045897b1212035410590c683df14bc0f4cd551b3a2dec1b68d0e83c335540f582b8826b04540a5806b00fe00dc2dc87d9117a07bc0548285242604d20a5c07f00d6166c01b814b03c2150c2bc8d9f1b2614bc90482a9179215e401c940306da34420f0c14b00fe01ac01b800f015223048e5884903c207a46a28d3d064a349a0f4c07f015223343fa81e91aae4d9c62641e980fe02a446191d51b3a00c419280f11909078601b807f00d6052c00780a91182472c42488c31b42078469383251a7107868ea8825031236742508031064a2edc09a8cc5190a0b4c84983c5000207a20a5c07f00d600dc0a5857924e2367c6c982010a5e473c46085c50992500a0a5c07f00d6045415e8c0518120c945fa406b80fe368c0fe825f00fe00dc01a806b0efe052c3aa8c1128621eec0af8d3b02821d94836414b9a1e26f469d406b83fa097c16b807f006e01ac01a854102960fa401c852f1a1e1fb41b583b110e221cca65885510be49ac36880f10aae327448480ad05ca1d1485181e118950b960788c9d144a1a1c4c184af01fa336a16bc1fd04be00dc03f80351aaa0ae40f594310a390ae660389c31a1d0aa669e8289909205042c8406b80fe368c0fe825f00fe052c14481150a5e01ac3b281eb1a750a260a5807f006e0a166c880a9119a1fd43f68d0e84bf01fc6d1814b00fe00dc6c8852f0b92368211ec07f1b4507f601b807f02962f1c6c88da30a5e125c1b78c4a829701fc6aa413589ba2eda08ac03700fe3642064c2a9034902a62cc881a80ff04543f4928b019202a484c8577006e01fc01a852f0b32170446088ab0b66052c09a930b21b21be407e81370eb6145c26984b508fa11ec11e815f121221fc0fe423da1b24c2c0a6830f03b610ac3a88418826b04d4675414b822a02a49458577006e01fc01a852f0b32170446687f507aa17dca7891b318ee07ac64141158fd24a2c054803700fe15dc01a852f0b32170446687f507fe0d6c07888d106c102a62bb803700fe032401a852f0b32170446687f5118647542dc8115047a1f6c91080a9029508f608a807f01921fa42bb8037006a14bc2cc85c1119a1fd446191d503fe0e141b583fe822b01fc06487e90aee4a2ca168037006a14bc2cc85c1119a1fd408a80f1067d05f62f98d44826b31ac1448b4a822b14bc2cc85c1119a1fd49b3925d18bd03861e694c681070f144a8407f822a03243f48b69097e15dc01b8035201616642e288c1118622ac44e928b026a16f403f930b21b204dc3ad85170aa6323405c84930d3235aa03fc03701922da43f48115251600d480581350b7a12fc2e288c7102201fc36886f30dda0bdc34387d119161b94619407f806e03245b487e9022a4a2c01a900b026a16f425f85c51186227446088ab0b3215dc9f7875b02fa02e414291a105720374041807f063604dc28b855309aa124c24786990d3e4e345428ccb10fa038438b417d822a323209ac4bf0b3205f208ac1150aee2da42a6852f097e16642df80c90fd20fc409a928b0b2a2f4c17286f30dda1edc12f823d05d20b5c055425f918a49ac461889d06c216540148557144a242434380ab015a136412f849085cb50b425f854d0a5e15dc2cc85bf1182218c9f782e506ee2342172c75b05c904d617987e88027004c00880cb02690bce078928a822b2da42a687e9019200dc2dc82f30fb641643688d6d0aee14bc25f85990b7e231c3f881151ad50bce2bb854d0a5e12fc2cc85bf1182218c1f885b925160f2c1ed81ff07361d6c07882e5999a15346968d0102820bca12fc40f0a0507ae169813104be3042053c0a711964fba0f4d1d5104a403a08ec78d078a254412083eb05a60624a2581eb03d2076c13a93ef023a0c6a064c0c9063a00dc01a84bf248e23343fa936705ca3182205c2450aa10db61b585f2863b2e3c172c03701920b941b6928b063a23343fa93670aee12fc01a91eb0eca102c616441186b62342205c5b9007207221b6c0c906da102c2bb852f25e223343fa83d91be22cfa205c03717050db61b682e528621a121b6c0c9006e2e0c2978b8d0aee4bc446687f51ead0b9606482e5063a23343fa841107fd0b96064803716aa0f642cd857706d60ec4075887a819335bc5b480c9063a231c40884bf0b5e32320becc8d117e35b2093c9bd16b203c6654858f06d9032694580370b722da418e88c11186472c8ea80c90fb203c445e85b9006a21242bb852f039200e469584bd1a5e306c91140f18b72032401b803516d20c7446091cb109212fc945857702fa07240938d2d047e16540c383e9100a) (ReplayFast.packedGroup 6 0x35b41d8836b07aa0fe443b88a125160efc60b83b900ce1e345c681d1070236221dcc06707720f067fd8cee877335b46d6852f00ce2e342f98db90f1a0ac443b88a11192362423a83b8877f35b41d885b90b3a270c28d8dad09be351a1dcc41f07430aa4557438f839e003a1c6c52f038d0e162ad8034862f0c5c197437d879628aa1a4d1bb0bf50cfe0388156866b0b04338432d8f121e1c6df431986d60f541c84181944a13e4484406981da01a2035c3cd0b1a01ac0c0427b8eca09ea18bd57b063109762da825c855316d418b41e18a560aa2074c3e901d1062e0c581e0863b06242a34319874217f212ec7f304b90c5e0c4855c816302c402d41ff8b3207fa17bd039225505de60c817718190bd65fc8a9717f90bce01c930718ea31e42bc848a85d3176412f42e1a4ae1fe216dc5b502550aee83491250a1a446a15ad083233614348c441ff8a5a07fa14ac3d507b22eb2149c8492382266a018cd610062357213dc32d109109963ad837c84574e9c32794a6831b063420540f789de03da01cc0390fd1071e0e78034822b474415940f780ca3eaa079cf3f261502ce222918c814f03cc0594085a102144c8c1403980ce00e416f9455014d00e6033803925163d14166403984560b7c053930b022a141c2dc82df014e4a2c1e383ed031250f401c8377038e03dc755902f056a021415d42578eae1d3c12741c78742071a08ac11503e200d2042ce690109092629188d684570b7c07e80a6842b0b6c290420396ee3cd201bc1cf006d074e0e9803683ff15e401884c31f75074e0c381ce814f1fa401fc0a7007e33320b0c47525b5029e053803f1a0103ce0b0816d02ce4092059cf371ed6058c79640a78166029c2dc82e90395029e03385b90396074c01c878d19c20f1c1f881ff01e603e405341ff8b6e0fc40c4831b201248bc37686f30492080c734839b133a09ea0e9c78d03a502ce01f81ff0b7202cc03341ff9ade4a2c170800f2016019c03681ff07c6549c36885b5258907fe2bc80391a5d07c60c481cf9d5e008c13289608257039496240b3879202ca072c6e308ea0bc411580e5084e50aa040c147025500fe040803f197102ce3aa88bd29761f6201fc0811696085404081890b7233bc2bc83b701660fc40ff839b0fb633ac82c84c90da21bcc8ec869718d600fc1e2854d0406166493c85c307a6230c4668cbf23aa1fd408e922d07fe1d141ad94328167020467783b70af233c42cd83d9091633ac0598bab039e446403341cf87b233bc63593a113ea29842e482e10cd2336a059c3d9076e15e42cd848b237a31ac14a854c810302cc0408b550f160f5403381cf176218841a48d1d18ee13246f888771142074492382571a11073e5aa857b076a46fc1588c7703e221da040c0b316aa02cc1ea81cf0a9a02046908a6124f21a1c25f93b51a1d02062cc83d51a422ec44fa8a6124f2100c04086ef0e8a1a1c2628d0f0a56047ca9492db1a11073e059928b26120ac443b88a110e2475463b83851a4200c46878579039e07440548d231a1200d43c68380808b011497540b381660856033928b19c20a4a059d28b05d202cc1ea8b8d167e15e4a9f8b8703fe0852172c7d522d508565c78b3f039f08540e740b3a5160b941ea82e10b7202cc2cc82f30af20edc56f42f38b7202cc01c8dbf035607fc29785f31b710ba67a2806685cb019c2dc82e1016600e41728579076e49742e488710a5621b48ea838c85cb01b46a342e1806e17fc6708037041a23c214ac3d90af20a5425f83b70b320fec8598a6110de472c30790d30f6a1d742fa4257870200d20e7c3d5039d07c645080a90a99074ea6a8066839f17dc437887110ee27d453091cb10aa22840e741d18a6621320e7c60f076e15e42cd87b527a64bc42e186d70daa1cc4299874911f223f430988e31152074c0e881cf03e2133c7f9810304ad0a4616883b910e20a4442f94cc85231e1c437887107fa4754392421185520a4203bc21100ee12ba16bc39327d10ae6389871f20b10aa615485e103dd0aa6226845908b63dca14ccf8121fa111c7bb4291aa763dfa144c0550859086e456821b203a05a479242858d7e1d44512406b850a1bb437987b700d502f61df80bc801300249504221866a1bd20d7d4a11a3106063d392190c46088205dc3650175044e437854f23f902ee1ec8298800b06041da83d90f12173443886010b460ed42bf83d90b9a4cd424c87a510de02ec08991cf000a06ba035c3cd0b1a01ac1c742858b660fac1e687c7052216343d593e700d5005e1e680170d5a0b9a0eac1d303aa0ff213ec3c123ad08ee260823a84e30f2417a426b8b0613fa12fc3c30e59076e0ed9316847b0b4c18a423b8952150462d420b8f4e486431186c90cf208ea0fec53b08d907be8bb919708aa3e020f4c3790aa20dda0f0c23f07ce0c5a0bed1052212121c7e0414ba28e3f442439158826b15045de40d58f1a1ddc271408b830e0f2c183407f9952015c818801e80cf004c045928b00ce01fc01b85b9006a14bc17080d51aaa0d945bd85f31b390356693843102f9022e0458067002601fc01b85b9016614bc69d80d5026a2df46ab83650be607fc6cf413580fe019c2dc8037016634ec2bc80a9119a1fd44008d5481ab16e401b814b0165029e30380a70491022e0458037026a00d4009807f01aa)) (q (ReplayFast.packedGroup 6 0x78412885b100b2439c49082e70dc612bc07c80fd054a06dc02b83ad12121d0c42740398396135c2c781e100ce05e417f847d0ade062433b82510b62027429480390faa042496a87710ef203e4253802500ae3d3c074842b243d04263ea82f506e645648a881c70112110c21c8f6b22c20d8c8a3403989ae02742d885292616072c2c781e102f20bfc23e81890cee07c417a8251040e1234185831b05e20dcc06e80f900ae0ffc43a8811007208348648393034a02b40848087011207ba01ccca9085610643a2898f0072070c25d82da813b072c26b858f03c205e417f847d031219dc1288151029e0dcc02b81a106fe0fc41cd830b1392078c04e437f85ea1f548ac81b1202a04140818f6b082a3f4217fc5b103120bfa0bcc5b112c210340bc436d816e4952143c3b30c2e0fe211ad28d050d001611a800486d30f5c992925286cf41cc2518f6286bf0d742218f8486bb0a64059845908823dea059c45d08b602ca14cc29921fa117c224918486330c6461a423d878a08f21abc31505a60dda174c357229d0086174835f0b2e0082192c36f06ce34b218fd14522ae121c7e7431986de0d94616430f8c520da2174c35f05d2114421c8f7a85d33dcc222917084730ed411c411d8b021e1c0bf886f05d221c2041c78d023a4df404142038b0e1caa0e2c3b707b2167c1b78041299615140e290d2835f14ec0d74113827a266c089835c82e30c3c101817302e23c8a187cf3120ea05bc80f430d9826305c34a8c0686030e94000830c85eb081c1b581f504a300c40f041d383a607e412842f38b2648fa0e2c6730e62183c0e2400b8016222a02cc00b00b10bc6005941a85db002c6da42db8016366215ec00b09a10a4600585348503002c69b4251801634a2123c00b1a8108460058d52840f002c6b341ff801634320fac00b1a3107be0058c3a83c3002c5c241d9801633620e9c00b199107460058db0839f002c6cd41c7801636020d7c5a303e9058629e850082b703f40e0412b87b20c7a093c57f016e199a01cc00b192a341c6c180391a6103c610881e101e207bc228917a81e311749ce40eb9ea644240838fc08153002c0d7406d8016315a033c00b080100fe37580fb095d00ee2d3857280730ef41fb88810a920a4201bc3d904a100c6005803a8057002c12340138b42234a005d28b00ce004c00587e928aa019c0098187071a00fc01b80310fd2019c009800b00da056c1ec859b005600e41798df10b9221dc30c8d1e80db00dc01887e9005600e403380130016153419b806d01e233dc1928cfa807f00ac01c8b53006200dc3f480670026002c192815b16ad00de0338013030e071c01f806d006e166c3f4802b0072019c009800b19fe33cc0548c6f152e056c68140a981e21fa201fc02b0072019c6824037805600e45a74031805600e40338d228057002c03380130fd251540338013030e073c015836b006a1664297803107b20e441dc8db90a5e00ac1b585f3171900c6297859900560dac0338031006e36f4a8e8a1c806f14bc015836b00ce17cc0e98b90806300ac1b589d10a5e0e040338c150be62c82015c2db007e1e4c0338013030e00ac297838e8057019c01f8793077a00dc2bc859b0072004c0c3800b0b8200ac461868723aa03ac05481cf006102a601b859b007e1e4c054800b00ce004c01c83bd00561a1c2bc80eb137a0af4093818708ea058401180fd0b6a326c92682f1096a093c2139459019a0c3c6928d2b03fe31ea093c2f517bd03ae2c983cb047e0344654828708ea0dfa054c03f0f2602a429780670026061c1c740318062321a054c03f077a00dc01585b916ce1a5c59c854d024e072201fc3b91ad900de0338d6e805f0f2c0c387e30dd60b0411f83e706760cd4103802f03b20a02005c2db0016019c00980eb01521fa401f8189039e04ac180852f006e2ea41b68ba48257331c5d383d9140500de01f8301162d002e033801308ea03ac3f485b5007e0b7c0c485b9006e00d44de852f07721f5c09582c91d2e44bc00584eb207e44e417690a882571fa40c48037006a02a401f80f11976074c66040eb8fd202a40338ced007e06240338b4d002633441b585f30a5e073c67340a98b72072c3f485b500ce004c0c4812b0fd2019c00981d101d606240e780350a5e171412e84c9015215e46dc41d180ce004c3f485b503a20f8c2cd88c123961ed436892c4827304e40b08429063103ae945806700261fa40c481c700ce004c3f480eb0c420efc2bc8b8c877f1fa401f81d1015223343fa87ed16d103ae0e887e9007e03ac91e8823239612845c340eb9632019c00987e90312073c2dc87d908ea16d40e8803f006a03ac4de83bf05923a5c897924d0a7e107c1549266877f1fa40788b5e8633008c15441d18fd200fc0e8879300ce004c0c481cf001e166429783191add07460e882db80ce004c3f4818905b507462dc81cb00ce004c3f48189038e07443f4803f00ce14bc1dc8d7106da36f20e8c7e9007e0efc35581d0877f019c5c883b98fd20e06033825d002507460338b1b0b8e2db2033c1d10fd2019c01f43178df20fbc5f042efa1b21be418b40679ff6019a0e9c57906d6547405441d18b72072c0e8806705de1fa20e8d28b03a61fa40e883bd0af24a2c01a80a9118647543cc868700ce11d4203942e83a3019c1df8c170782) (q (ReplayFast.packedGroup 6 0x2c417b828b0ed50d8e7e38f9f0a1a3f0a047c437011d0af621b82bc86bf10dc2094291886e0a421aec43708690c9621b92b8863310dc217402788aa009a187c657004d0c0622b802685ff114c01342f58976009a178c4c7004d0bbe228802685db113c01342e788b6009a172c531004d0b5622580268567112401342a5888e009a14ec445004d0a662218026851711040134287887e009a13dc43d004d09e621d802684eb10e4013427188be009a136c45d004d099e22c80268273162c09c426187460bba0bac36f02e907be2c681ee84bf0e6418042038406094212cc055085a13a44c6424f8c3e0a22125d00d188e3faa11cc44d004d04260908366817f35ac0848db9017e0edc1b288010a362b9c43788710a8236a443191d529261d1411c8bd504963474089826128da33aa125c29d03a108e617e81d0817f35ac0848db9076e02fa084cd6b06ca069c11c824b1b7652648e7883710de24ac94f810917aa0e7c7c6424b84720ebc0e842399ad634741d88239049636ec910811319d5092e68e83dd1ad652648e7886f29e108e60e887cb017f02fc6dd42298a6e01fa04dc09b0a1a142c8364171a0ce026c2879120811302240134163a0ee456c0b48f66820308a40b18170814704040518f1f1f2d08b62e890e7117a14f4277807b804e0dd41bc809900f508ae02580b2845305c44ed816502d23c9a0f7c74b27ad0486090817329fd06cea8381b302ca05bc79941e98c9600820d9d049204205a479440f181e211cc0134133826606ca0b5c4b9004d058e0b1816b02ce3caa0dac489279904867bf816b1e6502ce93d830f085900ae01582e4814b0c9418c40a3820a040c78b407b80f643a47af844522790236046802680ff11c40598026803b0c7c7e584851f9900463c986fd0062004400e80a3014a031403f40a5818e007405180510f261bf401883e925ae190a051c0510f261bf401883e9079e0624128878b04ea029405183ad00c60cec17c8121036a13d2090ca2521ce1c6c3888653024100763c986fd00620fa40f0890909f204a402a87bb045205444108e4119d100463c986fd00620fa400e8011029a08a2010c46f0042009a063c6b70f261bf401881e9029a051c063891683d31e4c37e803107d2190c3f9878b055103261e380c8832f162c2c083c3104a475412f8197114e15a492f41c788664cea0e1c4d7251902f69938387017906761ec94f110de472c1b585a313864c7424c81370eb60a6c01a40b58d321304384402796e6070c6c58d4f07b2071c0f48bc1076a009c6c3947907f635dc43788710cbe209432e8c011b12139c66a85df0a8243bca848c97015a1ac2013cd4f03d22f040e18d8b038e02d4600802703de325c815819d1b1107be6a780270386362c1ec81c7148237c205ac1e91782070c6c58d4f07b2071c0f78c97237a02d42c08d890f9e22f411c8d0883df07bc6a781e917820ed40e3902b1b1208ac66a8999056108ae0e3902b1b12353c0e18d8b08c61d7c68441ef83d22f040e18d8b1a9e0f64a3c8d7683d3071c2d381c31b16353c01181e91802009c32f886f045a159464b41e9837e071a0e1cd4f03d2071c11587cd0f96361c6c48b7303de35dc9f181c2845707a40f78b7303d20fc40e38d77045636242c3896717a609c464b948917823424a318829104a215c43894f1070e0f5408d8cd514f6361a115cd7716e607a482c86d1076e08ac7f38d86845744cc0f4c22b180207a46a7422b9a9e11d40e38c010b521e342598bc1045a325c159886f239e47241c241ef838e3fec66a81bf1782353c1ea83b507f621c432e82d51b1107a60138b72806f1564aa24027804e07bc6bb40279aee071c1eb8023004e361ca3c80c309822f046c48187079e077c6c593f719aa00dc64b823f212630fc04c81e906ea021c7b140378b4613041eb824b07661a64159803723a623bc43880dd0da2215413682310235009e0e3802707ea362a013cd77038e009c6c4902b192e0acc106c86f03e3473c1eb92530127024c01a4027954e15c401341ef9a6607bc66a81c707ae06946c58a7b08c2361c0618d8883df0a2c69941e7a39211d41c241e387b20a1a0e6cb890859005619e8079002a4dd20e1c1bf1781005600a86510455005600a90d7038611c40e6833d03ee04dc1ad8d331b1609ec01a41cd867a01e43f088df27de22920e1c33d1e7d005686b833d086e005405941b790922e0a01bc6fd006d06ce3aa937c834b168c0e6414fa8aa0b0a018c1e105da072c1038031039207442de814e82f305041234031806207d20a7c247005200d40158124829348341dd40b385320d74059835f1ef104266dd931d182500ee2c28475007503e629b953080b30e240148059136103a664e81e71b41027684384fb209501ee89f9149087e3d8a02cc5d123dd00e61e594e48053072c0c480390cc211f402c802900f604bc13390ed04b212ba03dc07b0072072c2ba87510e9600a412784ae80f700e40e5857512120624330847d096e0f3c3c5858f0cee094404e8189029206cc03d884f04f1027601c81cb0aea00a402c84b709ae16c429492dd095d00a60e58251007212dc1b981890cc211f42c7867709ae0bd42d880f90362015ca9889610a5224242ba84ef082a00a432488fb038d01660c480390cc211f40e584b7079e1e2c2c7867703e2) (ReplayFast.packedGroup 6 0x2a619280a916f505c6375833482bf06fc9c94019825e00620a5d2410055034632682be80330de40a58187030a034400c815f06aa390c0a7866f007a05ae1ba82bc807b00f4015415f805603440c3823f07ce0f2c19d864d038d057611f902723fd0066015837907ce08fc15f815d022e0064410847907264a0c011415d87ce07ec1a7414f846600aa0a5c02b06f2061c11f83e707960cec0df9393029e052c1aa834f05b20ce401583cb0c9a057c9ad8095195605720afc02b0c9a1754252862502bb185487192210ef5053e19a81d70d6a28aa0a5ce4306ea0de40a5866f029e13c415b414f9c8601fa0a5c02b022e390c0df939307ce08fc29e814b104218c415f414b80560f2c2c481870b4a135c20482348283000c4d9821704463d1a092c6d70daa13da029c09500a603c208ad263095d039e29c84d701cd00ae01581c881e720bca1b40d381120bc408740cd8b0e1f3c2e940c785f64372054c16b0631028e173828b04723db2047c20f011d026e1eb8115035901b6207807d0caa03c2033c3dd217d013e19f8010809314ec9e34031880635b2015c00b039500a62c1853d09e21384277941e801706fc128800b006200ac0058029019a0124027878d0741013e00581bf0092031c19e4049801606fc0f0825d00cd00a6005802908360bcc00540318052204c00540298016164c0c3802901a209342da923f25da0962014c00b005200ae0a782cc805306fc0f08089013202a41bc8f528023026c0b8400b86420d5c0df81e1015200d4015808706f20044005809905ca14fc7b24011837e0b6a005c1bf015200ac1bc800b03c2021c014804907fe21d440880110062013c85e936502fa0ae400e404f809e3d8a018c09500623d8c7a984f303ba0ae479c8f69069a12243534031a17a4382008c049037e02a4015837903c2021c00887d5067a3dac0188467009602547d780d2806345648a3814b090a057413b9164802306fc054802b06f2002c0f08087002200c48ac910905ee1c7c9e64031837e02a40158379001600440f0808700520fa4018804f9ea63dac7af871f090a3da2024c1bf040d00c64888047009d002e0f081d100ce002c2608207010e45a41ff82f701ba21cc056831b24d6242409b811f02e900ae0df806c805306fc03681bf005206fc079803506e20784054803102f200aa018cae9261603f479f815f014500ae0f0808706e202a47a6802b03a641947a4402b80921bf40188793015200aa024c3f10092091c12981f481e706fc0f081d100da0d5c01a80f3098207fc10882810526050409281cf12fe1d6c0fc90d903b103ce0df80a906e20784036808706ae44247b180f305950d5e0df8028867b1f540548740864b0bc417a8d9c804f44fc8a980271ec5023e0479178850f0a1c8ba8f6f056645b2143c325004e0a1c8c143259eee09e47bf431f81122cfa18ccd9d05ea2e1a101c75504050bae1ab8378857b3dac8ac829d22a10ade15e82b705de0bb47b342bda27e3d8c1809154856f3d7c1369142856b3e1c14e918e84e347241db8270852348846664271a39e0dfa122cd6b191a1a646aa420f841e09d414e8f74841f3df4177917283c71694a9587ae836b46648cf82a5230d007618f81b50039069e7bf85ad1f0d04166258c5f18c230840f18c3481cf240c1a095308143153c175408f9f060a1c8c54085856a0214287850b20f901860cc8100807b174403f401f8a1a452200ad4ad1701001e17280348007001c79d800320a20e340b490a48007001c79d838d214a05cc84e8015000e3cec8508003213e007c853838d214a141c28590af0c92242c8569095110623fc1c887810e5e4d2416f88ce802b428400f90a721ae422c32280071e7601841c690a50006427c01e80268007001c79d838d214a091400180071e76016c1c690a5020e04147d38ff10142083a001d0a104e2001c79d838d214a05cc84e80152116191400180071e7601841924003800e3cec1c690a502e6427415b90af068205bc814811700c222344478893262622d43fe8291011e141c00181591042069c0738ff0856f0e348528007056e3cea138c01f214e187c0038f3b071a42941cd90a102e6021c84e80152116191413893b7215e0ade956850b063109c60038f3b00c2016c37e82bd06490916173805a803f007c32a8007071a03c200fc0071e760e34852801f09f2083e0b79028803f42b430490a1000e3cec1c690a504e21954030863702de05cc814909d00aa007c1c78f40803f045c1078079067a2e7485c87e1003e091415b403d86320d72003c39b000e428423390a70c6e0e941c6803d21490c860df8250800f0e941cd838d214a4284003803d807a0c6644788b5052100f61d283190735001e1c6803d1f4e42849778321099a001a01ed09f074a016c1cd838d214a00f4243829111660d7a1d2d0a1071a429428690510a0e4c8c0034391871a4294285850d072242ba1cdc38d214a4284145805a8727169423b4037806e1eba15ed2a705790e461a09050871f4b4446c438d871a1744858438d84a202a41bc909c864318f432290ab0182422a174c32105d2452c289915c85d3143417443899ece3d8c13382ed1eca13c47af43878a762e021c0c2391ec90dfe437941286cf01fc2778020805b418c135864d00590bde3c283fe81570f34055935a8163)))) (q (q (ReplayFast.packedGroup 6 0x7fe08f80d083fb136439b81d083f33d8c24e8f7e83eb07f40fa914904da45320fac2d5053a45520b5caa1095503de16683330595023e053808e8003029c00080ab0132023a046cb3106de2da2000c0a7015600041bc837501320af2000c08d09e21384277800106ee03dc12f83c506220e8c01d4001811a13c427084ef05a605ac18a80010d9e00ea0b5c397073200ea046c1f909e213bc0558ff902d60de41bb82eb117a08f41e3808d01323e2c7c1829903e90236046808916662dec59f8627162905ae055809902d507f67b18f6105323d9a0fcc09d09e213bc05580990cde187c33693df0bde191c32581f91ff24f940fe816b805205aa0fec37906ee0bac45e90b726fa08f416b86cd060a1ca4a7982c2803b007464e41f9884e02ac0fc866c83f702240468b3083eb464c1368f7c834f35bc1008bfa816302c40d38f7d05163e0a0d3c2e70566462a058d19d1f120a748c840a981521c6c33740a9814e03341d3803c80b7029c05482a300b6026401e40a98132029c051807f1ff2069c05487210161069e5bd80a701123dfa02dd3391ff2029c0d381f51fae016c8cc8255063e4dcc14141f5856a0a742448fd4816302c41418c9c816702cc03c860c83c7442c08c40cd83c60332051c28701460a1c0fa8f7104ea3de20fcc64702e107d6143829d05de45ba0f4c66f0a4a192405980730429078e0f4826703c507a60f4828b047245c20f4c1e922ed07ce58f8b9528f22fea0f4c2792309078e06682a505fe45b20f0d4892909070e05981c283b7135c0ed4027804e0784177838083c33d7c1739140838701e40e140cd819a45d48b7829922f50336066918304f6465a066c27505da4632015c0cd0055077e0f1802a83bb486c0154049809200aa014c029005500b6016802a806f00dc01541dba0c600aa0ecc3870055005600a802a83af08ac015419d833a00aa0e9c22d00550746135802a839f2e0401541cda55e00aa01dc03b005506be0d7802a839713b4015416182c200aa0e4c1fd0055071e2f3802a837f118401541ad83be00aa0c5c5610055061617e802a82fb0a6c0154171864600aa0b7d1e70055059655f802a82bf0c24015415d94f600aa0a2c9a9005504be4ff802a82334f1c01540f98ace00aa068d1db005503169a0802a8167169401540ab8a7a00aa03dc53b005501e62c1802a80e71f34015406f8b5200aa030c7cb0055017e2d5802a80af174c01540538b1200aa023c587005500ce2c2802a804700ac272867903b500260158589030e06fc11f83cb0012008c01987bd008e4e6c1268039051e014c1f382d9075a15ac1988375005638546e8816f1d3e1744756405380564dd41b881590bca01840f4853d0859011e01987e300ad00ce0158033001208141b0837100f2008c1e581bf030e011c278853d00f5011e01a805f01560ba2019c02b001201cc03c820506e20f2c0df939b00de0062011c02b00120f2c0df858900464e6c12680391f5e00cc102807906e2006429d81cd00f500ce015821f26ea192c114402380560024011807909ae03e2011c02b0252169400483cb037e16240c387bd051e008c02391f3053e49a4015802300660d0c14d4047879604bc0ae403386f208fc40283ad000209fc3e983751d59008e015823f11be194420b937507ce0d2c1a28777100a000413f80230fa614ec0594019a7260402004c02b00120dcc0238033037e006405989b102b10066015800906e6011c019823f037e00641608053025a00ac0df8009007e48c2029c3cb0202014c9c99060803300ac0048373008e00cc00c83cb037e061c3e985a9060e0314080811921b10316156815905f2147a059d351083a05ccaa840ab82320c1a053c5d1005501be2e880a6808f00ac004836106e200cc29e85d1057900ce01580330a7a0262019c00906c200ac004803300320f2c11f85890f7a0c5c9e3803f0fa500ce01585a7079608fc0df8589030e0dc44888f1b0f7a01bc25684cd095e15bc01a82a7075a0b741744019803200240238032813b14dc0154047805616940238099012214ec1a9403380560dcc1b083cb0ac206fc04c853d00bd006619b8033005614f400c807a806700ac004837306c20f2c2b081bf0066017a03ad5470055017e01a81590efe0ba2019c02b205601fc2f48638803300ac1e58ca901650026015801903160f9c0c3823f100a40ac1e585890066017c9cd8039051e390403a89c1057e09dc00483671449017e01580190316061c11f83e707960cec0df8ca9050a07cc015902b047e4e4c02f40338056162462c802b003240ac1e5818b030e08fc1f3833b050a07cc019805f841202aa019c02b02be00ac00c902b06f20d540a2818b030e08fc1f383cb067616249cd828f0066235c15f805f0b9617441a990e2806700ac1e5939b00c217441b3904e80330f9c0b8802b00320dd41bc83cb273603142c48039030e00cc04e84db0a95027601583cb00324e6c0c38589007203141bc837500660c1c04e80d10202235c13040d185c600aa04ec02b0b5239041a3931724d2174431880438cde01fa019c23f07ce0cec3e990451d5a43fc1d682d9013a034472088211ed645444e09015006609bc85d82190c8a010c8ac40d187ce0d54053877b11ae034204ec02b208a136c83d80a702ca026429d809c82f32c9c58e89c31645) (ReplayFast.packedGroup 6 0x13e01b8b1f00fe080c5aa802116f62c6402781bf0d0e2d2c0cf8b3f002e01ac5c181a316bd00de001807f040601840108b7b170e13f401b8b3f16321a6440180bc80ff000c5c3802116f62e345b8891f0fea4d9c598407787620672039d093001101c6001814500b61f4a037c06121950166550878b008e135c0c48573013a11f4006895b00b207f40d0805503dd016600688f500b1005e55083cd09ae02740238061002e127c49d406987e2071a021c003013a4a5402140658f161d6202fc0df039d017604e81c280b701e406a401780c2005a028c46b0199013e03082a08083000c62e403f80060b3201dc09d00e900de0308bd2805f000c337402d80060b2a007c00f17f500ae1b58d20804f021c080401d8d3202e44c184c1076637c4437887110ea473c42a889d10221fc408d80af0922034c085810f0e1a02d411b840f00fa017431981c90db600d4476925301dd00561078d0e80231b3c2dd40038002000c008400f982e4e846034003805a07040168aa100ae023c3908003001e1bac01f9365002a0ddc1f3802f0182035c02880a2802b00b4001939326ca00b455080570e4204b2001c02d1542015c390800f0dd64e0c001835b06ea0294169935f004d000e0168aa100ae1c6c007803706fa00dc029802d1542015c38d8917001e4e0c390802b02ba0414a56806501f60054001801d06f100de0e0802da512003a013c1c1003b014c0644011801e1bac00840159c624ce4064837906ea0072008c07f095e092404c400f8022009c007805f000200ac00a8c25186a317c201925d040a312a008c015010e009c0bf800f0022017c000802b00160cb40168037199a2a2c6b68d6f0b020f0c1f180211aaa149c7698127092a031c4118827105a0374346869b0902472c935891f23ca00e401a859f0f6a1ecc434863b0eba1424288828d09ed00e611084ae806f0cb40bf9367040e21bc438882528c600dc66d811119dd00b600a8087004e003c008805f000200ac005802d00624d9c10388710072336c0cb8cee80734d9c438886f065a05fc01bc3d503aa00846d18da10ebe06140e28034806300846aa402d816e0bd4063803119dd009e007800b1736005401d800f0022017c000802b00162eec5eb829526ce21cc9358021178e15f48598745004e04dc0ff8174804f003c000803b006e04640138039005900ee01a800f0022017c000802b001601e45dd8bab13262e6c5eb8bd9040e0dbc14a936721a60cac438875b0eba1b448ea8021178e15f41a8869b21661d1409282df06f20ba40d880688073003c26b81512a6100de2128036802b0054046800f0022002c02f800100562da458c8b8f171a10142e68041025621c403c8111030a00d45bd859f0239005608c80a7002a00e402d8027a95a02640079263007607a41aa83130ef20dd49c48026807702641bb837907d20d643bc9389014500e604c807e805b02641bb80a502c6042401d826d1ec9005602d800f013205441bb80a5036252b40fa401180de01cc08c400f805a003c88c81c0801f000400780111542015c38a807e801f0044016804f007201dc00080150122003c03881c11542015c257807f01fe1994390813b048604c40fe940481232a848f784af25ee054c4874071986a2cc45ee8c2518be0edc009404f80e2013c01c8aa10cda4e2430e954b095501c600880a70161013e00880f4807300b400885e50dc601c4027800101e201e4216828900720702038c0110cc603d2027c4af01fe4f9400080a2805b0044161802d011e01e400081c1009e02449fa8743272601c410d812d09ae0554073952f06f102460008c1106f207b41ba90d101d62cfa038d3f50e864e4c0ab821a809f000438d807e805b2a840008056802b2a84000802a80230004a23809900e2064c550802b001e24440e684af24ce00540e7867f250a11ac38c81c1009e0044098817906f2025404b4011805a0042027c4af039e1c649338aa1032600ac007806f009e040c7c9939303f901c6488809900e20cfc04881d900f612c20c9c07b099905c605581db084205ae03c800d0cee0c2a0a7c3e5035d01961098065014505060a28119813202c600080b0822b42140a281151e6e0a7483f4115828a0262072c0e30521016e04c805b011f2a8496286cf01c9016e02d808f0145016e00080f50c3e54b403c803505ca0464054805a81eb000403f40c181ea47c2001c1410006030408a814f0e361bc432584af28420abc15586cf02d6028c0ad861f004a0cec0cd812c82d70304053814e8183050400180c1000200520a7c141042e000c394811503c612bc0b5942102b6186c01781d3141104ee1bc94750281031600481c08067029c078402182e200cc09d85d7004100ce06280a702de3e740b880c500fe1c5430f8647029e19aa010c16f006648fc71880208007064c0018223044a3d620c9c1930005085e0b780c102e1064ea308f52814711b405140c580020312027c903009e003a080c4c1016e0bec0c9403b807602640808109004e0b9c1278388807702640808109004e0b9c2748dcf1ba200ea077c80901dd02ce04e80b2803b0a0c868801c842b2a842b94211a48601220b2ce8f0bd901be039806f02c9083e1b58d5480af490c02b410385760d8c081824a84130f5c24d4207876a0edc5eb42058a2a21c208ec4830239)) (q (ReplayFast.packedGroup 6 0x1fc412d8491011a02d4386860b0602089c3198e5f1e81003e1e781ad0f1604fc0f580188007000c3c5801e800700c400780350006301c1388da0800700c400a80570006003c0ac8035006e02440128c170196030c8d182090c4a008a012c3d706d2030c1ad802900550056001800f02b200c401a8037000e005400f80e907ae0da4061836f18bd007e01b80150122000c0078159006200d409b840f079e06b40f5820900322fbc60c83b129e2167c2ef887117d622740048be50d3202542484019806e00c44e185a11a46026c04f8c7700e632e200ac003001e05640188035026e301c072836903d60052007c003026e00c401b800f01220354603821100f6053c0038da300c2039469d818301ba1bd43db84ae801f003c053807b03f602cc7c1400f8006006403e81fb09ae11c430f8057000e061c02982150c7e11ec2af80250ee2003a00cc00309ae015c0038053030e085423e8903001e0d0402584da801f11f423d81872622010c210816b009e00fc1cf80090112035c0c040078f1a1e2c02740038006001c01a4003801e0454053800300fa00c401b801f012201fc603836906b605cc00c8fa2803f003c08a80a70006021c03e803102420da45ee400f800607ec03e8031006e059c0b483ff10de21c48e591d5000e00d40b2813f180e02445b88c17079e06b40558423183206cc81a819902522fac10e80bc800f000c4b081fa800700dc04280a700060354003800f005e02cc01e400f806e0354053803502ca0b9409f80e91efe0f3c0eb40079e6642040598006800702140538031006e003c03a83d7003e01dc0488e290006009c07c803b0efd01de0188d3b06ca060c1b480dd032600d2001c091018641a40d5800320e5007e01b800f00ea021403b804f0f1a0394048801e81cb00c41eb80371b420edc4a283fb193a21bc03991cf19b6025c0d44077806200dc0078075010a029c3c580f903d6007c0488da300ee343a00fc01f20d101d60428031006e301c0488e2920d2000c839851906d603a40f58bee801f02140538031006e0394603809101ce01d401a82bb01d21e2c00181eb073a003a074cc07006200dc0278c17000a1e340618be500e60e2a073c07502c90396053813f00ea00d2042c03700ae046408a846500f63e0c01a8091027e301a02ac3cf0359012e02a804b03f100fe38380c0804f02142928034803f00b4039803e801f41cc00f9152800b003c002401d804e0012008c01d0009000e001801080af2a8402b40e381d2001206fc00301ed008e550802281a7034c00240b5816a001206ac2f1000903460ba8004819b0db400240cb80060c32009c013000903261a48004818f08ec00240c180060e5205fc5270009017e001805e817b405c00240b98606001205bc403000902c6a3c8004815f000ca4540ad821a0012054d463000902968b4800481474f8c002409fa7ee001204cd3a10009025e0718004812b02e40024093816e0012048c4c10009023e0018cea811b043c002408980061b22043c087000901fe083800480e3000c6b5406d80062f52033c003059101760018d9c809f000c3e94037800600140188c1309662f540c380bf1a8a013c6dd878d07d6072c6dc83b700ba01cc6758013006e00d202ec0050006013c6dd80bf1a8a0fac0e58db9076e1e341eb8cb107f64e844378d9d239e079a027c1f110de4d9c0204031800635ac5fd8003000a2a840108d55098200c40278c8d048a02e402e81bf24421be46b686cb014e09f43208fd92332195404f82fe80bb0014666806d01c60f8409a404f800a07040108d55098200c4029804f00d6018469680e5027a019c08a883502b22044024807e809f00140e080211aaa13040188d6d0afa1a54027808900ba01c466680e3058a0dec08685a10da2202c01a8635239e019c6964071879650540c39221060e002405484ca80bb000c6aa80ad00da488433780a7015206d2027c005038200846aa8d6d0d2a15f41e584c100621e340c3804f015a4e4c065805d00da0fbc183800925b20874130406d800a0794666405d838200c40c38170809f00140e080211aaa35b434a83cb098200c4036800300f6141c0c38071009e05ac02e837306c210849e68fd880db00146aa80350b42304468080091fde03cc66640318062001400181c11ade4fdc666847f00da091434a808d1ad901b6001806d0fa60502036caa100060014260847f038235bc9fb8ccd00a60f3c0468c8d0172178c06e808f029e082c01a80a7040220c441a889d10221fc4248810f00da1c32047c005191a02e46b780d31016473c0d38092811b1e2c00480731a5a050c1cf8034810300146d193f719b501ce0c3807280ff02240864047800a014c0238c1727c62e52032d3671735016e68092f9015222f2002c00516d1013e0c3878d070a02740988171075100de86580a700b500160018005009e2d540058b1900fe4be40c4802116f62e1c2348b3f006e2d7c1f4806505a60204134824102661a0a01bc005009e2d540058b1900422dec2bf807f0eaa00dc5c78365031e1e94437811f239603440db404f800a00dc5c783d900422dec00585f1163100160018037171e2e1c58f804f163200845bd808d0009013e01b8b8f00fe01dc5aa839f03d62e0c0a18b5e806f01fc1018b55006e2c7c02783cf031606b45a5811316bd) (q (ReplayFast.packedGroup 6 0x1c5ec806d000a00845e3800d00122eac36983d901862f5c048886f10ea472c40887f1206a1ec438480350eb61a1c07080a7001e07ec05680dd00bd003e0af81b1018100360488ba301b203340f0869910e221d444e88110fe21244046870d081e01f432a80331fb50026001930b026e03f4000800b00da00140108bc7000e2f641ec80c317ae1e2c0c4831d059e00241d88bb121262ed41b291b325a62e6c4378873006a021c8e5926b02f614ac01c400980060004005806d000a00845e3800717b20f640618bd7063a0b3c11f83cd261604dc1f680fd0f160244a42886f10ea472c43187f100122ed41b28327017607dc01a82bf0da21c2c5cd830f00f600e2004c23f07da4c2c07e818929ea018c4e0803501be1b4400740078002000c0058021178e0014036800717ae02640618ba307aa50b45d5400780060fc43d68001001600845e3806d000a06fc0e38bab17460f540084001800a0ed4001800b001200040d8815b0282029c003801300ba336c00685df0b3e00ec01a401382720aa4214814b019e013402280af04350036001800b0002056c004800d1b4500060b78000801f0f64a42859f280100060008009000a0ed402e8cdb07aa0ac443791cb001a368c81a8035013a00e2006c005076a002466d82b110e2475441283d500060fc400681c71b421604a5194930e9a047c3a28d0f010600b40de400d80ba000c00580d905c2019c07180611f91000600480030016003491280011b4606fca1680e28003000c912800f001200141da948510e649ac0098d0f01da0002009c003261604dc002812301a2312a000c003031201e4912800f2a66085443a881110e22094004800d000a0ed400090dd0322034c6d0811f01560eaa000d533000648941f6930b00160b842ee883d0002037c0ef85da801f002400283b50da21be46d183d9290a21bc43891cb104a1ed42a0859f032a538c01a811f1a1e135c04e825703a10036001922500b90026006800501522094438818f26ce20a44088093076a0ffca4283fb07a20022006c005016e000c00580dd02b602e4047400988fe01e40018643001e023400481fb009212bc96a800d1a921db4967400f81220102004c00b011a07ec0b6817301563b9c8248fd7224a045c00d80d901b609cc131822e800b000c0058071177600846aa80bf012215fc0518d6d000a33343178c8d00d20f346b780c70d0e49143a292f91a0236cc0a480c9104634b406e91cb25aa40d401a4005800601c40058bbb004235540518d6d00120014091805a8013000c038800b177600846aa80a31ada06fc00494f500b1002600183ed261603f4038800b177600846aa80a31ada062401a8009278236cc1e6823f063a340473485db065e141497c4009800601c40058bbb004235540518d6d037e35bc985878b1046472c4248d2d029a051c002811f024634041e4875512a206340b0925126f900160018071004235540058bbb003a30d2001c0210062000c00280091a76060c0d280dd012e368c66d86f9095d00260e08031000a0f5c00a80370186000c0048d47035632cc0c181a52366037404b8dbf10de33bc86c86f910c609940454009806200141eb801500060f3c0048c830306069404b8cb5031631aa004c009073e0014018803508220da2004c031000a000c1b0800906d2008c01a801719e235240898d22800b000c0188037180e2fcc023809100260f4c5ca80c3002a305c5f28519236621bc438887510be1fc4002837317de0024884800f025e01843a29091037609dc1c1400f97d62fcc5f782d100620ec48e583cf0f16061c01b817718320fcc2ef83290da602843ad870904621a1c2b683ad2122289410a873b014e404c8b14005806200dc0018bf3180e004c5ca91b310ea1fc443791cb07a6030c60b801517ca0244002839f02ed001601b812f00c21d4c0ee86870d5a1c24368855502ca056408a4003806200dc00182d3001e301c0098b950032305c00280c317ca0e2c04582088033003c6038013172a07ac0014013806e00c4058846901460f441048be5038e305a007c03107ae003c01b80c300061b3c0e083c703d6004c437936718bd004e01883d7239e216c8e4803503e236fc2b18635058e004c677400f80620f5c001800f1b420edca09886f239e216c8e480350d9e07041e381f11b46158c31a82c719b6004e3688231012e0a5a007c00300620f240d68da3189607c4437936680070064062801f006200dc0018d0f0762504c43791cf07ae020466d8097002606a401a81370eee05f2001c031003e0f5c00c8037012202c4061800f1a422f5c001800919de270c1b58097004a00d2007c1c1003201ac01b8091003e00c40018009001e00d40118d2319e20dac04b8025814a01f40e481fa804700c41eb8037013e32e410694f0803f00640188037180e2fbc04883b1003e305c035820903e630641fd8003001221d45f587f10da61c2c38486550d0e42440538050803f00c401b80c301460e2c0048b94803300dc0188019180e2f942348099002a2e5460b83d10396082200cc019193a343c01883d7006e37c443791cf23920dac0f880351b4601bc2b18da10372336a00cc03107ae00dc05880c3002a2e8c63b8cb307620fec437801900aa32d200cc1f10061005601b8091006237c434c809510e221d442a889d1022) (ReplayFast.packedGroup 0 0xc00580050002019400080030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36082 : (runProg 6 (evenMask 217) (s36082,get4 s36082 0) p36082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h96 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7091,(R u1 Z3 1)⟩,⟨Z960,Z4334,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),Z6116,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u12 Z149 12),Z3635,(R Z7370 u104 104),(R u12 Z149 12)⟩,⟨Z1143,(R Z4534 u96 96),Z1143,Z1143⟩,⟨Z1927,Z5449,Z1927,Z1927⟩,⟨(R u113 Z2720 113),(R Z6470 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z3850,(R Z7622 u64 64),Z354⟩,⟨Z1345,Z4719,Z1345,Z1345⟩,⟨(R u106 Z2186 106),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2843,Z6668,Z2843,Z2843⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4132,Z7761,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R Z4890 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3049 u124 124),(R Z6857 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R Z7180 u104 104),(R u65 Z27 65)⟩,⟨Z999,(R Z4378 u96 96),Z999,Z999⟩,⟨(R u106 Z1752 106),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2552 113),(R Z6232 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R (R Z7503 u24 24) u99 99),(R u65 Z221 65)⟩,⟨Z1180,Z4556,Z1180,Z1180⟩,⟨(R Z1974 u104 104),Z5494,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z460 12),Z3880,(R (R Z7658 u24 24) u99 99),(R u12 Z460 12)⟩,⟨Z1370,(R Z4783 u72 72),Z1370,Z1370⟩,⟨(R Z2237 u99 99),(R (R Z5650 u60 60) u124 124),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2884,(R Z6747 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u80 Z712 80),(R Z4190 u84 84),(R Z7810 u104 104),(R u80 Z712 80)⟩,⟨(R u93 Z1493 93),Z5097,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3202,Z6921,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7240 u104 104),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4422,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R Z5380 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6370 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z269,Z3758,Z7524,Z269⟩,⟨Z1231,(R (R Z4610 u60 60) u124 124),Z1231,Z1231⟩,⟨Z2046,Z5530,Z2046,Z2046⟩,⟨Z2779,Z6556,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z522 12),(R Z3992 u72 72),Z7690,(R u12 Z522 12)⟩,⟨Z1396,(R Z4811 u72 72),Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2939 113),Z6799,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4238,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1509 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5938,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3258,(R Z6971 u24 24),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7318,(R u1 Z92 1)⟩,⟨Z1122,Z4478,Z1122,Z1122⟩,⟨Z1840,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1840,Z1840⟩,⟨(R Z2654 u60 60),Z6428,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z303,Z3810,(R Z7544 u104 104),Z303⟩,⟨Z1315,Z4686,Z1315,Z1315⟩,⟨(R u106 Z2164 106),Z5572,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2817,(R (R Z6598 u64 64) u99 99),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z567 12),(R Z4028 u72 72),(R Z7722 u64 64),(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),(R Z4848 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2318 109),(R Z5741 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3015,(R Z6830 u99 99),Z3015,Z3015⟩⟩,⟨⟨Z894,(R Z4290 u84 84),Z894,Z894⟩,⟨(R u29 Z1567 29),Z5213,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R Z6028 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3319,Z7029,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R (R Z7109 u24 24) u99 99),(R u1 Z11 1)⟩,⟨Z981,Z4350,Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5283,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6152,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3642,Z7390,(R u12 Z159 12)⟩,⟨Z1147,(R Z4539 u96 96),Z1147,Z1147⟩,⟨Z1940,(R Z5459 u96 96),Z1940,Z1940⟩,⟨Z2736,(R Z6480 u24 24),Z2736,Z2736⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3855,(R (R Z7635 u24 24) u104 104),(R (R Z374 u16 16) u24 24)⟩,⟨Z1349,(R (R Z4724 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2192,(R (R Z5614 u60 60) u124 124),Z2192,Z2192⟩,⟨(R (R Z2864 u24 24) u64 64),Z6682,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4152,(R (R Z7774 u99 99) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1475 29),(R Z4899 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6868 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R Z7203 u24 24),(R u65 Z31 65)⟩,⟨Z1009,Z4386,Z1009,Z1009⟩,⟨(R u106 Z1756 106),(R Z5346 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2556 113),(R Z6264 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7507 u24 24),(R u65 Z233 65)⟩,⟨Z1184,(R (R Z4579 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u103 Z2023 103),Z5499,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨(R u106 Z492 106),Z3884,(R (R (R Z7666 u24 24) u64 64) u104 104),(R u106 Z492 106)⟩,⟨Z1382,(R (R Z4789 u72 72) u84 84),Z1382,Z1382⟩,⟨(R Z2241 u99 99),(R Z5658 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2890 u104 104),(R Z6756 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z745 u16 16),Z4200,Z7844,(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),Z5111,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,Z6948,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7265 u104 104),(R u65 Z64 65)⟩,⟨Z1091,Z4434,Z1091,Z1091⟩,⟨Z1827,(R Z5386 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6384,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3762,Z7529,Z283⟩,⟨(R (R Z1251 u72 72) u96 96),Z4615,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2050,(R Z5537 u96 96),Z2050,Z2050⟩,⟨Z2783,(R Z6566 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z551,(R Z4002 u72 72),(R (R Z7697 u99 99) u104 104),Z551⟩,⟨Z1403,(R Z4817 u72 72),Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6807,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z4244 u60 60) u124 124),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1533 93),Z5163,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2468 80),Z5980,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3292,(R (R Z6981 u24 24) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R (R Z7335 u24 24) u104 104),(R u1 Z102 1)⟩,⟨Z1128,(R (R Z4502 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1864,Z5426,Z1864,Z1864⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6449 u24 24),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3823,Z7548,(R Z323 u39 39)⟩,⟨Z1322,(R (R Z4697 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u106 Z2171 106),(R (R Z5578 u60 60) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2822,(R Z6608 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z574 12),(R Z4036 u72 72),(R Z7731 u64 64),(R u12 Z574 12)⟩,⟨Z1424,(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R Z5745 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),Z6834,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z926,(R (R (R Z4302 u60 60) u84 84) u124 124),Z926,Z926⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6052,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z7054,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7117 u24 24) u64 64),(R u65 Z19 65)⟩,⟨(R Z985 u84 84),(R (R Z4358 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1733 u42 42),(R (R Z5304 u60 60) u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2528 49),(R Z6186 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3649,(R Z7492 u99 99),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1165,(R (R (R Z4544 u60 60) u96 96) u124 124),Z1165,Z1165⟩,⟨Z1947,Z5464,Z1947,Z1947⟩,⟨Z2745,(R Z6488 u24 24),Z2745,Z2745⟩⟩,⟨⟨Z406,Z3866,(R Z7639 u24 24),Z406⟩,⟨Z1356,Z4730,Z1356,Z1356⟩,⟨Z2205,Z5623,Z2205,Z2205⟩,⟨Z2868,(R Z6708 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z692 u16 16),Z4176,(R (R Z7781 u64 64) u99 99),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),(R Z4903 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6880 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,Z7208,(R u1 Z36 1)⟩,⟨Z1042,Z4407,Z1042,Z1042⟩,⟨(R Z1787 u39 39),(R (R Z5368 u84 84) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨Z255,Z3724,(R (R Z7511 u24 24) u64 64),Z255⟩,⟨Z1193,Z4588,Z1193,Z1193⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5503 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2771,(R Z6536 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u106 Z504 106),Z3939,(R (R Z7677 u24 24) u64 64),(R u106 Z504 106)⟩,⟨Z1388,(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),Z1388,Z1388⟩,⟨(R u12 Z2251 12),Z5667,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u49 Z2895 49),Z6768,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4212 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3233 u64 64),Z6952,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R Z7308 u24 24),(R u65 Z68 65)⟩,⟨Z1105,Z4452,Z1105,Z1105⟩,⟨Z1831,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z6400 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3767,(R Z7534 u99 99),Z293⟩,⟨(R u29 Z1255 29),Z4674,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2055 u39 39),(R Z5541 u96 96),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2787,(R (R Z6572 u99 99) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z557,(R (R Z4008 u72 72) u96 96),(R (R Z7704 u64 64) u99 99),Z557⟩,⟨Z1408,(R Z4829 u72 72),Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R Z5719 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2989 106),(R Z6817 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R u80 Z2480 80),Z5988,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3311 u124 124),(R Z6991 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R Z7344 u99 99),(R u65 Z116 65)⟩,⟨Z1134,Z4510,Z1134,Z1134⟩,⟨(R (R Z1869 u99 99) u104 104),Z5434,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6454 u24 24),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z340,Z3827,(R Z7556 u64 64),Z340⟩,⟨Z1330,Z4702,Z1330,Z1330⟩,⟨(R u106 Z2177 106),(R (R Z5585 u60 60) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u103 Z2829 103),(R Z6624 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4042 u72 72),(R Z7735 u99 99),(R u12 Z581 12)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z4864 u72 72),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2326 109),(R Z5752 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,Z6841,Z3041,Z3041⟩⟩,⟨⟨(R Z932 u84 84),(R Z4310 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1595 93),Z5252,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6059,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R Z7083 u24 24),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z7165,(R u65 Z23 65)⟩,⟨Z992,Z4366,Z992,Z992⟩,⟨(R Z1737 u42 42),(R (R Z5311 u60 60) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2532 49),(R Z6204 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3660,Z7496,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1175,(R Z4550 u96 96),Z1175,Z1175⟩,⟨Z1957,Z5475,Z1957,Z1957⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R (R Z7651 u24 24) u64 64),(R u65 Z440 65)⟩,⟨Z1360,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1360,Z1360⟩,⟨Z2218,(R (R Z5644 u60 60) u124 124),Z2218,Z2218⟩,⟨Z2875,Z6724,Z2875,Z2875⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4180 u60 60) u124 124),(R Z7798 u104 104),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),(R Z5079 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z6903,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R Z7227 u24 24),(R u1 Z40 1)⟩,⟨(R u29 Z1056 29),Z4416,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,(R Z5376 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6360,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3735,Z7517,Z263⟩,⟨Z1197,Z4604,Z1197,Z1197⟩,⟨Z2042,(R (R Z5518 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2775,Z6542,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z513 12),(R Z3982 u72 72),(R (R Z7686 u24 24) u64 64),(R u12 Z513 12)⟩,⟨Z1392,(R (R Z4802 u72 72) u96 96),Z1392,Z1392⟩,⟨(R u106 Z2270 106),Z5676,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u113 Z2927 113),Z6793,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z759 80),Z4230,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1505 29),(R Z5142 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R (R Z5869 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3243,Z6956,Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z87,Z3534,(R Z7312 u104 104),Z87⟩,⟨(R Z1117 u24 24),Z4463,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,(R Z5410 u84 84),Z1835,Z1835⟩,⟨(R Z2649 u60 60),Z6412,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3793,(R Z7540 u104 104),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z4681 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5554,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2810 u39 39),(R Z6584 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4015 u72 72),(R (R Z7711 u64 64) u104 104),(R Z561 u76 76)⟩,⟨Z1412,(R (R Z4838 u72 72) u96 96),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z5724 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2994 u124 124),(R Z6823 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4276 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z6004,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7011 u104 104),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7351,(R u65 Z128 65)⟩,⟨Z1138,(R Z4519 u96 96),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5441,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R (R Z6462 u24 24) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3842,(R Z7572 u24 24),(R u103 Z344 103)⟩,⟨Z1341,Z4714,Z1341,Z1341⟩,⟨(R u106 Z2182 106),(R (R Z5595 u60 60) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u103 Z2833 103),Z6636,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4047 u72 72),(R (R Z7747 u64 64) u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R Z4872 u72 72),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2332 45),Z5760,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3045,(R Z6849 u99 99),Z3045,Z3045⟩⟩,⟨⟨Z941,Z4322,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5264 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z7087 u104 104),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7093,(R u1 Z4 1)⟩,⟨Z962,Z4336,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5279,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6120,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3637,(R Z7375 u104 104),(R u12 Z152 12)⟩,⟨Z1144,(R Z4536 u96 96),Z1144,Z1144⟩,⟨Z1934,(R (R Z5451 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2726 113),(R Z6472 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,Z3852,Z7625,Z357⟩,⟨Z1346,Z4720,Z1346,Z1346⟩,⟨(R u106 Z2187 106),(R Z5606 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2846,(R Z6672 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4134,(R (R Z7769 u99 99) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1472 29),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5781,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3050 u124 124),(R (R Z6862 u64 64) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,Z7181,(R u65 Z28 65)⟩,⟨Z1003,(R Z4379 u96 96),Z1003,Z1003⟩,⟨(R u106 Z1753 106),(R Z5335 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2553 113),(R Z6246 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3679,(R (R Z7504 u24 24) u104 104),(R u65 Z226 65)⟩,⟨Z1181,Z4567,Z1181,Z1181⟩,⟨Z1975,Z5495,Z1975,Z1975⟩,⟨Z2757,Z6516,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z471 12),Z3881,(R (R (R Z7659 u24 24) u64 64) u99 99),(R u12 Z471 12)⟩,⟨Z1376,(R (R Z4786 u72 72) u84 84),Z1376,Z1376⟩,⟨Z2238,(R (R Z5651 u60 60) u124 124),Z2238,Z2238⟩,⟨(R Z2887 u104 104),Z6748,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 Z713 80),Z4194,(R (R Z7811 u64 64) u104 104),(R u80 Z713 80)⟩,⟨(R u93 Z1494 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,Z6925,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7241,(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4423,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R Z5381 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z6372 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z272,Z3759,Z7525,Z272⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4611 u60 60) u124 124),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2047,Z5531,Z2047,Z2047⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨Z531,(R Z3994 u72 72),Z7691,Z531⟩,⟨Z1400,(R Z4812 u72 72),Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z5701,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2942,Z6800,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4240,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),Z5159,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5956,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3260,(R (R Z6973 u24 24) u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R Z7319 u64 64),(R u1 Z99 1)⟩,⟨Z1124,Z4490,Z1124,Z1124⟩,⟨Z1858,(R Z5417 u84 84),Z1858,Z1858⟩,⟨Z2660,Z6432,Z2660,Z2660⟩⟩,⟨⟨Z308,Z3813,(R (R Z7545 u64 64) u104 104),Z308⟩,⟨Z1316,Z4690,Z1316,Z1316⟩,⟨(R u106 Z2165 106),Z5573,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2819 103),(R (R Z6600 u64 64) u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4030 u72 72),Z7725,(R u12 Z568 12)⟩,⟨Z1418,(R (R Z4850 u72 72) u96 96),Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R Z5742 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3016,(R Z6831 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z906,(R Z4296 u84 84),Z906,Z906⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6032,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z7030 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R Z7110 u24 24) u104 104),(R u1 Z12 1)⟩,⟨Z982,Z4352,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5299,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6168 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z160,Z3644,(R Z7489 u24 24),Z160⟩,⟨Z1148,(R (R (R Z4541 u60 60) u96 96) u124 124),Z1148,Z1148⟩,⟨Z1943,(R Z5460 u96 96),Z1943,Z1943⟩,⟨Z2737,(R Z6482 u24 24),Z2737,Z2737⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3856,(R Z7636 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1353,(R (R Z4726 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2197,Z5619,Z2197,Z2197⟩,⟨(R (R Z2865 u24 24) u64 64),Z6684,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4154,(R (R (R Z7775 u64 64) u99 99) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),(R Z4900 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5787 u60 60) u124 124),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7205,(R u65 Z32 65)⟩,⟨(R Z1010 u24 24),Z4388,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u106 Z1758 106),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3716,(R Z7508 u24 24),Z244⟩,⟨Z1186,(R (R Z4580 u60 60) u124 124),Z1186,Z1186⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5500 u60 60) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2768,(R Z6529 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u106 Z495 106),Z3885,(R Z7668 u24 24),(R u106 Z495 106)⟩,⟨Z1383,(R (R Z4790 u72 72) u84 84),Z1383,Z1383⟩,⟨Z2242,(R Z5659 u96 96),Z2242,Z2242⟩,⟨(R Z2891 u104 104),Z6757,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z746 u16 16),Z4206,Z7846,(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z5859,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3209,Z6949,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7277 u64 64),(R u65 Z65 65)⟩,⟨Z1095,Z4435,Z1095,Z1095⟩,⟨Z1828,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6388,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z3763,(R (R Z7531 u99 99) u104 104),Z290⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z4618,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R Z2051 u39 39),(R Z5538 u96 96),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2784,(R Z6567 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z554,(R Z4003 u72 72),(R Z7698 u99 99),Z554⟩,⟨Z1404,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1404,Z1404⟩,⟨(R u45 Z2302 45),(R Z5708 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u106 Z2978 106),(R Z6810 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4246,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1534 93),Z5178,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2471 80),(R Z5982 u24 24),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3293,Z6982,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R Z7336 u24 24),(R u1 Z103 1)⟩,⟨Z1131,(R (R Z4503 u60 60) u124 124),Z1131,Z1131⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5428 u60 60) u124 124),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2677 u84 84),(R Z6450 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z324 u39 39),Z3824,Z7550,(R Z324 u39 39)⟩,⟨Z1323,(R (R Z4698 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u106 Z2174 106),(R (R Z5581 u60 60) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2823 103),(R Z6612 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z7732 u64 64),(R u12 Z575 12)⟩,⟨(R u12 Z1425 12),(R (R Z4857 u72 72) u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2323 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3025,(R Z6838 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z927,(R (R (R Z4303 u60 60) u84 84) u124 124),Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),(R Z6054 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7056 u24 24),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z7120 u104 104),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R (R Z4359 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1734 u42 42),(R (R Z5307 u60 60) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2529 49),(R Z6188 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3651,(R Z7493 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,(R Z4546 u96 96),Z1167,Z1167⟩,⟨Z1948,Z5467,Z1948,Z1948⟩,⟨Z2746,(R (R Z6489 u24 24) u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R Z7640 u24 24),(R u1 Z408 1)⟩,⟨Z1357,Z4732,Z1357,Z1357⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z2870,(R Z6712 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4177 u60 60) u124 124),(R (R Z7786 u64 64) u99 99),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),Z5067,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z5805,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z6887,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z7209,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z4410 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),(R (R Z5369 u84 84) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6352,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z259,Z3726,(R Z7513 u99 99),Z259⟩,⟨Z1194,Z4597,Z1194,Z1194⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5506 u60 60) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2772,(R Z6538 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3963 u60 60) u124 124),(R Z7680 u24 24),(R u106 Z505 106)⟩,⟨Z1389,(R (R Z4797 u72 72) u84 84),Z1389,Z1389⟩,⟨(R u12 Z2260 12),(R (R Z5669 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2902 49),(R Z6771 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z756 80),Z4216,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),Z5129,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5864,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),Z6953,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,Z7309,(R u65 Z69 65)⟩,⟨Z1113,(R (R Z4458 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1832,(R Z5407 u84 84),Z1832,Z1832⟩,⟨(R Z2626 u99 99),(R Z6402 u24 24),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z294 u72 72),Z3769,(R Z7535 u99 99),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z4677,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨Z2796,(R Z6574 u99 99),Z2796,Z2796⟩⟩,⟨⟨Z558,(R Z4011 u72 72),(R Z7705 u104 104),Z558⟩,⟨Z1409,(R Z4834 u72 72),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z5720 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,(R Z6818 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4258 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5186,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u104 104),Z5992,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3312 u96 96) u124 124),Z6994,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R Z7345 u104 104),(R u65 Z117 65)⟩,⟨Z1135,(R Z4515 u96 96),Z1135,Z1135⟩,⟨(R Z1870 u104 104),Z5437,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6456 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3828,Z7559,(R u103 Z341 103)⟩,⟨Z1335,(R (R Z4710 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u106 Z2178 106),(R Z5587 u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2830 103),(R (R Z6626 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4043 u72 72),(R (R Z7740 u64 64) u99 99),(R u12 Z585 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z4865 u60 60) u72 72) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z5756,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3042,Z6842,Z3042,Z3042⟩⟩,⟨⟨(R Z933 u84 84),Z4316,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1604 u96 96),(R (R Z5255 u60 60) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2513 113),Z6064,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,Z7174,(R u65 Z24 65)⟩,⟨Z993,Z4367,Z993,Z993⟩,⟨(R u106 Z1749 106),(R Z5317 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2549 113),Z6212,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3671,(R Z7500 u64 64),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1177,(R Z4551 u96 96),Z1177,Z1177⟩,⟨Z1969,Z5476,Z1969,Z1969⟩,⟨Z2751,(R Z6500 u99 99),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R (R (R Z7652 u24 24) u99 99) u104 104),(R u65 Z446 65)⟩,⟨Z1362,(R Z4767 u72 72),Z1362,Z1362⟩,⟨Z2225,Z5645,Z2225,Z2225⟩,⟨Z2877,(R Z6730 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z709 80),Z4184,(R Z7801 u104 104),(R u80 Z709 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,(R Z6916 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7231 u24 24),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4418,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,(R Z5377 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6364,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z265,Z3739,(R Z7521 u64 64),Z265⟩,⟨Z1198,Z4606,Z1198,Z1198⟩,⟨Z2043,(R Z5521 u96 96),Z2043,Z2043⟩,⟨Z2776,Z6544,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z516 12),(R Z3984 u72 72),(R (R Z7687 u24 24) u64 64),(R u12 Z516 12)⟩,⟨Z1393,(R Z4804 u72 72),Z1393,Z1393⟩,⟨Z2273,(R (R Z5677 u60 60) u124 124),Z2273,Z2273⟩,⟨(R u113 Z2928 113),(R Z6794 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z760 80),Z4231,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2446,(R (R Z5870 u60 60) u124 124),Z2446,Z2446⟩,⟨Z3246,Z6957,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7314,Z88⟩,⟨(R Z1118 u24 24),Z4466,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1836,(R Z5411 u84 84),Z1836,Z1836⟩,⟨Z2651,(R Z6416 u99 99),Z2651,Z2651⟩⟩,⟨⟨(R Z299 u72 72),Z3794,(R Z7541 u104 104),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5556 u60 60) u124 124),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2813 u39 39),(R Z6588 u99 99),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4016 u72 72),Z7712,(R Z562 u76 76)⟩,⟨Z1413,(R Z4840 u72 72),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z5738 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R Z6826 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4277 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5198 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),Z6008,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7015 u64 64) u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3620,(R Z7352 u64 64),(R Z139 u99 99)⟩,⟨Z1139,(R Z4520 u96 96),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5443 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R (R Z6464 u24 24) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3843,(R (R Z7577 u24 24) u64 64),(R u103 Z345 103)⟩,⟨Z1342,Z4715,Z1342,Z1342⟩,⟨(R u106 Z2183 106),Z5596,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2835,(R Z6652 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4048 u72 72),Z7748,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1468 29),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z5775,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3046 u124 124),(R Z6850 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z953,(R Z4326 u96 96),Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5265 u60 60) u96 96) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z7088,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z7106 u64 64),(R u1 Z7 1)⟩,⟨Z979,Z4345,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5281,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6132,Z2522,Z2522⟩⟩,⟨⟨(R u12 Z155 12),Z3639,(R (R Z7376 u64 64) u104 104),(R u12 Z155 12)⟩,⟨Z1145,(R Z4537 u96 96),Z1145,Z1145⟩,⟨Z1936,(R Z5455 u96 96),Z1936,Z1936⟩,⟨Z2731,(R Z6474 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z360,Z3853,(R Z7633 u24 24),Z360⟩,⟨Z1347,(R (R Z4722 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u106 Z2188 106),(R Z5607 u96 96),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2852,Z6676,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4136,(R (R Z7770 u99 99) u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z5782,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,Z6863,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R Z7187 u64 64),(R u65 Z29 65)⟩,⟨Z1004,(R Z4380 u96 96),Z1004,Z1004⟩,⟨Z1754,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6252,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R Z7505 u24 24),(R u65 Z227 65)⟩,⟨Z1182,Z4576,Z1182,Z1182⟩,⟨(R Z1976 u104 104),(R (R Z5496 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2762,Z6520,Z2762,Z2762⟩⟩,⟨⟨(R Z484 u42 42),Z3882,(R (R Z7660 u24 24) u104 104),(R Z484 u42 42)⟩,⟨Z1380,(R (R Z4787 u72 72) u84 84),Z1380,Z1380⟩,⟨(R Z2239 u99 99),(R Z5653 u96 96),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2888,(R Z6752 u24 24),Z2888,Z2888⟩⟩,⟨⟨Z722,Z4196,Z7825,Z722⟩,⟨(R u93 Z1495 93),(R Z5104 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z5853,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,Z6946,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7247 u64 64),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R Z4426 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R Z5384 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6376,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3760,Z7526,Z281⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z4612 u60 60) u124 124),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2048,(R Z5533 u96 96),Z2048,Z2048⟩,⟨Z2781,Z6564,Z2781,Z2781⟩⟩,⟨⟨Z538,(R Z3996 u72 72),Z7692,Z538⟩,⟨Z1401,(R Z4814 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4242 u60 60) u124 124),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1531 93),Z5160,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5960,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3261,(R (R Z6974 u24 24) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7321,(R u1 Z100 1)⟩,⟨Z1125,Z4494,Z1125,Z1125⟩,⟨Z1859,(R Z5420 u96 96),Z1859,Z1859⟩,⟨Z2666,Z6436,Z2666,Z2666⟩⟩,⟨⟨Z314,Z3820,Z7546,Z314⟩,⟨Z1317,Z4691,Z1317,Z1317⟩,⟨(R u106 Z2166 106),(R (R Z5574 u60 60) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2820,(R Z6602 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z569 12),(R Z4032 u72 72),(R Z7726 u64 64),(R u12 Z569 12)⟩,⟨(R u12 Z1419 12),(R (R Z4853 u72 72) u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2320 109),(R Z5743 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨Z907,(R Z4298 u84 84),Z907,Z907⟩,⟨(R u29 Z1569 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6036,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,Z7032,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3393,(R Z7111 u24 24),(R u1 Z16 1)⟩,⟨(R Z983 u84 84),Z4354,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6180,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3645,Z7490,(R u12 Z161 12)⟩,⟨Z1160,(R (R (R Z4542 u60 60) u96 96) u124 124),Z1160,Z1160⟩,⟨Z1945,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1945,Z1945⟩,⟨Z2742,(R Z6484 u24 24),Z2742,Z2742⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3857,(R Z7637 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1354,(R (R Z4727 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2198,Z5620,Z2198,Z2198⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6688 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4156,(R Z7776 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5802,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7206 u99 99),(R u65 Z34 65)⟩,⟨(R Z1014 u24 24),Z4398,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1761,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3719,(R Z7509 u24 24),Z247⟩,⟨Z1190,Z4583,Z1190,Z1190⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5501,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2769,(R Z6532 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z502,Z3886,(R Z7671 u24 24),Z502⟩,⟨Z1384,(R (R Z4793 u72 72) u84 84),Z1384,Z1384⟩,⟨Z2247,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2247,Z2247⟩,⟨(R Z2892 u104 104),(R Z6763 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4210 u96 96),(R Z7848 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5114,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5860 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,(R Z6950 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7285,(R u65 Z66 65)⟩,⟨Z1101,Z4446,Z1101,Z1101⟩,⟨Z1829,(R Z5388 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6392,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,Z3764,(R Z7532 u99 99),Z291⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z4619,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R Z2052 u39 39),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2785,(R Z6568 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z555,(R (R Z4006 u72 72) u96 96),(R Z7699 u99 99),Z555⟩,⟨Z1406,(R Z4825 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z5711 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6811,Z2979,Z2979⟩⟩,⟨⟨Z830,Z4248,Z830,Z830⟩,⟨(R u93 Z1535 93),Z5179,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2474 80),(R Z5984 u24 24),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3298,(R Z6984 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R Z7341 u24 24),(R u1 Z104 1)⟩,⟨Z1132,Z4506,Z1132,Z1132⟩,⟨(R (R Z1866 u99 99) u104 104),Z5430,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6451 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3825,Z7552,(R Z325 u39 39)⟩,⟨Z1327,(R (R Z4699 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u106 Z2175 106),Z5583,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2827 103),(R Z6616 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4039 u60 60) u72 72) u124 124),(R (R Z7733 u99 99) u104 104),(R u12 Z579 12)⟩,⟨(R u12 Z1427 12),(R (R Z4858 u72 72) u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2324 109),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3037,(R Z6839 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4304 u60 60) u84 84) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),Z5241,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R Z6056 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,(R Z7067 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7127 u64 64),(R u65 Z21 65)⟩,⟨Z988,Z4362,Z988,Z988⟩,⟨Z1735,Z5309,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6192,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3654,Z7494,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),(R Z4547 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1949,Z5468,Z1949,Z1949⟩,⟨Z2748,(R (R Z6490 u24 24) u64 64),Z2748,Z2748⟩⟩,⟨⟨Z429,Z3873,(R Z7641 u24 24),Z429⟩,⟨Z1358,(R (R Z4752 u72 72) u84 84),Z1358,Z1358⟩,⟨Z2211,(R (R Z5640 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2871,(R Z6719 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4178 u60 60) u124 124),(R Z7789 u99 99),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z5806,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3180 u64 64),(R Z6889 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7210,(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),(R (R Z4411 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z6354 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3729,(R Z7514 u104 104),Z261⟩,⟨Z1195,Z4599,Z1195,Z1195⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5507 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2773,(R Z6540 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z506 u76 76),(R Z3978 u72 72),(R (R Z7681 u24 24) u64 64),(R Z506 u76 76)⟩,⟨Z1390,(R Z4799 u72 72),Z1390,Z1390⟩,⟨(R (R Z2263 u42 42) u60 60),Z5674,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u49 Z2908 49),Z6772,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z757 80),Z4218,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5866 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3235 u64 64),Z6954,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7310,(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4459 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1833,(R Z5408 u84 84),Z1833,Z1833⟩,⟨Z2628,(R Z6404 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R Z295 u72 72),Z3771,(R (R Z7538 u64 64) u99 99),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z4678,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2096 45),(R (R Z5548 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2802,(R Z6576 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R Z559 u76 76),(R Z4012 u72 72),(R Z7706 u104 104),(R Z559 u76 76)⟩,⟨Z1410,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2312 45),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2991 106),(R (R Z6821 u24 24) u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4266 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z5996 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7002 u99 99),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,Z7346,(R u65 Z125 65)⟩,⟨Z1136,(R Z4516 u96 96),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5439,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2688 49),(R (R Z6458 u24 24) u99 99),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3829,(R Z7560 u64 64),(R u103 Z342 103)⟩,⟨Z1336,(R (R Z4711 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u106 Z2179 106),Z5589,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2831,(R (R Z6628 u64 64) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4044 u72 72),(R Z7741 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z4867 u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2329,Z5757,Z2329,Z2329⟩,⟨Z3043,(R Z6847 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z934,Z4318,Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5259 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2514 113),(R Z6072 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,Z7085,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R Z7176 u24 24),(R u65 Z25 65)⟩,⟨Z997,Z4368,Z997,Z997⟩,⟨Z1750,(R Z5318 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z6216,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R Z7501 u24 24),(R u1 Z195 1)⟩,⟨Z1178,(R Z4552 u96 96),Z1178,Z1178⟩,⟨(R Z1971 u104 104),(R (R Z5478 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2752,(R Z6504 u104 104),Z2752,Z2752⟩⟩,⟨⟨Z455,Z3878,(R (R Z7653 u24 24) u99 99),Z455⟩,⟨Z1368,(R (R Z4768 u72 72) u84 84),Z1368,Z1368⟩,⟨Z2231,(R (R Z5647 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2879,(R Z6736 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z710 80),Z4186,(R (R Z7802 u64 64) u104 104),(R u80 Z710 80)⟩,⟨(R u93 Z1490 93),Z5093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z6918,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R Z7235 u24 24),(R u1 Z42 1)⟩,⟨Z1065,Z4419,Z1065,Z1065⟩,⟨Z1821,(R Z5378 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6366 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3741,(R Z7522 u99 99),Z267⟩,⟨Z1199,Z4607,Z1199,Z1199⟩,⟨Z2044,Z5527,Z2044,Z2044⟩,⟨Z2777,Z6548,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z3986 u72 72) u84 84),(R Z7688 u99 99),(R u12 Z518 12)⟩,⟨Z1394,(R Z4809 u72 72),Z1394,Z1394⟩,⟨(R u106 Z2279 106),Z5678,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u113 Z2933 113),Z6795,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4232,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5148,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z5871,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3254,(R Z6958 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7315,(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R Z4470 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R Z6420 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,Z3799,(R Z7542 u104 104),Z300⟩,⟨Z1304,(R (R Z4683 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5557,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,(R Z6592 u99 99),Z2815,Z2815⟩⟩,⟨⟨(R Z563 u76 76),(R Z4026 u72 72),Z7716,(R Z563 u76 76)⟩,⟨Z1414,(R Z4845 u72 72),Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z5739 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,(R (R Z6828 u24 24) u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4278 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2494 49),Z6012,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R Z7362 u99 99) u104 104),Z141⟩,⟨Z1140,(R Z4530 u96 96),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5445,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6466 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3845,Z7582,(R u103 Z346 103)⟩,⟨Z1343,Z4716,Z1343,Z1343⟩,⟨(R u106 Z2184 106),(R Z5599 u96 96),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2840,Z6656,Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4124,Z7749,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z4874 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3047 u124 124),(R (R Z6855 u64 64) u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z954,(R Z4327 u96 96),Z954,Z954⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5266 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6100 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,Z7089,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7107 u24 24),(R u1 Z8 1)⟩,⟨Z980,Z4346,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6140 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3641,(R Z7382 u64 64),(R u12 Z158 12)⟩,⟨Z1146,(R Z4538 u96 96),Z1146,Z1146⟩,⟨Z1937,(R Z5458 u96 96),Z1937,Z1937⟩,⟨Z2734,(R Z6476 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z366,Z3854,(R (R Z7634 u24 24) u99 99),Z366⟩,⟨Z1348,(R (R Z4723 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2189,Z5612,Z2189,Z2189⟩,⟨(R (R Z2862 u24 24) u64 64),Z6680,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4147 u96 96),(R (R Z7771 u99 99) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6864,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,Z7202,(R u65 Z30 65)⟩,⟨Z1005,Z4384,Z1005,Z1005⟩,⟨(R u106 Z1755 106),(R Z5342 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2555 113),Z6256,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R Z7506 u24 24),(R u65 Z232 65)⟩,⟨Z1183,(R (R Z4577 u60 60) u124 124),Z1183,Z1183⟩,⟨(R u103 Z2019 103),Z5498,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2763,Z6524,Z2763,Z2763⟩⟩,⟨⟨Z491,Z3883,(R (R Z7662 u24 24) u104 104),Z491⟩,⟨Z1381,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1381,Z1381⟩,⟨(R Z2240 u99 99),(R Z5654 u96 96),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2889 u104 104),Z6753,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z724,Z4198,Z7835,Z724⟩,⟨(R u93 Z1496 93),Z5109,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5854 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3207,(R Z6947 u24 24),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R Z7258 u99 99),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R Z4427 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R Z5385 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3761,Z7527,Z282⟩,⟨(R (R Z1250 u72 72) u84 84),Z4614,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2049,(R Z5536 u96 96),Z2049,Z2049⟩,⟨Z2782,(R Z6565 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z550,(R Z3999 u72 72),(R Z7696 u64 64),Z550⟩,⟨Z1402,(R (R Z4815 u72 72) u96 96),Z1402,Z1402⟩,⟨(R u45 Z2300 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2953,(R Z6806 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4243 u60 60) u124 124),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1532 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5976,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3263,(R Z6975 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R Z7334 u24 24) u99 99),(R u1 Z101 1)⟩,⟨Z1127,Z4498,Z1127,Z1127⟩,⟨Z1860,Z5425,Z1860,Z1860⟩,⟨(R Z2675 u124 124),(R Z6448 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3821,Z7547,(R Z322 u39 39)⟩,⟨Z1321,Z4692,Z1321,Z1321⟩,⟨(R u106 Z2170 106),Z5576,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u103 Z2821 103),(R Z6604 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4034 u72 72),(R Z7729 u64 64),(R u12 Z573 12)⟩,⟨(R u12 Z1421 12),(R (R Z4855 u72 72) u96 96),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2321 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3020 u60 60),Z6833,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z908,(R Z4300 u84 84),Z908,Z908⟩,⟨(R u93 Z1590 93),Z5226,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6048,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z7039,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z7112 u24 24),(R u1 Z18 1)⟩,⟨(R Z984 u84 84),Z4355,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6184,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z164,Z3647,Z7491,Z164⟩,⟨Z1161,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1161,Z1161⟩,⟨Z1946,(R Z5463 u96 96),Z1946,Z1946⟩,⟨Z2743,(R Z6486 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3861,(R Z7638 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1355,(R (R Z4728 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2199,(R (R Z5622 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2867,(R Z6706 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z671,Z4174,(R Z7777 u99 99),Z671⟩,⟨(R u29 Z1483 29),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5803,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7207 u104 104),Z35⟩,⟨(R Z1015 u24 24),Z4406,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1786 u39 39),(R (R Z5363 u84 84) u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,(R Z6292 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z250,Z3722,(R Z7510 u24 24),Z250⟩,⟨Z1191,Z4584,Z1191,Z1191⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5502,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2770,(R Z6534 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u106 Z503 106),(R Z3895 u72 72),(R (R Z7672 u24 24) u64 64),(R u106 Z503 106)⟩,⟨Z1385,(R (R Z4794 u72 72) u84 84),Z1385,Z1385⟩,⟨(R u12 Z2249 12),(R Z5661 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2893,(R Z6767 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R Z748 u16 16),(R Z4211 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z5121,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3232 u64 64),(R Z6951 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,Z7307,(R u65 Z67 65)⟩,⟨Z1102,Z4447,Z1102,Z1102⟩,⟨Z1830,(R Z5389 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3765,(R Z7533 u99 99),Z292⟩,⟨Z1254,Z4620,Z1254,Z1254⟩,⟨(R Z2053 u39 39),(R Z5540 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2786,(R (R Z6570 u99 99) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z556,(R (R Z4007 u72 72) u96 96),(R Z7703 u99 99),Z556⟩,⟨Z1407,(R (R Z4827 u72 72) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2304 45),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u106 Z2982 106),Z6812,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4250,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2477 80),Z5986,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3304,Z6987,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R Z7342 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z1133,Z4507,Z1133,Z1133⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5432 u96 96),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6452 u24 24),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3826,Z7553,(R Z326 u39 39)⟩,⟨Z1329,(R (R Z4700 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u106 Z2176 106),(R (R Z5584 u60 60) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2828,(R Z6620 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4040 u60 60) u72 72) u124 124),(R Z7734 u99 99),(R u12 Z580 12)⟩,⟨(R u12 Z1430 12),(R Z4859 u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2325 109),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,(R Z6840 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z931 u84 84),(R Z4306 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6057,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,Z7082,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3405,(R Z7145 u104 104),(R u65 Z22 65)⟩,⟨Z991,Z4364,Z991,Z991⟩,⟨(R Z1736 u42 42),(R (R Z5310 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2531 49),Z6196,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3656,Z7495,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1172 u24 24),(R Z4548 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1950,(R (R Z5470 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2749,(R (R Z6492 u24 24) u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R (R Z7642 u24 24) u64 64),(R u65 Z434 65)⟩,⟨Z1359,(R Z4754 u72 72),Z1359,Z1359⟩,⟨Z2212,Z5642,Z2212,Z2212⟩,⟨Z2873,Z6720,Z2873,Z2873⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4179 u60 60) u124 124),(R Z7797 u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5078 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z5807,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z6890,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7214 u64 64),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),Z4414,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,(R Z5373 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6356 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3733,Z7516,Z262⟩,⟨Z1196,Z4602,Z1196,Z1196⟩,⟨Z2041,Z5515,Z2041,Z2041⟩,⟨Z2774,Z6541,Z2774,Z2774⟩⟩,⟨⟨Z512,(R Z3980 u72 72),(R (R Z7684 u24 24) u64 64),Z512⟩,⟨Z1391,(R Z4801 u72 72),Z1391,Z1391⟩,⟨(R u106 Z2269 106),Z5675,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u113 Z2921 113),(R Z6778 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4220,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),(R Z5139 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3242,Z6955,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R Z7311 u99 99),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R (R Z4460 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1834,Z1834⟩,⟨Z2647,Z6408,Z2647,Z2647⟩⟩,⟨⟨(R Z296 u72 72),Z3773,(R Z7539 u104 104),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z4680,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5553,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2805,(R Z6580 u99 99),Z2805,Z2805⟩⟩,⟨⟨(R Z560 u76 76),(R Z4014 u72 72),(R Z7707 u104 104),(R Z560 u76 76)⟩,⟨Z1411,(R Z4836 u72 72),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z5723 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2992 106),(R Z6822 u24 24),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4270 u84 84) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),(R Z6000 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3314 u96 96),(R Z7009 u104 104),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7347,(R u65 Z126 65)⟩,⟨Z1137,(R Z4518 u96 96),Z1137,Z1137⟩,⟨(R u109 Z1905 109),(R (R Z5440 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2694 49),(R (R Z6460 u24 24) u99 99),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z343,Z3830,(R Z7567 u24 24),Z343⟩,⟨Z1337,(R (R Z4712 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u106 Z2180 106),Z5594,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u103 Z2832 103),Z6632,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4046 u72 72),(R Z7742 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R Z4870 u72 72),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3044,(R (R Z6848 u99 99) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z936,Z4319,Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5263 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R Z7086 u99 99),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z7177,(R u65 Z26 65)⟩,⟨Z998,Z4374,Z998,Z998⟩,⟨Z1751,(R Z5322 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z6224,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,(R Z7502 u24 24),(R u1 Z207 1)⟩,⟨Z1179,Z4553,Z1179,Z1179⟩,⟨(R Z1972 u104 104),Z5479,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2753,Z6508,Z2753,Z2753⟩⟩,⟨⟨Z459,Z3879,(R (R Z7655 u24 24) u99 99),Z459⟩,⟨Z1369,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1369,Z1369⟩,⟨(R Z2236 u99 99),Z5648,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2881,Z6737,Z2881,Z2881⟩⟩,⟨⟨(R u80 Z711 80),Z4188,(R Z7803 u104 104),(R u80 Z711 80)⟩,⟨(R u93 Z1492 93),Z5096,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5812,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3199,(R Z6920 u24 24),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z7237 u24 24) u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4420,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z6368 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3756,(R Z7523 u104 104),Z268⟩,⟨Z1200,Z4608,Z1200,Z1200⟩,⟨Z2045,(R (R Z5529 u60 60) u124 124),Z2045,Z2045⟩,⟨Z2778,Z6552,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z519 12),(R Z3990 u72 72),(R Z7689 u104 104),(R u12 Z519 12)⟩,⟨Z1395,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5695 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u113 Z2934 113),(R Z6798 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z807 80),Z4234,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),Z5151,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R (R Z5872 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3255,Z6966,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7316,(R u1 Z91 1)⟩,⟨(R Z1121 u24 24),(R Z4471 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1838,Z1838⟩,⟨(R Z2653 u60 60),Z6424,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z302,Z3800,(R Z7543 u104 104),Z302⟩,⟨Z1307,(R (R Z4684 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5558,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2816 103),(R Z6596 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z564,(R Z4027 u72 72),(R Z7717 u64 64),Z564⟩,⟨Z1415,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2317 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,Z6829,Z3012,Z3012⟩⟩,⟨⟨Z883,(R Z4280 u84 84),Z883,Z883⟩,⟨(R u29 Z1566 29),(R Z5211 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,Z7022,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3633,(R (R Z7369 u64 64) u99 99),(R u12 Z146 12)⟩,⟨Z1142,(R Z4531 u96 96),Z1142,Z1142⟩,⟨Z1924,Z5448,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z6468 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3847,(R Z7587 u64 64),(R Z347 u72 72)⟩,⟨Z1344,Z4718,Z1344,Z1344⟩,⟨(R u106 Z2185 106),(R Z5604 u96 96),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4130,(R Z7753 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R Z4875 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z5778,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3048 u124 124),(R Z6856 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z959,(R Z4328 u96 96),Z959,Z959⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5271,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6114,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36082 ok36082)
