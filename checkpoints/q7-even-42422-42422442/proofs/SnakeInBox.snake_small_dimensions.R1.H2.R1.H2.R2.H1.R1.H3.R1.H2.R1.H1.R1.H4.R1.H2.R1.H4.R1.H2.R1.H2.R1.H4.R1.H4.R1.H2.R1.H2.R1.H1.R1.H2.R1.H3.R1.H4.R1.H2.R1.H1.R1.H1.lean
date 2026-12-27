import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s33788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 1044917583901622294) (lf 57349)) (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 499755) (lf 6715425583125804515368) (lf 499755) (lf 499755)) (node (lf 778333) (lf 936838887815544859) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3162439) (lf 1107994367903711264) (lf 13624254603)) (node (lf 8560081976655523119240) (lf 1135024762163740739) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 864786791201767470) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 82472499150870) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3219847) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 12885426200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13490495625) (lf 12885540928) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 1044949471886901328) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269899) (lf 10940022812) (lf 1269899) (lf 1269899)) (node (lf 9002839869819446395028) (lf 9298077833243826683932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632502292552) (lf 792718755963994124) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577781975) (lf 1107963581577822222) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3260709) (lf 7674674279463350894614) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 12215148598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1400987) (lf 11274928168) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1044931880975925296) (lf 1728715) (lf 1728715))) (node (node (lf 774704907278172292) (lf 3539277) (lf 7674593222366639472676) (lf 774704907278172292)) (node (lf 59926672416781) (lf 963856087935844376) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 114358336749600) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339626117) (lf 100060054863896) (lf 9076861034940148318264) (lf 99516339626117)) (node (lf 106114751783085) (lf 6198817663272125448220) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 7674485122781442850828) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 18144022421519) (lf 878307491057238046) (lf 18144022421519) (lf 18144022421519)) (node (lf 135802505339063) (lf 9297915704756752678942) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 792718756098211854) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 7674638246268285353998) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 1098968476816801824) (lf 11074183301)) (node (lf 1384489) (lf 1135012667535679552) (lf 1384489) (lf 1384489)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037))) (node (node (lf 25840603750407) (lf 3539287) (lf 8560181053094384680996) (lf 25840603750407)) (node (lf 130304007577741) (lf 1008898681950502936) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 792724803009511462) (lf 1892455) (lf 1892455))) (node (node (lf 30238650327059) (lf 1597464) (lf 9003056057440805912656) (lf 30238650327059)) (node (lf 16308953267) (lf 774704903049543708) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 1135030259721961550) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1098955282677235724) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214846489) (lf 1135014319085289502) (lf 2214846489) (lf 2214846489)) (node (lf 31339772813353) (lf 7084369466302363254814) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443416725) (lf 85222217744406) (lf 16443416725) (lf 16443416725)) (node (lf 135255903944894) (lf 747678904554356756) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 1107982273275625504) (lf 11208417415)) (node (lf 128104984289447) (lf 1135019264605519939) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575599) (lf 1008900880974069804) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1044913188003184654) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288604685) (lf 3211625) (lf 9002947947960004640806) (lf 3288604685)) (node (lf 91277957943850287122169894) (lf 900818886352863256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 936849886690279480) (lf 16040911015) (lf 16040911015))) (node (node (lf 963870386419851398) (lf 864776894858919964) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101716973740197) (lf 100066027552796) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028331806735) (lf 96767426232368) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664576213) (lf 7674512145478718750734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87046201075363972919820312) (lf 918841537910636588) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362543145) (lf 10603839518) (lf 4362543145) (lf 4362543145)) (node (lf 14967038151) (lf 107756703186971) (lf 14967038151) (lf 14967038151)) (node (lf 3408145) (lf 8560081965106489327636) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 6493992586751244533782) (lf 1138821)) (node (lf 125906229469349) (lf 954862087988478004) (lf 125906229469349) (lf 125906229469349)) (node (lf 1007679) (lf 9297969753449839362088) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 1062939682415673380) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 3293511) (lf 1098992666072973344) (lf 1155085)) (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 106115624304824) (lf 900815588220796974) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 882787999464062998) (lf 1990887) (lf 1990887))) (node (node (lf 29139004465171) (lf 3383707) (lf 9076843016143592292400) (lf 29139004465171)) (node (lf 8781505959783715618958) (lf 954873077803057176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 9298113881832055013440) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1107999866670202960) (lf 15772246187) (lf 15772246187))) (node (node (lf 85837127537679366701088780) (lf 1134992876326379548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 31339772796967) (lf 8265096193911231774748) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034097868) (lf 936833944040112140) (lf 15034097868) (lf 15034097868)) (node (lf 1112522164304265398) (lf 7231862345302922264590) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 9076734915458884042774) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1135014320695902262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 117659019165736) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 891820488761327684) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980775231620) (lf 3539279) (lf 7305703376888051138596) (lf 7527046286980775231620)) (node (lf 90673421184014633310388236) (lf 783713199668314136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 138550143057966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 135249057988640) (lf 7852564517) (lf 7852564517))) (node (node (lf 810733704834072708) (lf 109955995164696) (lf 9002947964452679057476) (lf 810733704834072708)) (node (lf 97318457409704) (lf 7526983236581629083676) (lf 97318457409704) (lf 97318457409704)) (node (lf 59928551661581) (lf 138551887888456) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 9002677717688710758412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86441664369572614550798350) (lf 89620801503262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 135801968418983) (lf 94568603549726) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200348022960848916) (lf 936833944174329870) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566573) (lf 9076680867865308987406) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 936839987327189024) (lf 2617368583)) (node (lf 31339370061863) (lf 109964249645128) (lf 31339370061863) (lf 31339370061863)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 792710509358350348) (lf 16980353237) (lf 16980353237))) (node (node (lf 783713206178758790) (lf 3473755) (lf 9002947946860493013028) (lf 783713206178758790)) (node (lf 6936768500368374268044) (lf 918828887084204056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 1008905279020580916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1044926382142717990) (lf 7047274535) (lf 7047274535))) (node (node (lf 84022336846697872777953286) (lf 734173611149213724) (lf 9076861061328427384936) (lf 84022336846697872777953286)) (node (lf 31339638579221) (lf 7084333436405832597532) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 138552693194836) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662547) (lf 9002749775282748817420) (lf 16443662547) (lf 16443662547))) (node (node (lf 6509830175) (lf 810740302842593320) (lf 6509830175) (lf 6509830175)) (node (lf 35737953558553) (lf 864777995108745246) (lf 35737953558553) (lf 35737953558553)) (node (lf 47834326425623) (lf 882790749182656534) (lf 47834326425623) (lf 47834326425623)) (node (lf 211114554818624) (lf 891794094777696276) (lf 211114554818624) (lf 211114554818624)))) (node (node (node (lf 110512261111943) (lf 3473723) (lf 1044936275599491104) (lf 110512261111943)) (node (lf 101716705222821) (lf 117653516173379) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819292319) (lf 117659287601196) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 81372987523092) (lf 14967038111) (lf 14967038111))) (node (node (lf 1225005489071439884) (lf 3309933) (lf 7674674293757002055728) (lf 1225005489071439884)) (node (lf 97318524510351) (lf 1008905279020367896) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147973) (lf 12214452278) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1098979473275912248) (lf 1908841) (lf 1908841))) (node (node (lf 31338296188949) (lf 918820090991370268) (lf 31338296188949) (lf 31338296188949)) (node (lf 134702322573477) (lf 7896071240443822080028) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364581849158054887438) (lf 114359612276816) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104664461493) (lf 6789077437138304417806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 11544059948) (lf 1351843) (lf 1351843)) (node (lf 106115288719541) (lf 117658348077086) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650839) (lf 114359611818016) (lf 16577650839) (lf 16577650839)) (node (lf 3358995) (lf 9002839851673342902292) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7674584207470803320854) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1135006073083625524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548467) (lf 7527136365566029725736) (lf 1548467) (lf 1548467)) (node (lf 1007699) (lf 936839992360697894) (lf 1007699) (lf 1007699))) (node (node (lf 5167751181) (lf 3424585) (lf 1099008059235991584) (lf 5167751181)) (node (lf 15772000427) (lf 711654505045000216) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 112161863598126) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1098960781578240022) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 107212852920344) (lf 9076680890955053170744) (lf 46732801155093)) (node (lf 3288719405) (lf 1008918473160097816) (lf 3288719405) (lf 3288719405)) (node (lf 7181295691) (lf 123158187999296) (lf 7181295691) (lf 7181295691)) (node (lf 68726792429613) (lf 1071986462813962348) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 103914386137229) (lf 878296495940796446) (lf 103914386137229) (lf 103914386137229)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 1098963530625744908) (lf 7718215763) (lf 7718215763)) (node (lf 974953) (lf 8707601871202370748430) (lf 974953) (lf 974953)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 747687700647411744) (lf 4630814725)) (node (lf 127005875314855) (lf 107215269249088) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074909) (lf 7527055302971760164908) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1071964473856475204) (lf 6510321693) (lf 6510321693))) (node (node (lf 3154239499) (lf 3424597) (lf 9076590807967389319204) (lf 3154239499)) (node (lf 97318390292645) (lf 918821190502694936) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 864790089736650804) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 882795696045457444) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 116559171977240) (lf 9076861041537218084932) (lf 7822230220957683957892)) (node (lf 1466419) (lf 9297870667660967264284) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 116561923440716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 747674506507845644) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 999886538786652302) (lf 963857187447791646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7010591510958326464662) (lf 8264925058224903012382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916741) (lf 698140415546802196) (lf 14295916741) (lf 14295916741)) (node (lf 139104597278908) (lf 8781587005880947834894) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 1107976775717404704) (lf 4765048839)) (node (lf 57727649128485) (lf 1135017065582231619) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564735) (lf 109962706092076) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1062926487001071628) (lf 16980353181) (lf 16980353181))) (node (node (lf 95668115988614) (lf 3408225) (lf 6789194543922755797030) (lf 95668115988614)) (node (lf 8707709974640019669132) (lf 1135001672419213336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575462789314) (lf 9298113875234985246772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 882802293115224112) (lf 7986798631) (lf 7986798631))) (node (node (lf 118208171532435) (lf 774708756574732316) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 129752774959212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019665060905138) (lf 9076680866765797359628) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 53328528777241) (lf 13087604776) (lf 53328528777241) (lf 53328528777241)) (node (lf 3825655833) (lf 900806792127774750) (lf 3825655833) (lf 3825655833)) (node (lf 12617996332616565440534) (lf 1071941933532561430) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3293443) (lf 1098959680723746836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812293645844612) (lf 3440961) (lf 936856480001851424) (lf 900812293645844612)) (node (lf 128105521160357) (lf 1597518) (lf 128105521160357) (lf 128105521160357)) (node (lf 1564831) (lf 7084360467899201519662) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600452128) (lf 828743704423890964) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1225023082331373580) (lf 3482023) (lf 7674728336952530599984) (lf 1225023082331373580)) (node (lf 131403519221903) (lf 900819985864507416) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 9298167919530025418806) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 1062957273326649412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1261038684137005076) (lf 107212853329948) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 134702859493557) (lf 900805692616146972) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 134150821576820) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980596) (lf 828740400520101902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 864792845495992488) (lf 7084324435803647606824) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101255893) (lf 134150821412896) (lf 15101255893) (lf 15101255893)) (node (lf 3211543) (lf 9003056024455457079316) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204363) (lf 3244321) (lf 7305703369191469744150) (lf 1204363)) (node (lf 8412526040113556504708) (lf 864791188510081078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564843) (lf 9298023796645367906344) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 828759098861748272) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049477) (lf 3391821) (lf 6494001601647080685604) (lf 95118293049477)) (node (lf 1417261) (lf 864776894657298456) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 11677581358) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 96766150443040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980732527781374738436) (lf 94568939094040) (lf 8707800052675719594040) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 14362001432) (lf 4362477613) (lf 4362477613)) (node (lf 1053954476615417994) (lf 112163608428616) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788191944845590572) (lf 1108019657879502964) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 990895282651873428) (lf 819741998096760862) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107957911) (lf 7084306415907579953182) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 738668406630473742) (lf 16309215443) (lf 16309215443)) (node (lf 958521) (lf 6789149494732342476814) (lf 958521) (lf 958521)))) (node (node (node (lf 13221568645) (lf 3440941) (lf 891802890870751264) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 12886237248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1062958374113345606) (lf 8389369933) (lf 8389369933))) (node (node (lf 5301854223) (lf 3408215) (lf 8560118002699601379364) (lf 5301854223)) (node (lf 130303739125925) (lf 810740295393411096) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 9298023803242437673012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1062939681140604964) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830433718291) (lf 123158389325848) (lf 9003056051943247773766) (lf 47830433718291)) (node (lf 12282405043) (lf 8264898035527627112476) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 138552156323916) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 891789696731185164) (lf 1957999) (lf 1957999))) (node (node (lf 18144022470681) (lf 10940039198) (lf 18144022470681) (lf 18144022470681)) (node (lf 9076653869361651826838) (lf 7822230222052832739358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482325) (lf 936833944576983060) (lf 16443482325) (lf 16443482325)) (node (lf 16510730462) (lf 9076861011850404134926) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 936845484885409824) (lf 13355786375)) (node (lf 92919941079177) (lf 963882476215304259) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 747675612596191246) (lf 6510338079) (lf 6510338079))) (node (node (lf 5435940877) (lf 3162467) (lf 7674674288259443916838) (lf 5435940877)) (node (lf 61026184060967) (lf 1008901980485435416) (lf 61026184060967) (lf 61026184060967)) (node (lf 1035945575395639430) (lf 864791189248278582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1062946278210371632) (lf 15638257863) (lf 15638257863))) (node (node (lf 819742003734659206) (lf 878297595318222876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93091568025198314593337380) (lf 8264952078723155656732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 85222218596374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 9003074034455920082956) (lf 8389566549) (lf 8389566549))) (node (node (lf 4362346521) (lf 810742501865848876) (lf 4362346521) (lf 4362346521)) (node (lf 31339638497305) (lf 112160789856286) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038389123694614) (lf 96760244731931) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3178821) (lf 936857579513495584) (lf 1138699)) (node (lf 128104984289417) (lf 14227767363) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362543153) (lf 7379517380278345973806) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 1062930885047582740) (lf 876645) (lf 876645))) (node (node (lf 10134659219) (lf 3375481) (lf 7674737344151785357360) (lf 10134659219)) (node (lf 105015105872015) (lf 918839882200645656) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399365) (lf 8265060184905422045248) (lf 14027399365) (lf 14027399365)) (node (lf 128108541313192) (lf 1044943974328762438) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 221203) (lf 963859940924637212) (lf 221203) (lf 221203)) (node (lf 134702322458773) (lf 7822338307344378200092) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465225) (lf 698140415009931276) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 1044913185855111182) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044227608610) (lf 107214061289518) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105565532897448) (lf 7084333443002902364200) (lf 105565532897448) (lf 105565532897448)) (node (lf 15034138836) (lf 747687708499165220) (lf 15034138836) (lf 15034138836)) (node (lf 3424537) (lf 738672804677025814) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 1098960780235374614) (lf 286725)) (node (lf 95119098552453) (lf 819754099167117364) (lf 95119098552453) (lf 95119098552453)) (node (lf 1007677) (lf 7084360464600666636328) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 936838892849070116) (lf 761939) (lf 761939))) (node (node (lf 11476787339) (lf 3211591) (lf 1044949469739221024) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 15033720928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115557171377) (lf 8265006131814288850990) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 747680010642702358) (lf 1876163) (lf 1876163))) (node (node (lf 14161436819) (lf 3416479) (lf 8781587024572645507120) (lf 14161436819)) (node (lf 8781505959783715651750) (lf 1135012667535654936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 1135012667535769664) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1062963870396416080) (lf 15906726059) (lf 15906726059))) (node (node (lf 1286173) (lf 10469531676) (lf 1286173) (lf 1286173)) (node (lf 9002857884217955877012) (lf 1008892084881047580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 828747552983023628) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 6125057700878335901710) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8560117995003019984918) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 12214362166) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 855787295240175770) (lf 8265096200508301541416) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 1062946279485440048) (lf 1728667) (lf 1728667))) (node (node (lf 918820095354028164) (lf 3359055) (lf 8560036937906308562980) (lf 918820095354028164)) (node (lf 59926403915789) (lf 1008892084880637976) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 127552476479520) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670533) (lf 105564055535640) (lf 7674737355146901635140) (lf 117108525670533)) (node (lf 106114751783081) (lf 6346391615862070296604) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928820162629) (lf 9298113886230101524552) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 666609712812425228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86440483642843358226989070) (lf 900806791725080606) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 792711607997562894) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007731) (lf 8560081961807954444302) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 1107975676205760544) (lf 13221666949)) (node (lf 26940786663461) (lf 918844280247222339) (lf 26940786663461) (lf 26940786663461)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1071984265065775208) (lf 16980386013) (lf 16980386013))) (node (node (lf 43433863667727) (lf 3359067) (lf 8560226089090658467876) (lf 43433863667727)) (node (lf 103915460010125) (lf 11274616856) (lf 103915460010125) (lf 103915460010125)) (node (lf 56630687948871) (lf 7822338320538517733428) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 828753600028540966) (lf 7449944167) (lf 7449944167))) (node (node (lf 47830836371475) (lf 138549404860440) (lf 9076843033735778336848) (lf 47830836371475)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 16912449614) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1107962482066194444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 35736342749209) (lf 774711505823563816) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772813337) (lf 7527091324072197799966) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024097) (lf 792714901499150356) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13355901063) (lf 3178809) (lf 882806686598234144) (lf 13355901063)) (node (lf 101716168335497) (lf 1135019269370642508) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575583) (lf 11543363628) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1062927586512699406) (lf 1843423) (lf 1843423))) (node (node (lf 5436088333) (lf 3342697) (lf 9076843010646034153510) (lf 5436088333)) (node (lf 91277957880799342247591950) (lf 918833285130780696) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874309) (lf 7896125297933001785398) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1044936277747367992) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143619768341) (lf 878307490923020316) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 7379562406379015110684) (lf 101716973740181) (lf 101716973740181)) (node (lf 61028197523471) (lf 101165472743480) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 675618011578810382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 303139) (lf 94568939372588) (lf 303139) (lf 303139)) (node (lf 4362543129) (lf 1134993975838097438) (lf 4362543129) (lf 4362543129)) (node (lf 14967038103) (lf 107762541953056) (lf 14967038103) (lf 14967038103)) (node (lf 3440913) (lf 7231952420594004721684) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 6789140491931134230550) (lf 1204357)) (node (lf 99517413499013) (lf 954862082686738484) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 7084369471799921393704) (lf 417835) (lf 417835)) (node (lf 778315) (lf 1071946881670430756) (lf 778315) (lf 778315))) (node (node (lf 1946263563) (lf 3342663) (lf 1107999865461932064) (lf 1946263563)) (node (lf 3154485291) (lf 16912769148) (lf 3154485291) (lf 3154485291)) (node (lf 106115624304816) (lf 109962840309806) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 891795198718820374) (lf 1892547) (lf 1892547))) (node (node (lf 46732801122323) (lf 3178881) (lf 9003074054247129382960) (lf 46732801122323)) (node (lf 8781505959233624260750) (lf 963880277192015896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012041) (lf 8265105220901695832128) (lf 15638012041) (lf 15638012041)) (node (lf 1071986469458493610) (lf 1062977064535949416) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 85837127663781805736280084) (lf 1135014318951071772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097864) (lf 1044920335097200652) (lf 15034097864) (lf 15034097864)) (node (lf 974965) (lf 7305649321597894688782) (lf 974965) (lf 974965)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 9076843001849941131286) (lf 4630618117)) (node (lf 100617059377319) (lf 918839888039215168) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575901) (lf 123156577386536) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 936856485035114564) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828892453707908) (lf 3244369) (lf 7674638258362913259556) (lf 918828892453707908)) (node (lf 90673421238059478307651596) (lf 819741997224149016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943859833552900) (lf 7084369478396991160372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 747687707224096804) (lf 6778560549) (lf 6778560549))) (node (node (lf 954848892909928580) (lf 112161125400600) (lf 9076734940747651481668) (lf 954848892909928580)) (node (lf 105564995961004) (lf 711654508266242076) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947140) (lf 13690847308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 675616912067182604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86441664369572064459407374) (lf 86866653634590) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 135801968418967) (lf 7084333437505344225310) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879316) (lf 1044920335231418382) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852565098911132447113276) (lf 9076689875064563744782) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 1044926379994693664) (lf 4764852231)) (node (lf 57727649128487) (lf 954873077803057219) (lf 57727649128487) (lf 57727649128487)) (node (lf 16980091053) (lf 105564659515436) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 828739306377379852) (lf 14832803997) (lf 14832803997))) (node (node (lf 86871016292486) (lf 3539291) (lf 9076734923155465437220) (lf 86871016292486)) (node (lf 8707709976289488486564) (lf 963864884028997656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821735768159698950) (lf 12080234548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 1062940780652232742) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517438318590189256710) (lf 711654507528044572) (lf 9076870070726705397868) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 783712102304301084) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 7674638245168773726220) (lf 16443662515) (lf 16443662515))) (node (node (lf 53330676293663) (lf 864783498371137576) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362543159) (lf 8265006123018195828766) (lf 4362543159) (lf 4362543159)) (node (lf 52232641372183) (lf 891797948437413910) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 936830091722489876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111941) (lf 3350935) (lf 1062950674377408544) (lf 110512261111941)) (node (lf 97318121808009) (lf 123151745400899) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564855) (lf 123156845821996) (lf 1564855) (lf 1564855)) (node (lf 1826975) (lf 738671711876317204) (lf 1826975) (lf 1826975))) (node (node (lf 1225023081257484300) (lf 3162479) (lf 8560118009296671146032) (lf 1225023081257484300)) (node (lf 131403519221931) (lf 12080021528) (lf 131403519221931) (lf 131403519221931)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 891820487486259268) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330428900450345598996) (lf 918841536836894748) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134702322573461) (lf 8265006121918684200988) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644900102929465358) (lf 127553751810152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 738668406630514702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368227) (lf 11543273516) (lf 1368227) (lf 1368227)) (node (lf 101717107974313) (lf 123155906297886) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164759) (lf 127553751547936) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195157) (lf 9076680871163843870740) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 8560027923010472411158) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1135006070465912884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548459) (lf 864783492666884136) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1044926383417786406) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217805837) (lf 3457353) (lf 1108015258624950304) (lf 42334217805837)) (node (lf 11745452171) (lf 756690501989793816) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 954858784151945262) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1107967980832997398) (lf 1925283) (lf 1925283))) (node (node (lf 46731190509573) (lf 86865915133976) (lf 7674737348549831868472) (lf 46731190509573)) (node (lf 3288719401) (lf 13690830872) (lf 3288719401) (lf 3288719401)) (node (lf 5302214667) (lf 9298167925027583557696) (lf 5302214667) (lf 5302214667)) (node (lf 59930162339885) (lf 1099008060578234476) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 121506572181645) (lf 783715955963707422) (lf 121506572181645) (lf 121506572181645)) (node (lf 93696104703966975552176150) (lf 9298167905236374257692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 675618011243266062) (lf 14430150867) (lf 14430150867)) (node (lf 974905) (lf 8781388847497343172622) (lf 974905) (lf 974905)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 792723697592205344) (lf 9463472261)) (node (lf 100617059360903) (lf 954868679756505152) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1098986071620747332) (lf 6241820749) (lf 6241820749))) (node (node (lf 2080497671) (lf 3473749) (lf 7231952429390097743908) (lf 2080497671)) (node (lf 97318390292621) (lf 86866653331480) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 7822284277342989189172) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 891802895300214820) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248516) (lf 116553870237720) (lf 8560226107782356140102) (lf 954862087519248516)) (node (lf 3691421747) (lf 6641584557038233780252) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 9298113888429124780108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 792710503452639244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 999903581552459926) (lf 963877533244899358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416787) (lf 792718756500865044) (lf 16443416787) (lf 16443416787)) (node (lf 139104060407996) (lf 9002947934765865107470) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 828759092217905184) (lf 9597689991)) (node (lf 57728185999397) (lf 112155421147203) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592311) (lf 9298059827641410191404) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1107962483274858508) (lf 1826911) (lf 1826911))) (node (node (lf 783713206178758790) (lf 3440993) (lf 7674638259462424887334) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 864786790262095896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 963880284776317062) (lf 117659824472116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 891809492369981488) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488007) (lf 774704902311346204) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325255864341) (lf 7379508363183486566428) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 85221547507724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 9076689873965052117004) (lf 2007157) (lf 2007157))) (node (node (lf 4362346525) (lf 1134999476013858856) (lf 4362346525) (lf 4362346525)) (node (lf 35737953542185) (lf 109961766567966) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248672278) (lf 1098963531296833558) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 1107966880112705556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812293645844612) (lf 3473729) (lf 1044942872669356064) (lf 900812293645844612)) (node (lf 128104447385737) (lf 138546787237955) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 882786899952435220) (lf 15101321425) (lf 15101321425))) (node (node (lf 1204243) (lf 3359091) (lf 8560172052492199690288) (lf 1204243)) (node (lf 96218744414351) (lf 1008906378532012056) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012103) (lf 138550679928886) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542568) (lf 1098986070345678916) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1269787) (lf 954852741669879836) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 7822320292945868685340) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412365) (lf 135250333204598) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513849524) (lf 882783596853854222) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845495992488) (lf 7527046293573482151976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14430150857) (lf 135247849324571) (lf 14430150857) (lf 14430150857)) (node (lf 3277079) (lf 9076843000750429503508) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 8560081966206000955414) (lf 1335435)) (node (lf 1368103) (lf 963870381587324982) (lf 1368103) (lf 1368103)) (node (lf 1564827) (lf 7822320299542938452008) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 882802294390292528) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093893) (lf 3440973) (lf 6789149506826970382372) (lf 112710479093893)) (node (lf 24741897609229) (lf 900805692213133336) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630403) (lf 1135002771931119662) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 101164197019680) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 98966985670680) (lf 9002947957855609290808) (lf 83418980840614172431630340)) (node (lf 4362477609) (lf 15033171992) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 954873077803106376) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 639588115048153100) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 990895282651873420) (lf 878301993499017246) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 135802102669491) (lf 756691604051656734) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 7852597305) (lf 7674593210272011567118) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 936838887815544864) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 12885450816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1071965573368102982) (lf 6241755165) (lf 6241755165))) (node (node (lf 5301985295) (lf 3424599) (lf 7674728330355460833316) (lf 5301985295)) (node (lf 97318390243469) (lf 819747494782369816) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 900818886755680308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1071946880395362340) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 286744) (lf 9076843028238220197958) (lf 30238650343447)) (node (lf 12148170899) (lf 92369446043676) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 14227767374) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648378493627318350) (lf 936825693675978764) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 2214846493) (lf 10603749406) (lf 2214846493) (lf 2214846493)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803989) (lf 1044920335634071572) (lf 14832803989) (lf 14832803989)) (node (lf 16510730430) (lf 7305586274501646270484) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 1044931877552914464) (lf 10134610055)) (node (lf 128104447402149) (lf 13691543628) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 792711608869978126) (lf 6376054863) (lf 6376054863))) (node (node (lf 3288604687) (lf 3195235) (lf 8560118003799113007142) (lf 3288604687)) (node (lf 61026184060943) (lf 11677319192) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1098975075229401136) (lf 15638257831) (lf 15638257831))) (node (node (lf 963857191810515078) (lf 810737553593761820) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93091568025198314593337364) (lf 98966515908636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 10402988064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566517) (lf 9076861010750892507148) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830169) (lf 864785697394393132) (lf 6509830169) (lf 6509830169)) (node (lf 3825639465) (lf 9298077834343338311710) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 96767425511456) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3195205) (lf 1062958370958917664) (lf 1006739467)) (node (lf 128105521160329) (lf 1135023662652096579) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362543137) (lf 8264961095818015064110) (lf 4362543137) (lf 4362543137)) (node (lf 106994141370981130044981282) (lf 1071938084302340116) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3424633) (lf 8560181059691454447664) (lf 12013707411)) (node (lf 131404458746023) (lf 105558351282200) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 112163071557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108407095464) (lf 1062958372838277190) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1286299) (lf 963856087936163868) (lf 1286299) (lf 1286299)) (node (lf 6936804533563976614036) (lf 7896125283639350624284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223439) (lf 85221546655756) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 1062927584633028622) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565532881064) (lf 783718699374067752) (lf 105565532881064) (lf 105565532881064)) (node (lf 14363033800) (lf 792723704772952100) (lf 14363033800) (lf 14363033800)) (node (lf 3473689) (lf 828744798566613014) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 1107967979624333334) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 864790095440904244) (lf 125905692598437) (lf 125905692598437)) (node (lf 516147) (lf 7822230227550390878248) (lf 516147) (lf 516147)) (node (lf 761931) (lf 936838890701586468) (lf 761931) (lf 761931))) (node (node (lf 13624270987) (lf 3227975) (lf 1062963868517138464) (lf 13624270987)) (node (lf 8560118009301034123400) (lf 15033172035) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 869299194305118384) (lf 105564793733166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 792716006916489238) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 9002947953457562779696) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 918844280247222296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638077641) (lf 8265096213702441074752) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 1071971069651173456) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143888187405) (lf 13087506460) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857885867424645268) (lf 10469621788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 882790748511567884) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577650871) (lf 6493992582353198022670) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3326245) (lf 9076680872263355498518) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 13087719478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548349) (lf 116559507521576) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1071953478740197424) (lf 1663131) (lf 1663131))) (node (node (lf 918828891447050372) (lf 3408207) (lf 6789194542823244169252) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 10469212184) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943860034904130) (lf 123156980039726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 129751499767840) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136348821) (lf 105557613084696) (lf 9002902928456405270596) (lf 117110136348821)) (node (lf 106114751766697) (lf 6641539521041959993372) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388872717) (lf 117661166649416) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 6493920523659648335884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86441664234464075638292494) (lf 900827138461597726) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 7674674275065304383502) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 792724797103849504) (lf 13221798021)) (node (lf 31338833174565) (lf 109962102161480) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1099005862830047336) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911371) (lf 3391835) (lf 8707800041680603316260) (lf 96217938911371)) (node (lf 130304812884133) (lf 810742494416699416) (lf 130304812884133) (lf 130304812884133)) (node (lf 47834057990151) (lf 8265060178308352278580) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 891803994811842598) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832446984211) (lf 138546787147800) (lf 9003074071839315427408) (lf 47832446984211)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 117661971955796) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395719213236274) (lf 6493992581253686394892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 53328528793625) (lf 783718705078321192) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 747682760361295894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024065) (lf 828743699054985236) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 891813885987192864) (lf 13356032135)) (node (lf 128105521160359) (lf 116553870327875) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581247) (lf 1135001672419491884) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 1098956383531728910) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219405) (lf 3195245) (lf 9076861025044543668262) (lf 5436219405)) (node (lf 91277957943850287122169870) (lf 98961281417240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1477224663142154308) (lf 112162400469046) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16577781927) (lf 1062950676256882744) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301653) (lf 900805692213452828) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025331) (lf 7527136358968959959068) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644900102929465414) (lf 107762542510148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706483601589) (lf 6051207674188580175886) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 319523) (lf 107213927071788) (lf 319523) (lf 319523)) (node (lf 3825541145) (lf 116558836432926) (lf 3825541145) (lf 3825541145)) (node (lf 16577650887) (lf 108856349032475) (lf 16577650887) (lf 16577650887)) (node (lf 3457297) (lf 7305739396888977145876) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 7231862349700968775702) (lf 1335429)) (node (lf 125906229502117) (lf 12080930868) (lf 125906229502117) (lf 125906229502117)) (node (lf 94905178124558540946620442) (lf 8264961092519480180776) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 792724804284579878) (lf 1007711) (lf 1007711))) (node (node (lf 3020136461) (lf 3375433) (lf 1071984262045827104) (lf 3020136461)) (node (lf 11745468587) (lf 16912449603) (lf 11745468587) (lf 11745468587)) (node (lf 106115624272048) (lf 9298059828740921819182) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 1044917586049695766) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 89620666875928) (lf 9076861030542101807152) (lf 29139004497941)) (node (lf 1450033) (lf 13422362648) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 117660629778496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1099005861554978920) (lf 1941613) (lf 1941613))) (node (node (lf 85837127663781805736280076) (lf 756694358199435294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 30239992635415) (lf 9298113862040845713436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 7674584203072756809742) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 9076861016248450646038) (lf 2483200005)) (node (lf 127005338443943) (lf 105564055650368) (lf 127005338443943) (lf 127005338443943)) (node (lf 8389140541) (lf 138549740404776) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1044942876092203076) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3375445) (lf 8560081973902582349860) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 864777994168942616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117111747322053) (lf 8264961099116549947444) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 792723703497883684) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087519248530) (lf 112155286855704) (lf 9003056050843736145988) (lf 954862087519248530)) (node (lf 105564995961000) (lf 8264852999531353325596) (lf 105564995961000) (lf 105564995961000)) (node (lf 100344237589254090412032012) (lf 1135019264605536332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 6051207673089068548108) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 105014031999119) (lf 107212987547678) (lf 105014031999119) (lf 105014031999119)) (node (lf 135802505322663) (lf 783713201815928862) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308434414017740820) (lf 1062934733740933134) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104597410012) (lf 8560226076996030562318) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2617434119) (lf 3326259) (lf 1062940778772611104) (lf 2617434119)) (node (lf 57728185999399) (lf 13422362691) (lf 57728185999399) (lf 57728185999399)) (node (lf 16980091037) (lf 9298023798844391161900) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 882782501905924108) (lf 16980353229) (lf 16980353229))) (node (node (lf 95667109314694) (lf 3318163) (lf 9076843009546522525732) (lf 95667109314694)) (node (lf 8707655931444491223180) (lf 1008900880973791256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 1135006070466002996) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1098969577671262246) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546404981246148614) (lf 878288799225069596) (lf 9076897092324469669996) (lf 84023517546404981246148614)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 138552827412566) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 8560081960708442816524) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214830105) (lf 918826693899681832) (lf 2214830105) (lf 2214830105)) (node (lf 31339772715033) (lf 105563719991326) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 936833944711200790) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 1044916484389994516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92368171745412) (lf 3375425) (lf 1098979471933243424) (lf 92368171745412)) (node (lf 128104984289445) (lf 1335374) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 747678911131074580) (lf 1843297) (lf 1843297))) (node (node (lf 10035389090458612383756) (lf 3244399) (lf 8707691961886615994416) (lf 10035389090458612383756)) (node (lf 97318524477583) (lf 1135006070465789976) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399367) (lf 117659958689846) (lf 14027399367) (lf 14027399367)) (node (lf 13282128667113555558440) (lf 936856483760046148) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330428900450345598996) (lf 89620667285532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447589) (lf 105563585773596) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929432590) (lf 129752775065708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134705544077493) (lf 747675606019473422) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 13087637548) (lf 1400995) (lf 1400995)) (node (lf 106115288719529) (lf 138549069316126) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 129752774836256) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 9076689878363098628116) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 9076536757075279380502) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1135014320561684532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548443) (lf 8265006128515753967656) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 3539273) (lf 1108016358136594464) (lf 95118293049483)) (node (lf 15772016811) (lf 783712100156669976) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 963865983540903982) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 90169080578080) (lf 1990851) (lf 1990851))) (node (node (lf 46732801187861) (lf 107212987154456) (lf 9076689898154307928120) (lf 46732801187861)) (node (lf 4362477615) (lf 639000) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1108015259832991852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 846763051944411276) (lf 783713201077731358) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309199059) (lf 698140415144149006) (lf 16309199059) (lf 16309199059)) (node (lf 7986815033) (lf 9002749776382260445198) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 828752495148040224) (lf 10000343173)) (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 936857584546742342) (lf 8389369941) (lf 8389369941))) (node (node (lf 3154239495) (lf 3539285) (lf 7305739405685070168100) (lf 3154239495)) (node (lf 130304007577771) (lf 1008893184392282136) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 936838891574001700) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 117653516083224) (lf 9002947965552190685254) (lf 1237015)) (node (lf 7717953587) (lf 7084306414808068325404) (lf 7717953587) (lf 7717953587)) (node (lf 114912724082885) (lf 117661435084876) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 828739301008474124) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 999903581552459918) (lf 1008895937332641822) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9076653869361651925142) (lf 9297942726354516951070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916693) (lf 882790749048438804) (lf 14295916693) (lf 14295916693)) (node (lf 1139544861982818492) (lf 9076734911060837531662) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 882802288551657504) (lf 10134560903)) (node (lf 57728186064937) (lf 112163272900684) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362592303) (lf 918828887218683948) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 78074452639758) (lf 6510338135) (lf 6510338135))) (node (node (lf 2214715405) (lf 3473761) (lf 8560081975002093977638) (lf 2214715405)) (node (lf 1433647) (lf 900815587817930776) (lf 1433647) (lf 1433647)) (node (lf 1035937878814244998) (lf 123157382692916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 936845488643768368) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532423) (lf 878296495806578716) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987297813) (lf 7527082315773431414812) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 85221681725454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415253) (lf 8707800028486463782924) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6509830173) (lf 783720904101576748) (lf 6509830173) (lf 6509830173)) (node (lf 35737953542169) (lf 9298059819944828796958) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104419007622332438) (lf 90170355646496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 6493992585651732906004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109962438189190) (lf 3522881) (lf 1062957271447273504) (lf 109962438189190)) (node (lf 101716705222793) (lf 138551552344142) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362575921) (lf 98967723868206) (lf 4362575921) (lf 4362575921)) (node (lf 15101305041) (lf 891794099207192596) (lf 15101305041) (lf 15101305041))) (node (node (lf 1543675923) (lf 3539315) (lf 9002893910262034235440) (lf 1543675923)) (node (lf 131403384971431) (lf 12214255640) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490512009) (lf 109964048269376) (lf 13490512009) (lf 13490512009)) (node (lf 1049465172316979368) (lf 1107993269600436292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 237595) (lf 954848888547205148) (lf 237595) (lf 237595)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 698136016963354636) (lf 5436465229) (lf 5436465229)) (node (lf 1103514964915290292) (lf 891790796242812942) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078338053) (lf 918841538044854318) (lf 29140078338053) (lf 29140078338053)) (node (lf 105565532897460) (lf 8264916056523206393896) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101255881) (lf 135250333057056) (lf 15101255881) (lf 15101255881)) (node (lf 3375385) (lf 9076861015148939018260) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 7231952421693516349462) (lf 1597579)) (node (lf 30239724216359) (lf 963877534855512118) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466539) (lf 8265060171711282511912) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 891809493645049904) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835717) (lf 3457357) (lf 7231871364596804927524) (lf 112711552835717)) (node (lf 26941055082509) (lf 918820090991050776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 107761266884640) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 98960543219736) (lf 9076734934150581715000) (lf 99516339626131)) (node (lf 11215908654132681343016) (lf 1135030259721961496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535388921925) (lf 963880277192065096) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788191944845393964) (lf 6051171644292049518604) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 8117414155484147122316) (lf 864780749256523806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015777091751) (lf 8264898036627138740254) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 738668412469018638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 860217) (lf 9002758783581515202574) (lf 860217) (lf 860217)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 1044925280483049504) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1044949473161969744) (lf 8389369885) (lf 8389369885))) (node (node (lf 25840603750411) (lf 3473751) (lf 8560172045895129923620) (lf 25840603750411)) (node (lf 130304007577765) (lf 864783491727163416) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 7822320306140008218676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1098968478159634468) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 1335320) (lf 9076861042636729712710) (lf 47830836387863)) (node (lf 16308936883) (lf 6420241642551826022428) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 14362001486) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 1044912086343483404) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 35736342749213) (lf 13087522846) (lf 35736342749213) (lf 35736342749213)) (node (lf 1515577) (lf 98966650126366) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 1071941933398343700) (lf 16443416773) (lf 16443416773)) (node (lf 16510599358) (lf 8559964871516177481748) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 1062946276330831904) (lf 11208351879)) (node (lf 101716705222823) (lf 13690830915) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228243487) (lf 112161729380396) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 828740405889007630) (lf 6376054815) (lf 6376054815))) (node (node (lf 5436088335) (lf 3309923) (lf 8560226090190170095654) (lf 5436088335)) (node (lf 61026049777679) (lf 819754091852234776) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 105565330604086) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 882806691161735224) (lf 16577847527) (lf 16577847527))) (node (node (lf 963870386419851410) (lf 810733699330375708) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93091568007182266614972436) (lf 9297969746852769595420) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 61028331806791) (lf 90170356465700) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852433461) (lf 666610812324053006) (lf 7852433461) (lf 7852433461))) (node (node (lf 53330676293657) (lf 900814494413422636) (lf 53330676293657) (lf 53330676293657)) (node (lf 3825639449) (lf 963857187447881758) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 96765278027808) (lf 16577650899) (lf 16577650899)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 3293509) (lf 1071965570347876384) (lf 9597722763)) (node (lf 6789194545579406164104) (lf 1135023667417153620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4362477601) (lf 100067235512366) (lf 4362477601) (lf 4362477601)) (node (lf 1892581) (lf 1098959682066612244) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3449251) (lf 9002902917461288992816) (lf 14161191059)) (node (lf 131403384938639) (lf 963875879145439256) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 9298077853035035983936) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1098987169857306694) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302683) (lf 1008895937198424092) (lf 1302683) (lf 1302683)) (node (lf 9002857885867424759972) (lf 8265060165114212745244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 738675560435449868) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 1071934784021987342) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414891845003001860) (lf 11678277678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516157) (lf 8264925063722461151272) (lf 516157) (lf 516157)) (node (lf 15034138824) (lf 882795697320525860) (lf 15034138824) (lf 15034138824)) (node (lf 3490073) (lf 882787994900365334) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 6125057705276382412822) (lf 1106053)) (node (lf 99517145063557) (lf 918833290969448500) (lf 99517145063557) (lf 99517145063557)) (node (lf 516139) (lf 98967321215016) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 1044925283906158628) (lf 1007709) (lf 1007709))) (node (node (lf 13624500363) (lf 3260743) (lf 1071971067906097184) (lf 13624500363)) (node (lf 8560118009301034107016) (lf 15033983072) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 869299194305118384) (lf 9298023799943902789678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 828744803935518742) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3506557) (lf 9076734929752535203888) (lf 1220629)) (node (lf 8781505959783715651726) (lf 109956397858840) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399305) (lf 116561118134336) (lf 14027399305) (lf 14027399305)) (node (lf 16040943787) (lf 1098992667415445584) (lf 16040943787) (lf 16040943787))) (node (node (lf 85835946946058649289785356) (lf 1134996726765027356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1499191) (lf 1134992876326469660) (lf 1499191) (lf 1499191)) (node (lf 14027423944) (lf 891797947766325260) (lf 14027423944) (lf 14027423944)) (node (lf 135805189939383) (lf 6789140487533087719438) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 9076689879462610255894) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 1135007169977540662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 9298113868637915480104) (lf 4362575925) (lf 4362575925)) (node (lf 999920077649821850) (lf 882806692436803640) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 918828892453707914) (lf 3457359) (lf 7231916400593078714404) (lf 918828892453707914)) (node (lf 90673421238059478307651620) (lf 756691601501437976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681079912863791333380) (lf 9298167915131978907694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 134149546344480) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 107215269134360) (lf 8707800059272789360708) (lf 117110136283269)) (node (lf 864788446912544936) (lf 7084261378811794538524) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 59928820162573) (lf 9298122893429356281928) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 7231790286609372577804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86441664369572614550798358) (lf 918821190502998046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879364) (lf 891797947900542990) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3178801) (lf 828753594659684384) (lf 1105927)) (node (lf 57727112241189) (lf 109956397858883) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091061) (lf 7822284272944942678060) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 76974941011980) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911367) (lf 3440987) (lf 8781587017975575740452) (lf 96217938911367)) (node (lf 130303739076749) (lf 864785690750451736) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 112162266251316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 936839991085629478) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 138551552344088) (lf 9076861048134287851600) (lf 47832447049751)) (node (lf 31339638579237) (lf 94568469331996) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 123159530176596) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 7674584201973245181964) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362346527) (lf 878297596123529256) (lf 4362346527) (lf 4362346527)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 792718756635082774) (lf 1761367) (lf 1761367)) (node (lf 794689) (lf 882786895388737556) (lf 794689) (lf 794689)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 936849882931986464) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 116561319460942) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819292335) (lf 116559775957036) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 675621317093015572) (lf 1827031) (lf 1827031))) (node (node (lf 5436219425) (lf 3244397) (lf 7305739412282139934768) (lf 5436219425)) (node (lf 91277957943850287122137102) (lf 954862082686615576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512069) (lf 1008906378532208694) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1071957875511640120) (lf 15503777959) (lf 15503777959))) (node (node (lf 31338296188951) (lf 918823944650850332) (lf 31338296188951) (lf 31338296188951)) (node (lf 99517816152213) (lf 7822284264148849655836) (lf 99517816152213) (lf 99517816152213)) (node (lf 100948774286038799349235726) (lf 108862054137926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461525) (lf 6493929531958414721038) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417827) (lf 954857684640227372) (lf 417827) (lf 417827)) (node (lf 94298575369917379513745432) (lf 9298113863140357341214) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14430036119) (lf 108862053597216) (lf 14430036119) (lf 14430036119)) (node (lf 3522833) (lf 8560117993903508357140) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 7305649325995941199894) (lf 1597573)) (node (lf 125906229436549) (lf 12080144436) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564861) (lf 100066832859176) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 882796796832153638) (lf 680011) (lf 680011))) (node (node (lf 5167620109) (lf 3408201) (lf 1108013059601661984) (lf 5167620109)) (node (lf 11611234443) (lf 16913031292) (lf 11611234443) (lf 11611234443)) (node (lf 106115490054320) (lf 8265060175009817395246) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 1062931984559210518) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 85766403489816) (lf 7674728341350577111096) (lf 46731190542357)) (node (lf 35737416622125) (lf 1135017065582231576) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302231115) (lf 9298122889031309770816) (lf 5302231115) (lf 5302231115)) (node (lf 59930564993069) (lf 1108013060809736296) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 85837127663780156267462668) (lf 774708756708950046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 1071941932861472780) (lf 5839167571) (lf 5839167571)) (node (lf 7986913337) (lf 8560027918612425900046) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 9076897045045469675542) (lf 4630683653)) (node (lf 100616656707719) (lf 105558351306816) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1062957274601717828) (lf 8389402717) (lf 8389402717))) (node (node (lf 2080497675) (lf 3391829) (lf 9002803831672416895012) (lf 2080497675)) (node (lf 90673421238059478307602444) (lf 900806791724777496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713432342661) (lf 100067638165556) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 828752500516913188) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087049461892) (lf 13086867480) (lf 9076843027138708570180) (lf 954862087049461892)) (node (lf 105564995944616) (lf 86871887822876) (lf 105564995944616) (lf 105564995944616)) (node (lf 100344827885064449117683724) (lf 8265096220299510841420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 738667307118886924) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 855771350710796430) (lf 954849988058832926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 135801968320663) (lf 7895990176750040891422) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509764628) (lf 1071941932995690510) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104597409980) (lf 8707800029585975410702) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 1098969576328445984) (lf 4764917767)) (node (lf 31339370061861) (lf 13423370312) (lf 31339370061861) (lf 31339370061861)) (node (lf 9298023808193998979228) (lf 7527172396562072010796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832738461) (lf 936825697434468364) (lf 14832738461) (lf 14832738461))) (node (node (lf 95668115988618) (lf 3375457) (lf 9076861023945032040484) (lf 95668115988618)) (node (lf 8707709976289488486540) (lf 11543085080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127007083520135) (lf 116560312827956) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 828759097586679856) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985488019) (lf 756694358065217564) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 138553498501216) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880243) (lf 9002803818478277361676) (lf 16577880243) (lf 16577880243))) (node (node (lf 35736342732825) (lf 1008913530189774888) (lf 35736342732825) (lf 35736342732825)) (node (lf 3825655849) (lf 9298023791147809767454) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248672326) (lf 1044920335768289302) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 1062930883167911956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109960357789828) (lf 3408193) (lf 1107986671322202144) (lf 109960357789828)) (node (lf 101716168319113) (lf 639043) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564847) (lf 138550008840236) (lf 1564847) (lf 1564847)) (node (lf 6510321745) (lf 792714907404861460) (lf 6510321745) (lf 6510321745))) (node (node (lf 1225023082331373582) (lf 3285391) (lf 9002839867066505691184) (lf 1225023082331373582)) (node (lf 131403519221927) (lf 864791188308672536) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 123157516910646) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1044942874817134660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1261038684137005078) (lf 85767142006812) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 103916265447573) (lf 7527172387765978988572) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644899552838074382) (lf 130852286693486) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135041812513980628) (lf 792711602964267022) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 106115288703145) (lf 6420241649148895789096) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 130852286480416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 8707800032884510294036) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 7231916392896497319958) (lf 1597575)) (node (lf 8412526037914533249156) (lf 864791194952532022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564851) (lf 105564391079976) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1071947981182058534) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093899) (lf 3375437) (lf 1108019656671526944) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 810733698323546136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 1008901980485697582) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 91268592222240) (lf 1990819) (lf 1990819))) (node (node (lf 83417800140907063963435012) (lf 92369915805720) (lf 8560226100085774745656) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 14227767320) (lf 3288703017) (lf 3288703017)) (node (lf 13758980235) (lf 7822338331533634011208) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 1099009160089862254) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 990878240020267148) (lf 810737553727979550) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107957927) (lf 6420223629252828135454) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 85221680873486) (lf 14295916691) (lf 14295916691)) (node (lf 958569) (lf 9076536752677232869390) (lf 958569) (lf 958569)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 882795691481792544) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8389107757) (lf 7084360466799689891884) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1044943975603830854) (lf 6241820701) (lf 6241820701))) (node (node (lf 3154370575) (lf 3359063) (lf 7674674287159932289060) (lf 3154370575)) (node (lf 95119232770189) (lf 10603446296) (lf 95119232770189) (lf 95119232770189)) (node (lf 7822338331541218279556) (lf 105565196386356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1044925282631090212) (lf 15906676933) (lf 15906676933))) (node (node (lf 17044108140563) (lf 123156241842200) (lf 9076734941847163109446) (lf 17044108140563)) (node (lf 92487031301390908245950482) (lf 7822176177757792567324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413527748780) (lf 882782497342226444) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 8191210140077751713934) (lf 1008893184392585246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 891797948303196180) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577847519) (lf 9076842997451894620174) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 891809487940616224) (lf 11208302727)) (node (lf 10920940896786848227364) (lf 954875276826345539) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 4362592287) (lf 7822338316140471222316) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 738668413341433870) (lf 6510338127) (lf 6510338127))) (node (node (lf 3288457229) (lf 3514795) (lf 9002803832771928522790) (lf 3288457229)) (node (lf 26941189316623) (lf 95662746484760) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 138550545711156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1044931879700856880) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782210711) (lf 783715955829489692) (lf 118209782210711) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 7822230220953321111580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 85222084378644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64329148440629) (lf 9076842996352382992396) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 53330676293661) (lf 878297596391964716) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543157) (lf 7896125284738862252062) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248573974) (lf 91269867290656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 7674584206371291693076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109962438189188) (lf 3547567) (lf 1107993268392067104) (lf 109962438189188)) (node (lf 128105521225897) (lf 963886874261880899) (lf 128105521225897) (lf 128105521225897)) (node (lf 35737953509409) (lf 7084369475098456277038) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095056) (lf 1044916486538067988) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 9076680886557006659632) (lf 82814444134824463330082835)) (node (lf 131403384971407) (lf 900825483422728216) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 7822338327135587500096) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 936857583271673926) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 253979) (lf 954870333855924252) (lf 253979) (lf 253979)) (node (lf 134702591025301) (lf 918820091125661724) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412361) (lf 698139315498287116) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041811574325428) (lf 936826793187606542) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 55528894341157) (lf 95668451000366) (lf 55528894341157) (lf 55528894341157)) (node (lf 101717040857256) (lf 94569274638376) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101239497) (lf 135248185573408) (lf 15101239497) (lf 15101239497)) (node (lf 3408153) (lf 9076897043945958047764) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 7305739397988488773654) (lf 1335443)) (node (lf 56628540203047) (lf 1008913531129298998) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466523) (lf 112161460944936) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 936845489918836784) (lf 1826971) (lf 1826971))) (node (node (lf 112711552966797) (lf 3490125) (lf 7305658340891777351716) (lf 112711552966797)) (node (lf 59926672416805) (lf 954848888546885656) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 108860778528800) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 100066497314840) (lf 9076843020541638803512) (lf 117108525670547)) (node (lf 97318524526761) (lf 16912449560) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535388921869) (lf 13422411848) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429788191944442740780) (lf 6493893502061884063756) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1302559) (lf 864777994370547742) (lf 1302559) (lf 1302559)) (node (lf 105015777091735) (lf 92369580261406) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 1693418338862825528) (lf 6789194530728616263694) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 1062939679260966944) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559197) (lf 98967589650476) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 1071971070926241872) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794827) (lf 3490135) (lf 7674737337554715590692) (lf 43432789794827)) (node (lf 103915728511117) (lf 900812289282998296) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1107975677414391844) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 548888) (lf 9076897071433748742214) (lf 47832447000599)) (node (lf 12282388627) (lf 7527046286976412385308) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 15033172046) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 1062926485121400844) (lf 16040943791) (lf 16040943791))) (node (node (lf 53328528793629) (lf 1134993975838007326) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737953558581) (lf 9297969747952281223198) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295802005) (lf 1098963531162615828) (lf 14295802005) (lf 14295802005)) (node (lf 15973728446) (lf 738671705165398036) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 1098975073886666784) (lf 13355835527)) (node (lf 97318121824393) (lf 13691805772) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575607) (lf 9298077842039919706156) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 936826796946096142) (lf 6375989279) (lf 6375989279))) (node (node (lf 5436219407) (lf 3178857) (lf 8781587019075087368230) (lf 5436219407)) (node (lf 91276186993368266130636814) (lf 864790088797028376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 900819986267308086) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 891813890416492600) (lf 16040911047) (lf 16040911047))) (node (node (lf 963870385950048390) (lf 864780749122306076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93091568025198314593222676) (lf 8264961085922410414108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523106831) (lf 91269868093478) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329169461) (lf 6051198666989325418510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092321) (lf 918828892922937388) (lf 6510092321) (lf 6510092321)) (node (lf 35737953443865) (lf 1008893184392675358) (lf 35737953443865) (lf 35737953443865)) (node (lf 14430134423) (lf 101165472088096) (lf 14430134423) (lf 14430134423)) (node (lf 3375377) (lf 7305703368091958116372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11476770955) (lf 3342661) (lf 1098987168514752544) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 14362001475) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96716463925156082222497824) (lf 7527136368864564609070) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925349) (lf 1107966881321369620) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3187075) (lf 9076689893756261417008) (lf 12013723795)) (node (lf 131404458745999) (lf 1008911876090232856) (lf 131404458745999) (lf 131404458745999)) (node (lf 15638012101) (lf 1008911876090347584) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 1107994369112064070) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 1008913529384468508) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424759956) (lf 112160655638556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 747682759690207244) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 1098956382188863502) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044026257412) (lf 13087653934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499763) (lf 95668786282536) (lf 499763) (lf 499763)) (node (lf 15034122440) (lf 891802896575283236) (lf 15034122440) (lf 15034122440)) (node (lf 3522841) (lf 891795194289324054) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p33788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2e1ec83c107a62bba964c3e507c22b7a3bbc0f902511dce3bb86810ee51cde00c809722e91cd639b867f0e694b1e2838676a58b160c320855a907723c441d52c38eb61d7468452c1832e03e48ba52bf962a15d458952bd85160b9295dc6bf04314ae61d783a704fd4ade03e80a0a56b1d1c3b841b5882a103c33281b4a5670e841cd8422a55f4abc958cb01038e2ada957c1c103b22f32956c46707614aae07c815a9e97226448188a49e43118c2444b7d81222df20fdc1e300520a8c0fd4f1f9e3e3d2c79080e11f414aa603e80cca54f01f405252a588c6122a8c5c17d2316189a951d2a31636072455b52a38382076c5f5423f8dca08fa914d229039a2a940dd8ab68a67118429952a1819a0a3c03e82d0a53f0c9494ec43d253711942455299a446497294bc41308324a56192848a90b723f442d5293a5262ad40ef81c915592ad69498ab5038e2bfa949c1c103b607645e5529185960b4c14780a2833705ec0cd5221a4424a3e0ef81db03aa2a62946d28d03b2071c0e98a90a51b4a3454c81bb15594a360e081cd164d3d2e06d80d51e954a2e03e80a2a51306040bd80a2a50f16543a8528580fa032a78fc0dd01c6039c78f528383da0a3c0115281a2ba04a293fc461090949f616a8742a4f7005434c52798da649de24984c6a4eb124c02884c8a4e7014477e52718672108a937c1eb0dc21a62936c1010bbe1672935c4150c4d49a613186e100ae08ea424c8f71091499e376822524cb45a446f484791fe211a931c0130032032a930c28d060122c647e88b0a4bf12642808039097549765c881bb17d523ee36a86f283ff078c8dc81fe8fab1f5447d525b8922129a793c02900623c9a92cc81b24af23fc440504ba4ae4964825824320794966128824b2061495e819905b048e411292ac61b0c4a154a929c1e303f549460e981cd1601493e6ac81631aad493636a86f0a4970d94211524989221a7c27184a6a48f1d0c14684228e931d243135245a48a039406b8f76a48b3c6c06f8f3aa4871dac3d8524188e206ca055c66b08e21efa053c0a7001202aa91fc57f039203b291ec6670f0a1ef291dc17708b604ec0d3523982ee117406181a8a46f1d9c3b08698836705f40d9523588ca198c3de86dd0882190c3d986ff026548ce33192308a670a3419083068a5f14bc3028532a46311943df522f8cba05dc0e0813d034a48b62e9922b917e2042914caa503822cba913c1db03aa2a92912cb91039a2c6a911c1db03aa07245485221a4422a8c0e98afea44307340ec8b6aa43f19343d941338f621ecc3a386b50d3104b6096800b0265123e0f480370d7a0dd41378216891b123c207848c80ef01dc0038074a43b010c25b47cf800a1f3c3e6521b8e0a146290cc0810a72029226cc06309b1469619091a48ff323f43fc44d9893617b437184d8a42f11bc3e0521583d60e8c132823ca4271a840fd51f5893647d2908c46b0f75483e2e085f8a41b07ac36d82610475482e3a383a70f1148261a08422a40f191c2ab520581f2057a8fdc49b23f5480e24c81e9008a008a475c8ff11d536be6d78626a4031afc02284b890fb233443e481d920220728ffc7470f1147f61df8ab8a3f7179c27684d2a3f313bc8fbc6d923d547d62f384ed09ad47ce07d8422904b17943c447d38fa620928f8c08f01222d1a8f7c085019547b624d84d2a3d7126c26a51e98dce0c0a8eec49b23b9479e1018022901b196432f8c608247048c40651e58ace478e3eb8812a3c308fc37091df8dca1f028eec6e709a9476e372823ca3b307ac11f48098c8a2022451c8a302472424467411f8246047c01151d78e9e1e228eac28d060d474e37191d1893613628e7c49b0dce13628dfc17b237d473621f848aa39719042c18552a393110424551bd82f646f28e3c90911451fb647787ec91cf23dc47351c58c8619145c051c38e8e1dba42ac6410aa51f6e3ed8854a383240443d48b7921222da453c80311a11f5e3eb88a6906f240c41b48bf8faa22ea42fc8bf11ae217a8d7c17b235d46fe32791bd887e066a8ddc323090d46e643e88cd104546de21e919ca2af193c8ab51b590a223f440251af8ca246ba8d9c87b120223828d8c17d0302032a8d7c44d033546b637f8730920b214447e8904a35714dc31351a9851a0c0a37dc6d70de11be637c867d0df5469e3ec8906a34b10f424251a3883a0c2a8d0c09b0335467e0f681ef0845467614682cea3370c64628519988961cb43da519780b6032a8b8c45322e1465605691938fae1f94076519190de200e4818802a31f0fd4829518d8402110c164518b820206ca427c903109d462624e849f0c4d461e199835aa30b1d1c3b951838b1e16aa8c0c58f0ba545fe04e820b05a145f619c917b851a110c211517982ea18f40c547dd8fba22dc2e9517783b2074c54d51758336065c222812e98f311542298c78a2e70b942058390a2e30ccc1c8516f8d5e1bc28b6c6bb097545ae40d916991fe209a068c0b71edd033e067801101a121d63ed8874908723c4421483f921220fa8b3c0f9004545960be81b4a2c7014c065516190da457e484880c902b235c40a515d87de456e21d8484a2b3110c16548d98cf6237c47f88d8a2af05ec04f88098892066a3ecc7d9101145560ba808d031a454e07691519006240c3f0419982f606628a7c5150aa1) (ReplayFast.packedGroup 6 0x137c03980392175052e75a937104c6015c99590cb03d63f5c03a90bf0d8e380c3c690c925e242ec2f1901101ea17340a592df070e08dc1fb83f908760d94230842320760bcc9af45e39d6a098c02b932b03d60e8c11b823d0dc222ec2f1921691773ad443dc15f001601b22d1c6dd0dfe1a62254c02f092620a4418890110d621ec44584a88b4300bc24988e111be240447f887b110212a625384a90992131c2d185a10cb6143c30988bb0ba54e1e0369385801203328edc1eb075e476a9c1d2f90dd94e060f583a50dca08e239bc64f0e6d4cae0f5932aa5b31b8c96c537fa5e6431a9bec8d1115f240c4575191a32211fa3a4c7490c4e04042ce537b80ca473a9bcc1e505ba08929bbc4910951089e0f28226a69f0794364934ea6eb17a4981533d8e064cf29b9c44708454c4e0f2936905ba4c4a979c0750dba4bca11fc06103d60ebc11f537180ea1e7485b52f783ca4bda9b7c5bf0bf522ee45d88fd118d4dae3c690c8a6cb017c8e853378d3e1b0c376532f8876122a995c6e526554c8e3ca90caa63f1e7403a53198f2201d2979d1ff26114b862da8626a187017c94245ed8936018c2f684d695cf013497044d58db2022e24d84d480eb022c86186d900ea136c24d8eb509ab016426a408b95ce022c8554ae79d6a01d426d90c3023309e437c408b81163ad4029811891cb2404472408b95ce022a476c8f711d92b9e9b790c28e370a8435185290e35022e85f90b700ea136c861808b1d6a09e499b86d715cd431601a80729e8f16f42fd4ad58d624c62518c4db0de1022e04590b700ea136c99185e910c717ec2fe863f0fd7198c33b408b95aa428402890b7215609248088eb50da601d426d808b2196173497083e7a6c23f5a08ccf8d01b640ea045c07509b62b548508051216e42ac124901126c6209c47f886307163ad49b08fd702ca022c85d92f121920d4c1f3408ba02242dc56a8eb500ea136c85090ab00a209249b193611fae059407a86d325c2171c41489010fd61f340f28493146200bc01980051e8e17ec2cf808b023128c603a90c30dae2b548508051216e42ac124901126c620a448087eb0f9a1b4c0f284931fae0594970802f01ea171c260800500f228c49b2936a9463404407a90b702ca42ac2cf811b06a643243a3878908d60ec423c81ef08220cfc2438a3100452b9e973931e95ab2b5499b90c30db607ac1d7823d04ce3ad256ad01121861b6c85b807509b63ad4133932f0dee4b9c85d86ad21924314039803500663f5c1c08f4725e60d4c294816515ce2b545715337a66e432a98cc5bf26312196484886508192b56323855a80eb01d48618ad526df4b7475a533ba676497c85d536d85d6108a9aac6870de5221e0f28387268a0fa411482d5064d045e24984c9110e23bc3f9888312021fac07a814b029a06ec1c38117068a0fda99fc6d70f121a0437952f38d621abc99f90ba95ab3ad402b805300aa404485b850b25e6428485b901107163e34578807704f242ac16b935515a94dae86483530b4a046a9b4c6cb0ac649da9b3c68f0e854d9635787470eea1dbc3c48339088e0dea9b1c38b26414d8601a806e80eb3ad4861807504f242ac9b0850b00dd07860c181e0a6c300cc7a380e1207501d62858074a6bf06847c6535d9fae4d6e0b1903a8977126425d53598c96065a9abc67f0e854d569568467083a0c02423c847104d4d4e2098300a6a3117c1d8841109094cbe36d82670a064cba9a7c38b044d152e24c803f0a954cee2df85c1267642ea9a6c5e9074e05729a5c3770b821dd29a4c365268f0ba4211436f86de0d8c211471b8dfa1c6a9a2c39b07420aca906c2ed24194d0e345868d00454d0616a80cca5db124c1c792ed26424bf697e88888a97153425c453d8a9614f4313533f8b4a432299ec2e9056a020c14b533b8d4e432299cc74b08450eb613086f287530ea41d68422a66f1e4c85b53358c3a19da46dc90111b619ea999c6d70de54cc60f5823ca65f1ac437b532d8dfe1cca995c3a504794ca637f8742a64f0a64399531989324c62992c803101d4c7614a842287cf4c741f3531980864c62991c79321954c860f286d3044d485636d9214a63f1e64864531d88ee40ea98dc149000a067c03c80bf01a63e3298cc4ff09754c5e24981e50da6089c26483870b8e1e2298ac2d501a54c4e44492fd04494c4613a8076a61f237c376530d88e219ac0d942bf8b7e04aa159c2bf0566108a985d1c111054c263cb90c8a60f001c00993058b820ddc09753038f22432a980c5b90b82066297fc7890dba48ca97ec8cd105d4bee33b861d0aa1177e2f185df0c4d4be692b88dea5ef0b6411251dd80ca477297ac7470d761a6296fc491009e137c2e692ed25be0532979c16720754bc635d85bd24bd45b624c916ca5df0e3c971414b892613240a592dfa5be221a976c6cf0b9a1322975c05500e50ee6371805909ad0ede1db841707714ba601992a6a5cf1abc37b52e383ca4b8a972c00702b54b8e364804d044d134624d84d0a5c3079407a81650716089c0a6882d25bf23bc3f952dd84f64b6e2858076870b017c26a4127840e049c1c0c38508220e0296cc5e509a14b5e27d86b10de14b5630a92d388d61ef20b0c03300da0044052415d82c2004c0ae52d19d463a6c1298e94a59f39a475383551d294b360f4803d0421)) (q (ReplayFast.packedGroup 6 0x23760f591e0817f126405f414d8066053246bc0530299129e03084a6875b1ab41d648cd89324bd2465c05125d923260289362918f078c90948c5a46a48ca0c5c1750315068e0bb81a2835305dc0d4489f8c9e46823d5c7a10f5507e60f181f883fb078c0fe418d82ea06320c7c175031d061e0ba8186831305d40c444a589221292255c491095521de1df9170835705dc0d541a782ee069a0d2c177034908860f282208993124c264422583ca0892111c1e50445132e24984ca90c321dc430481790ee205a405c87710151ffe43b87fe8fcf21dc3f3486b91ae227a3fec8d70ff91f2e43587ca8fa323343e84889919a222244ec8f11139224e4788892906723c441947e591e21f92448c8fd1121214647e88509097240c42547e992061fa244cc9031131230e48488c2909b242442640f7921203da42bc90910ad22ae47b88aa903323dc40c400591fe00123a2c8f50e89230e47987448cf7237433d46139196184a434c8c70c25219e4648612909b230c309484b918a184a206c86908191fa6433840c866f212c19b47cb909a0cda07bc7e901ed00163e580048fa31f4400251858da601442af9276a2fb05ec9ac51638dbe1342865c04b26d1432602893208773126c1dc438589360e12863c1e9257507ee35281faa17f127c93650bb80a249e2793c02d1e4d42de24e921aa157197c91c50a18932487281dc4612349404603191fa9faf018c8fa480982f620227c6c641238904160bf8104852f07b414b423b83d608ea11cc1eb0471146624e8518832b05ec0ca419782f6065a0cec17b033908660f48218842f07a410b421383d2084a10ac1e9042908de0f58236896f126425b44bd893212f226bc49b09ad0d0e0f783428b3b127c2ce421183d208420d8c17d036106de0be81b6835f05f40d744b9893212e225ac49909693ad603091da8bdb1b8c2f64e0580c24852701c1ed26792aae02e920c920311ac91e48ef89324802416c64d23311fce02580511f0502fe2a284b880eb01d485f80bf00a2240485044d387ee10ec1fc40759d6a01d41f3c055093613d42f384d285a7015c0f5825f05da08ea166c2cd08260b4a03ac7f31d6a01d402b9011009e0f9c85f47f39d6a01d402b80bf07cf1b9c27a91ea871f13ac8f54075a022428403a8aaa829b09d403640759d6a013405f805909ea01d49ad83e680eb3ad402680bf0296432c1c784f500ea4c44855824b25c620b447787f31c06053407980f51fae00d4982936a9c073ad427a80590936171c2694aaba022428485b8075009a02fc75a814b26452206125888091c713d4418c05904531b7c8f5414b89ea126c2f283b8817f3ad403a90bf02964c7c85b80bf00ea08a485593031d6a09d42f483a7269a0fe433592f3246108a603a822926051f3637f872e84531f3498f90b7017e01d485f86c71d6a131c2f483a72142092c440937e817f02fc808822926b91fbe9859276845308a4855931f216e4c6486580750f2e1fbc2e090c88fdf3ad413a80750f2e43243a3837726960fec8c2812d0d6a120c32887b284533ad485f80750296404448090a1045242fc03a824b017e1b1c24988e310d620c4990813f0fdd240675a8075263e42dc26393028a971adc2a542fb865a45ec19742f588ce45f211ec26300ae07ac93486e105ea0bec11e44a781f2129a45dc345025d1f3675a80750d3a1a7c86492f12175131e02b8263265502fe05f8075263e42dc98c90cb098e4c222f1c86b1061131e75a80350b820ddc3a39305025a46149a58021003e1134328867d0cfe04ca254c24d269d129e1d7815e847b08f41d0c39708450dc60158091094d08a675a80750d361a7c99d40bfa17e3ad403a80bf0297137c85d92f1261102fe9b8814b21423f5c03a90bf0952404498488bb1d6a01d436392f1217600bc2f1824b215602fc1c3838f219640ec1148117028e02ac55b42298dba47fc2e38116817f3ad497890bb005e03d40f280750d8e124c96f90cb15560e6c1d08371045220a4418882d120221ac47787cd11161fcc00284c7029201e40cf80bf22c63e321b8ceb505aa0dc486382dd1f1a3806029938686e301d475a92f1217603d496f90cb1c061b741b883fb090638021b8c07501ea4b7c86586dd1c060dc4700c4230e0e49f2555c74700ea1b1c1fc903b022e171c8ff92ff0dba2bcc05581c91555178e75a92f1217600bc45d80f500ea1b1c97690cb0bc640ec08b83870b8e051c8ff8aa70dba02aa2f1ceb500ea4bc42f190ba917701d475a824104ea42ac45d930891c701d436388e30dd922ee97690cb01ea01d436384931d6a4bc43a390bb0d3e00bc45d83871102431c36e87890b8e1fba440c1e5110122ee03a85e38d3e1b1c2f186ec89533f5c25480751c0201d49ba88ba9c030e9c98148bb9d6a21ee02a887a895304d40f280750d8e3ad41208275215612a4864869d0f1a432c1d385e925e6431c440c2d924cd209e93286ec89533ad412080750d8e124c97890bb0d3e12a43f7d383099112a675a8275215609040f280750d8e171c2549321044a0e1c3bd82d926fe432a254ceb525e242ec03a869f0d8e381470087910951178e0f280750d8e124c75a88e111be240447f87cd0fde209c4408005029208a426380bd05aa4c6c0298f8c85e700e428092ea82973ad49b8826300ae42fc03a814b09b6) (ReplayFast.packedGroup 6 0x495c93b804f1eca3ad40af87951f2d03ce263806900ea097c079479587461e547c34aaf8e0601fa206c83b081922ae19c837a8fe71b9411d46cf852a1a62263c0690f1a01d484e87f32632142c2af804b09b6131c82186cf24ee220c8e0826300ae40f428090371616240c7974887834217345ee47f38f1a4c6428590350f3a40f22e1c5c309791606383807f80fe0a5a034c07500d203cc0349358822f1b54805406991563e0c034878d09b601d428584f50a023e3c9ae8f8b1f121fcc8e28903155e16048d2879d1f0e48f43ce8f87155e240c02a8f65002200cc7b58d9b1ebe058c01781172492173443c8f9722d21b743cb8f9523fe4d14443816101420fec7c8c64f269d160634f858121752abe28d852302c20b047c848ab8f1a142c5574581910a22ac44191c1094a16042cf8ff98cda17e2557c06900ea404c84e909b00ea2abc3c6850109b601d48c2888b0bc6220c025849301ba471481b8ff9201e00cc48184a9002640d498287972081403e8e093131f7e00bc924851b0a46403a84fc523249142763c6807509ea4cf2809c06900ea0154809509b81ba40c2809c9032389403e81f82c102c1403616a8328a0171ab4379500788d6108a7ecc2f507f1367632187ac9b330e640af4b07809a12a2481c03300d923f6230848891971b7c8e840698f1a142c03440f392063daa034c07501e601a47c780df21591686024920c80d303cc3c6824109b601a45838f831f0a013436484f51f16232c7cb85011f121a7c934888111be3e4c8b492570dba23f43a392ba80d31e34034824109b613d45838d9d1b323d947c18f8b0d921fcc2808f890d3e49a446f916924ae432426483870ef648142d08f5e960f01d43c680f309ea2c1c06f9098960f01d426d86c90482037c85491850a02495c90090a6960b499493640f38f1a090426d807504ea03cc5828f8f214642e458384f521812c1e2af9322960b09d4582878d00ea2c1c13a879d21352c1e13a824109b61b24280879d216613d491c90b481e709d40798f8f160b1e747c340f384821e3426d807501e6404c80386c9160a403c8c2925711be1404934900c960b09d403491d3201503ce13a878d00d2090426d8075160a2c1c84e90c1214642f4249855f009646140f2935d243a220c44583870bc6057c11280f301f23f6401780b10f9d4276120807525be427c84e855f00961b1c90a9276a5bf090403a935d0f3a42d48599239a30a485692b920191be49a27a3c47119bf19ac8b24b078a021e32582c4f50f192abe06e903c8fdf19042a8478da5be1e3458287ef1eca01dc131825f1f0a3e1c7b5816724011fbe582936900ee01d496f878d160a1fbc02b890904c6097c58390a9155e42d2585c02b24292abe81c81a102ce11dc557933b15ed1fbe02b8909161601cc01c80330fdd2c2e12f80df20112c163c692df160a48e466f807704f63e0c7b28f8707163e147b5816708ee2bc49a88af6960f01d42af8b0b160d3476353937699bf04645824b0b9a3a04fc09e8cdf25fa2f42582d2391f062c147c78f8504961b2496f8f65009a1e347b593031f162c2c0b18f5f26de3e2493488df22d2495c971813f09912c2e7b28f8f1f0a092c364804d161617f47a393171f122abc934814711be45a41134b05a4723e3c96f878d00ea2c1403b523da60e4aea582cf651f062c147c5827526b63e1a582c05907723e5c3ca8f8704ea053486280731e3a3d7c01c8f6b1f12058c0c2852515364c2c582523980ee4d64981878d25be01d413a824126364cf42af80dd20624c8c81a521385ae08923c6c07524261e347c1805712124bcc91e8ae78072099c039478d80ee4b7c9098f6500ea1e3447f92f315aa3d7c9788f951f161b4c120827b1f0e0e040b2835315ce1304572478da47a3e3c91c83b925e23e5c3c68f94a6d3099c03b5363881e0eea909d21300ed4d7e35884b8a427484c13c9359a6b201d29aec6c90da6430237bc6d70ded4d6e369804f049a12a43cd91691f2a237c97892691f114d6606e80df20654d3e21f8198a67b037481c533b88c606ba991c38b24394c86133931f80ae01c298dc0dd1ff1484e03a930324264c6606e8074a2eb45d485c909b04964292985c64f032d405601586c7242a4c2c2644f2d84be015c8b847ef9e5a404c807900d0d8e157c025802b0fde4852805d01320161e5480a53178cca06c2989c04903ca3efc7978ff9004f03d4013807b0f9d4c262e1916ca60701648f648ff80b223fa97ec469035d37fe6ff8626a5eb149492d52f39f1613747c452ed800a21e296fc075246a00cc8e2d1c51ed6036479752c1a36649a2932d26524d13d1e7c78f4725771e5c7ca52798d8e49da936c04905ae1b2411252698d3e1bb2933c6df09ad48f67c784e11f1548e67c784e31f1148d602a806ea43b42ec90dd2fd219148562929248a333466485d5213a07a138481c520188ee4802906d1850da60b5c8cc5201891a2bda8fdc46923eb19948b251e18c8a11140cd51db8c8a065a8e2c0dd01c63c728d2c55f0aba3e4a8d0c6410ced466644585e3044945d68ba90ad0492428a8bac24d04aa42628b8c2ef22ab1b8411d49098dce135a481c0dd01ce3e1247fc6d909ad23f602893168e9346243a448f782f64b0247ac17b22e923ce21a915491031b24440437189220dc2478c6cb2625))) (q (q (ReplayFast.packedGroup 6 0x1b0c2ae90c0a1671aac92d92530a360a6495350938d6213ec05f502d80864c2205fc03f017d4046298889d10cd403e36692f69feb09c43598fb986e6085a7adc3511eb53e4e355925a84231b641084f5b8d5207f278ec6ab25e91fb627d86f48e171454385411b8fda046a78ac6cd0449206632187b289df141437c421189de0e120f0c6e7047506861588422800b001478a407986da0842002c1e1000a00cc0d0824100f2443428591490496439402b806c83c33e3c0d0c0050066068489e805909ea01ba0d0c0050066068489081e10d8e1b4c8a490e50a1609ec98f41e1834244840f092dd2291078600280330342448403c910d21660784008805700a643947dc926d105245a440e88df11c6451c283807704de433c40c84df2262151425b80a50b7e0a647fa802d118d206603c910d2166078402b90e500a63ee4413926c83c30014019806f2166001403c910d09b6141c28091472262238c7c988df21ca45a402885a1044a3ee416a92a8800b06848908079221a3d6c40c902d03c20904137827b04c6433c8a490e5053a00a4364804d118e206c8b492131f72014c78e84db09ea001489e4f1d83c209040d0912104c6439403c910d103240b4026827b22921b2413790cf1eb600a414e88c7103645a49098fb900a6089416a938500dd238e27086ec83c307848a388498a0e01da0f0c07903c2443240ccf5b00f2443440c8507109120667ad80770342448403c910d048209bc13d8263219e452487286a10d9242ec40d916924da3ee440c884981ca451a40cc5071e3a404489e44a989ba16820d0c1a1228e12a47dc807901be4432254c4a90a16014c40c882b806601ba40cc079221a06848a381e181ca3d6a0d0c1a10952142c2c541a1a17a4394254850b00f244343cc914d0d5e068416c900e834301e488684a90a1642f48728673077a12340d091f9227a014484984770cda0924471822510562064424831d01c2036c14c93611eb63ee47fa8033250a05a495b819f03c1403e80786f0834301e4886909308ee43941de805500a640b41db81b11f720e2c0d08bc0a17b12a428582670db642f2860d38324ed428e92d91b30dd94276029807d1ebd3e4e27185bb1eb600cc93488df24ae015c8519277009642747dc48e39f26452436186c72296238c89e4f938a161b047c990e504ce42f6973879922993e4e28586d31f2542ee014829d24a542e6017834f03f93c76028805500f244340378009004a00dc01990cf1eb60a749298f1d103542d6026838b044d42ce34f869d22624bc48a6509d9f0e427403650a38d8e015c2ae855f22963ee47c3878d213b0964867509b916221a2809c6bd042d403e36a914a8fe309cc01b80570fe13f5e40e8f8b91c21bb21c7c6e7071d2c1643f87d303f92bc602886d325ed08461618210904300dc16647f18db61acc0b0d3310476085c17a821481e71afc10b407980f23d6c410900f1f7101e603c90e504be015c01980710a0e03ca085c6bf042903ce4108b0480f303cc4108fb9009207945788ff50fe2140427a85070a1644c489e914722921244017869f230a220c8e0881d24922c2c9bb851b1eb600cc7c580a500f21f3c0858161048209ac0fe90ce9f170a6415d90cf048e231a42cc03704211fc603b9311224209e4254c79d229103ce4108fb900922bc47fa84db10b2451c98891211f1644c401780f3219e1aac122834f03fa206c8b4807704f2452436484a909be0894816913d05ba3f5c36f914a81e72bc47fa8f8b226200bc24884db262244844108fb90092079401b826b00e24bac02c902d212644f407a838b0342137c07991490fe21acc3e7821500f60aec7ad4f8b89b64c448908f8b02324522807c0d521253e4e26a913c90b3208442c8fb895e32bc489e805909ea4d82578c0351f2e43947c9936100ee4c4402a824104f209ac89083b7205a452486788c90d4220a440e8af109c2137c8a39131261216fc8a684b706a215140fe80291eb52bc61c58af102ce424a7cbc05704be01b27c9c50b2292141c8a388211f72012c36384db0abe49dc44585e31f26015481684a922424c1c3cb914c9f271404898850b2292141c8a388211f72012c36384db0abe49dc44191c116163d6c44585e3103a1a7c01a806d029a090413591212192433c1e2803103f92086410824100a601b47cb90e51f26208401b90cf048e142c8a44f979042090402982ed270d3e4e4108f8f848201da410cf8f10413e0e28d85869043014c41091310072140403848219f2601dc26d84f50a16141c89e9149228e1b1c7c147ed8fda20827cac0390a0601c27c9c05300da3e3e13c914904ea1e748904f8ba5e21e6c8a64f898c9e06627c3c0310d421bb447091c1103a496c929851b05324ba27c2c2f101993e0e01985bb1eb522ee018937703fa167c45d4b059f72451c42cc0dd2125156e3648b048aab21641c841458aaa18642ad40058da601440f2849322d2495c7af90c9099201e40a280049ecb1b4c02882d90aba46627afc6d300a23c768b48795a68208923c6c2fd22a916ee9608b0a898f1b1c47088df2382495c924857524ed05262dd92e081e703d40b2814880d301a402b84c701e6473c7c540f3898e01a402b878d09b601d4079806d001600e40198f891e3a03947c291711f2646943ca850b1f1d1e563658b0b10f2) (ReplayFast.packedGroup 6 0x206c369805122d2089416a80d313c6030c6d0499183d6383434686851386091c3f68e2092d737ec151817f0302277c29385291c3e386c24c80230d0a12e427e8d6092ab3604711841508420b3c312817f02f6186c0c081e92406008c2ac8e1b0a522784046896a89f705fc0c0899082e705cc20a8421059e25540bf818109f60a7c1508d7d03d2008c150818102fe0a7c6be92030c3618942ac8d7f0842106c8d883011aea279416b871513e927966bf8421082a106c30d83011aea0b5c3d98a00932308540f48683004513ee20a8421059e25540b984fb0c3618942ac91b11321277e0bf818113be278401149d793ae149c2918d8493af36242948e2a932310840bf841b030205f4180941d1322008c4f1898f13ae277a4c8c17d13ca27844c889d7818636942948d7492b32564128824b1bf1256670382431c2513ee0c0817f0932008c349868d083646c4a06874282e7105421082cf12aa05fc0c08d8d1c2a05cc01181e90d0a1a34704829d0486270c4eb8e2f1aa238e427d8959105220748a386f11c8113ee0f48d8d082a108416786250c3635b44ef855709f613f41404d6d82f6023c4a84d51a3d613ac274828093af105421082cf03d238246c6829d02f62544312861b0942156404789de92b306040be86d300a225620b9c41508420b3c4aa8e151b1a1ce40c0817d0932126c7178e3900561b4c02881731c120a74355824324a6275c40d41738d0608540b98e4104e635b24ebd16912b3484c98a41738482385424d8e3900a21b4c24c8e2f00563544210817302f6106c26f869f283e21f4444937724b62c2c93b84c90c6614842c7865b109622942b580ad05ae0c044ac809313ad507e02886d3030205f4417926d262b089498a8dac92ab18940bf861b030207ac01184990d061564a0f8d8d12aa382410a82591ad925560bd829d12a9507e30d862509321564a0f829f13d9507e341817b283e0a844aac9e1011e2552a0fcd7d042a09646a9541d82fe06044eb89d50045506e14f8d7ca83300dc6a95417827a0692921c649088e490a8c2c6e700ca4612a0ac3750425504e049818ca63f15cc3168093031a4c7ca02541190b621c2a07c7050c4d50360f681eb0601502e3189386a81346bc01d93e282ab05440aa8022a7e70de49f95407893212742a854058c5a4ed246cc7630ed21a62389c31701e11c3e389870f11b1500e234866902ae06caa00c6890cfa1dd29ffc63103aa4ff2157c7d711790aa6157840105514ff621a808d03194fee0ea895e91b3236437653f98e0214629fbc5dd0c4d4f8e32893e2a7e310a418793f0a7eb194422687b0a77319449dc53f38d7a086228ec60f0a3a16a2184c6670f790c16184841906094fc614582aaa7df163c42653ed8c8a19da9f5c6b304314fa62358788a7cf11bc3df53e58c861faa9f1c44d03314f8622691af0a8e487a9efc7c51a514f763ad875d1a4508e63728238a7b7110494d53d98e1a4f5e22087b2a7ab017411b53d38bda24241d953d18ea61ec29e7c66724610d7e21781f307b60d7a9e6c6b90429474e35a91d30e654f2e07e874d0b394f2621d8488a7772c340e08bd2a34f205417248458d72084a40ac8151089063e9dd91a7031d4f1e2058358a78b0ccc1e28358a78710fc24453c188ca12229dfc6bd0d721ed29dec32309154ece2b893b2a7771c5431c87aaa77311343d953b1906e213c9d853b7880a0d6a9dac50f0a614ece3308676a7630aac205835aa75f1ad499653ad87da12129d5c32509194e6e321844b0cc611ac3d987bd0f7e1c8c9cd53a984020dea9d3c6db0de14e9635b84baa74719740a3877b230106ae22d865d028e1dec0d583912743216c408539f8dc208e29cec64503314e6e36e8132a733202c45a5397859e0b2435c8216a72b119421e848b272746bc32882c10f654e46100837ca6d710f4190936aa71f143c2b553098d024c229c6c7590eb632f242ec84310b94e2e1378072a3c7478c2b553898dc613429c3c10d03152416482835aa70712149bfc41905954dd63058530a6cf119433187bd25fe1b749b35373824a06629b8c71517294dbe45885a6a6d7118424553698b66189a9aec4c10bad4d6e322934ea6b304fc1c8533d8666219299dc52d263f22744034073806e01ca98dc6bd04254c6659d8ac303722e7a989c8030fed4c26347872ea2b7117c1f4915aa60f08ac18053058fae159a97ec6b3042546f632291bca5ef19140cd52f580c647b291fc091016e0c440d4923f1d8b1f944094e839d8a01440278e829d8b3b140268e8aa5e71aac85d52eb806e0852971c24f217523fe27b88fea5c300ec098817b0326189a91ec05d24794b7e3a1867f0de1459e02d9166a5831b4c11252bb8eea1dbc19c9372a55303ec1a1523d85fa033291cc84105c94876238866b0f79483633187bca403017c1144d1d8b4a34728fcc56b0fae219a3c6c05d0f19474e3478774a39f1a249b351c5807a0852867c6bf219d217e42f85d29feb01047fa48bb8d5622ea8d9c66922c946963a58342a30b1afc0228160a2ab010435e8379042d453658a85731635452e45c85cea29300fc25b51478d4242ea89ec6bf008a12f2898c707052d4486347867f0ee944361768328a1cb09a41ba8216a19f011425d45db8bc2176c313411b823607f2860c8e124d142862df90a0a17b)) (q (ReplayFast.packedGroup 6 0x235ca0e805728464b745f95147a3be509c8a3542981b2365aa13c17b02fa4a625f9d42717e6509406e8dab048e367aa13c0751b3603746ea54259bae091c6f54bf39c22091c71e4959a84604d412084150836107c5f9805712b21ab428586f70776122c1fc4bf3848201b24acc9591c422fcc706542384821ae49e68215058e0d4aa10c6dd0e85507e28186f8a83b090442453cd857a4f326f6c17b02fa48a46f650e58d7a439208dc6a906aa046a4eec08d13b9506e210841502f6060405180a7007a0b2aa0cc03b01414fce13b84eea68715642c3532d82fe06040f5806500454c9e01980a2a62b0bc406752f385da4bca8f5c9e323d5255602f8954a5e706040be805d01a54b5e6b48d5b01c6354a8f4ce1f1c7e403c70851df9b1237a406a8da8a28f365c06c8d7a9c7336ac2708da683c301940f04e0b90de11fa6d9cd551aa603646b442bf82fe05ec15f4d8b802e005437f8007082a186c3988db3043136066b384e11b062b246b445218a4221326bacd831ad51bd635686f493af1e746b1435386a605cc4eb8d8101aa35840298da093af038406d8d5300a635d21a9c1731bb635ec06b8d9700a6356a0b9ce0b06a6141c4eb817301c2275c0b980d70451361601886ab1c724bca114d1b11b2d05ce6bd89d702fa4eec0b98955228d05ce0b983531c1628048ef8421083608a418383031aa23612114c17306a6382c50091df0842106c8d88229060236161338d849b0f05ec0be928c9b0b36146c584df1b0d280635b803909fa28028efc3531092382a8a3c0db1ae9390e4fa8de29c83142437c4e39a372496a719cc3b1c5f1a847eb4e2d89c2138c71444fb806e13ea713cdd5049e377a70ac17b02fa263448b81b9129d382e70a89d72362382c06f8d749c17382c70a4e2389ba38b26dfc421083636fa70acd8913ae03846f44e0b81ca275a704c6db0de537be0bf817b00820dcc0944c5789f2315a6dfc30312a936ee36d8dba9b7b1b643784dbb84ca1bca6dbc6ad0a861ccc34392d69b6b01049f94db391b21ec26d6c00f0d3136469dd8dea9b1f106c3de4d8d82fa313a6c1cd6709be35926bfcd6909c635926bbc7971ae135b63c88d729aa3108420d818102fa034c8f4838498bf146c9934c318d6e30c262bc5bd0969313e9dd8d5a86a7275c1a98d52987709448a34c318a864cb2493c6ff24dd06f60bd817d122224540de892697e7091c6fd49d79b02376c8d889d6974705fc0be85e702b52cfe10582c895931adc27c8a018a8612e24e1c9c3011a253a4f1c17f03024d0a4ebc0d51b4107ee35685050de105ce0b981fb13ae386c01c8d608dc71b8c3e049d783f63604711817313ae0a8c6fd80371ac1275e30d8625094215640fd8d811c4614a40b9841508420b3c6b0817b167e00d46d981851bb507ee0fd8d8d01ae46c46d6498f89da08a21a9d1b101ae35520fdc41508420b3c0b981fb06a6263c0708d5a86a7263c01c835301c2378a1a9c61b0c4a00e42ac8035006e0a8429489d706a603946dc43538a52186c3128559082a107c2838229189e36dc26f8dbb0daa45bc1c1835304f613ba4ebc17b167e06144f185070452313c4eb89f59bce137c6f549e382f62cfc0c280e51bd1275e01c8037006a278c36a89d725cd278e0bd8b3f082a186c20f86230706171461c811518ad275e0bd8b3f006a00dc20a841f04f62b241bd810d1871263e0128625082a186c20f8d53007200dc01a85591b0a263c6be89f51b161b544f18a0113ae142c973827b1592360c1bd83dd1871280636a850922dd278e6bb8d7d1b0a105430d841f0c4636441c185c513c527d63518251118e208c40e887d11c2427c6c485070452361c26f86c70dd90d4e30d86250ab210540bd86230f6a17141a98c39167e317c62b875f022a36fa1a9c5291c4e38cc6da8353187d2796474887d24b5278e2d28355187525ae4b58045007235724b5cd65006e37f20fdc421083607ec8d8830683f725ac0fd818102fa035c0698d5492d7354c0fdc41508420b3c0b9896b13ca263c0fd817b02fa25546ba82db167a2e8c0dd8d7a83f7186c31281730072156420a8421059e25ac4f2898f030205f44f189f503f6207c473871b01ae03246d249f5807206040be8dfd0a5230c416d80c91b35278e01c824113ea37f42948c3105b2278c6fc49f5848200e4128824313ea14a471689e11c1d27d61898c3093cb263c312861b1b1e382c4fa8d6f00721564718852917e6094412189e493eb1a946c7824103f6208c43e89f5007235ba4facd8f004a18940bd861b0ab238c42948b3f095635bc01a8dbd021e2b224b5c173082a1084167862502fe05ec30d8181240601042ac896b1c62363c6de852905422cfc0c28dee93cb385c72189e18db608ea4b5c61b0c4a06040bf92030ab205cc01b841508420b3c4f09419030205f41508d650a5230c44f180d312d5278e30f841b23be08ea4f0c041006e06040bf9203004a081ca0c8d65054205ec29486a30e362cfc61c88e910fa12ac08a8d5682e705cc4efc61f1323106c3df498f931e506c6c6498f853a0a84704496b92d60b6c16b8e1692d7189430f861b0c46367c16c8dae92ab06040be80d282e7105421082cf0c4a05fc30d818102fa05cc7118d8112aa37ec151896b0aae156424c802303d61a344c78e0d132209046a881fb1c3a) (q (ReplayFast.packedGroup 6 0x37b40bf817b030214346b484990d6e00fc2a68023097a02a4023805d0b7e0a641638d551aae35742af802d1b6106f6265850b09fe35946b38d610a0a136c6f686ad0426096c6af8dfd0dfe1b540de86f304e235740188477103621e46bc8c5f1f2511de369805122d249f411241bd8daa37b437f850b09fe35946b0835309b61ab4109817f082a05ec20d818102fa358c5d68d9f03d20b1c01e8d8b0046356c24284771342258c0dc81bc975b0d4c35686f304fa07a4163803d04321cc46d788d884b7132c28584ff1aca0d4c26d8ded0d5a084c12d8dbb175a367c4ef87470dfe49bc6d7cd631ac2105420d848708f228f26cfcd631aba00c4355862502fe105430f841f0c460df46b88f5b104621f49bb8d1d0b3e4b846ab4bad9bda1ab46dd850b1ae61e4c6b144cb9bda1ab49d38ded0d5a49341a98bad000e05ec0c084cb05320282265cded175a001c10986ad0996011c6e388490a96014c254c213095237b40bd818101420b1c6cf44a98c4a187c30d86231c2e38c471f8e3b095236ba6cfcd9b1b9635e440d9169201e47a406f8d9e9b9738ac06f8da49b3701d406f8d9a9b8f084c6f6817b03020d4c6b78d5f0a96403c6b28dfd1052151c40e80a905320b1c6ae8d7980621aac9294bad842637b435684cb02e6152c5d680331b9637f25d6cded0d5a2eb2265c42108360c0c6b08e1d1c1a375c265817300662eb64f186f0899738740288e2502fa014c02a8da11af2371c2b182dd105e2eb444484cb027a2b5a4e3c17f030227144e380229bfb359c6b48d6f1aca357c26e8f649b87370c1a94df982f606046f7c2c70141096e12d8b4a9bd7005c93d4dd78d961b4c70b4dd3842637b40bd81810146028428d8299058e37ec3558dd1a4b646e49294a9190920d4a0ebc1d703962a4254cc1bf1531373e36991989b97001c0b985050a8e161a6e4c6ab217137160f4803d0045370e4248dec9b830a640534db3822207f26d8c8c724b249da6c7c61f1b1d35f62a18d7c9b2b1a7c92d4d7d82661cba6bcc6cd201e089416e8da0846b1b7c3a142139bda084c6bc823504820d4c6b08d6b169609446ae4b4b807a2d2a6bcc6ad0482187c20d9333022e1f02109c2131bd92e8e9798d54953f354c06a8d5a85e706146ad4213846a0904312861b04262a7c17986b9279a0af401e80450aa62e8c6be92f31af135f66b58d5f049a358a6bcc21305e609049e6803d046a36ca179ca9f046a09046bc8d6305e635ac3568e089af335746af82451ac52a7e1098235048235e454f8d7d05824b5a6bec6ad022e1bcc36d86f909fe10840bd841b030205f45d1832924aa0c2c0508007250935e61208625082a186c35c93cd057a00f4a0a80450aa61ec439a4a9f953e4bcc6b48d5b01ba35525d1d355228d0afe02182be953f35f46b548878dc20bbc9944213846a356c6bc84f90a0a08d4120817f02f6186c311817d1ad635944438d5f049a091c6b18d5d0d724f3415e8def282a00f40038213065e355c2e28d711aa60fa40c285a502b2493c54f48879af2141411a8d6b048236c41798d5d1ac6221c003805d10923652443c4f91aca00c42768d6709b605fc0be8ba322e24cac6aa8d6f1ae6432c2b1888323823e4c28d85890bea056c4438d589b6308d412093cd057a00f48868d959aa603546aa4d7d9abe091c6ae4d7982fa4eec6bc82351ac64fcc3758d6a9af3090420a841b077a35e415e8489065d35e611a824105e61be46b542f384a63572169c2d31c7908d617982351b0d2e8e0c0817d05da032211ac41b082a08d42444b4b8d720b1c10a495982f605f44a643ad8db60eb2179cb4b12b2375c36d83ad12b2375c02b82350482376c0b982f31c4d256611a8ddf048209241228958969708d41208ddf1bd6094c12a89599baa25646ed494d969626840e9894c969706ec0e389629093151c944478782f605f44be81bb136913ee20d861f0f8108d612084210836186c3118787046a13ec029805700b201541808dc51b8e36546e5824b04860b5c6e78dc3022e3fd42478dd1283e36c46e985c50ac637242d28c9289f708d4120890302e50bce16384fa846b1e1c120817f02fa256411a8dc300aa056c0ac83a3120637e46be92db1c0e212403a8ba30b8e189430f861b0c4637fc270805105e640546fe42359b8208d43c38241084205ec20d817d00a6015c02c80551b2a37146e582471b9e045c6e8830b05ba158c5d68ad703722d2a11acdc104821e1c0bd817d25b608d47c785f525310b4e7118e36846b0904481817f02fa056c6e78d79048e371411a823705da507211ac23505a6507211ac18102fa08d4064941d81aa36526e0c24112b21e1c0bf817d1b8201540ac83a32839256601b93cc8f0f1e1c37f89de8f0f256412087870c4a00e430d80331092154c8ef51478d5a1cca3c3c959000e00dc120861f0c3601dc3c3914726d64b1c11d94270482507603b8dd50a1650928a3c077000e00cc6c38d7b0a0e46c4a148de88f0f256401980070f0e4dac0be81810192090403b861b0c3e4b1c28391468f0f19f4120807712b2001c019817300720cb43c3872f0a0e49523c3c959006a00dc09a8241082a187c20d861b083e0fec1fc83830ed608d41dd92c70f0e17e24acc24112b201b28efc4150c361cd439986b50f612fce0bf81810d221a4c011495992b2) (ReplayFast.packedGroup 6 0x431a2d1c4652462168c3de4ba38a8614d493587b2845b11bc3a0822d23512a469e382a4949318eca094a458c764644a094a318332066c03e811e845f08bc029828093c718d408784390315275e11592ac9343198c969496b88520c6423f49558c6e4ff2362c63b0d8923c622d83d10276068c40988111086216c8b948bba45a069a077c1a91d8a03ba443c65d027a069a424c467260d209e20e841104020b2a3f6c63d03191b8e327819a8dbf1cb490f46c5811e0632360c65f0f7a1ee4228873923c606a234ecc8b062a33d21c4c40b08a611fc1c482de8b8711c40d74549806e09ac9e6453b807a0b1c10c43958a7615243134393872a10141c944fb81f64692276c6b9058a0852264d1c1103a22ea257c0430b850bce01886ab26ed0bbe02a920485a7396472d824b1cc109a60bf81811b89096e1aa81fc81a71b7c12d8d6b1bda034c0038d8105a619f4360802705de1a8434e8d5d1ae213ec13489d685df1b7c12d8d6b1bda034c0038d8105a61a2c10982f305de35a43628d6f0dba35b2179c6c11f15034e36f8d6705a619f412d8d6b1bda05fc20a841f0302278c06984af1b06137c901803f0086150c4b58d531aae315c1798d70895f0b4c06980270dbe359c37186c104260bbc414888324ee132425791b11ade158c6aa44af8dc21b746af8d730ef64322177c2d30d0e19f412d8d6b1bda470440e82ef09da1cca069cd690dbe359c12d8d6b09c2009c37182d313c6034c25746e380a2012c5d18d5e81a706040be855d0abe35bc0698d54895f009436f8d6705a61a1c33e86c104b635ac1098ded02f649dc44191c1103a13b4399851b1b2a35944b58043095e12cc35081fd1aae2dc408a8d1a81a70bc406946df85a61b7c20d861f0dc509a6134941485e70e0c1aa817b05e62d6a362c6c30dda237c8b48007008e42f46b3932d00be357c9bc8d5489f7096c6b58027042637b415e84ed1c5e3572169c2d313bd0bbe2a184fa85a7363c16982ef09ce0bbc169825b1ad6359434f85e509b6009c1098ded110e4ca48e88d5f05aa011c23bc6c9104e0892177c2d309b637b437f825b1ad6009c1098d67110e4ca46af82f105de11dc6aa855f103621e46b484ed1862477c27dcd650a36151c6ca802b1aa513b612d8d6b004e084c6f6829905820af46a98d5d0052231a177c02704260b541778c5f1abd12a614c88c685a737b437f825b1ad6363416983ad89364b62169cd830d6e12646b384150c363604270800d1afa35a212dcded0d5a13b436a8a3104b637b427686d50dfe12a46b383ad1abe0144109927d1b9d096e6f6802709da0b4c6ae86d50952359c1d68d5f00a21ab4109932905aa0bc49608d551052157c40e8d6904b60a6418f8d790fda359212dc4a91ace13b40138ded0daa4ca41788d550abe35a410983ad1abe014416a92c110520b4c6ae86ff0d5a36dc6b28a3104b513b66b784ed09f61b5c2548d67075a357c0288ded004e1ab4109818102fa1bc437984db04ee358c3628d690aba373c99182d51ab2016c06946c59bda1b5c0fd44ed9ade12a46b383ad1abe01446f686ad0426187c20d8d5511e2136c37884cb8dae1f021d6cded075a009a254cded0d5a13cc6de42d384da045a12dc031238220747c98d790a360a648a341bd8d5600c44d04027837a009c02c84f5099647aa0dec0270936084c6f6817b06a606f426d84ed09e6139c6b48d6b1aca1a7c12d932d004a00ec01e8d571aba26846b886b505a6238499b86ed1ade1b1437f926f0e8e35ca169d1c1103a49246bc851b1b81096e2738d6509e635ac6b084db1abe1b242ad92691aaa237c02f916904b61b7c4aa91d105aa179c112804d1ab1096e02f8dbe837b36341a98ded0a96358401381bd1ad635fc4248d5b000e263c6a880db1aa906f63568dbc804f37b40be825b037a009c1a9854b1b06313a013c1bd04b637b40be84cb0952009c0b9854b05a64eec6f38de90bde157c11445ef82fe06045228a4900450b4e7168e3509be38aa013c4a9037a096c02985ef004e38d406f8da6804f096c0de84a900a605f40138da909c20b4a013c21304b606f425485ef00ae015402384cb1bda05ec0c0802706a6037c2a580a1014637e471582990a3601d434f8bac804f124c1098ded09be13847158e111b9a1adc92f854b03ca49b42df8d891052009c6dc45ef8836015c2108053060205f470e8e1f1b4213842af8c89016e2f42254c4cb1b850b4e9dd8d96837b06f46f68d6b09962a440de8e371ad6388412d82131bda38f416980530bde037c71c42d382fa05cc2a582d31b21096e0de821309b6096c2808507099612a47108e371c7a17bc8d880df1b5517be02b80531c2616846d544cb800e00cc0b944a9895237b40bd81811bde0d4a254c35309b6084c6f6842102f6187c20d86230302028405182990a361c942658d8b008e015c029805509520c04a1085ef00d21a845d68e291c56383c2d08da49b1705ec0c080a30a36028414c8d8b0d3e2eb48d88d9a9b1746c46e54c5f80a2373a5d6c0311ba1132e6fd8e1b0062374a12dc1bd042637b40bd818102fa0d4c6b38d6b0996143412d803f0a9a02a416382812632356a265c6c706a6136c27c84cb1ac9268668e83551609132e34f8ded0a8e084c0bd8849014e00f414c8d5d1fae35e212dcd6b1ace1b1c0f584db0426))))) (q (q (q (ReplayFast.packedGroup 6 0x2bcaa23c4430ed21ca43d75445811e0622a21c4390d8950f6a1e881084bb0974232943aa2f310e48bc54058cce4f9a12ed25904ba344259fc44312062cfa12ec25d06425012a20c4df1ded2cfe59f806ca87f0ce41d8543d8ff205ba12ec25d287749646884dcf80aa373aa1cc2b9084550de76d87a91db1097612e9404a86706cc02d91648243110c0908099032950be0368903006a0652a0ec13b28394cce999805502b150761e88f68a76b200c3f6425da76a507412e832d04ba4e041f4939f0f7550769da941d07d60fa4196541da83a30ac9da8d4f28662f7ca1b9435285d50de6cb81a119ce23ec35686af1ef61ea47bf543580a6032400488d6a867110c0be866b243a02ac0d094318366459436e805b254150be6528cef285b087474b542b8fca1feaa14c3cd1d3523ee37988fb0dae1eeaa13c7ed22a203a2a0fce97048a3a529dad3b5283d0cee19d8422a84739943d48e62a5434ca4950541f865a507692c83251a21505e39c87bea82b01540af541387a22bfaa05c03305915016221848aa7e34e7c11c87baa79b22bc3fb53c7860e0c04370805726614ed62218488a74f00440515393806a0e02118c23107654e461f190529c5b11bc716538788da45ea9bcc09905914dce09a81b6a6ab055c1da533782760e426ddc64b1b75329e3e28ca687bf4cdc1ef83c918194cde57983c715814cce19d80f906f533c61e48cf0a2e719ac055921d0366459439c8779026a02b48b9532d8156337c39c80ad05c94cae3c287c0a63f0f8c58e5319885610a45a253079b5234fa38fc0cf17be384238ed191030d19e638f86790e3949ae9358b908803100423f52f38e82485a716c7410e7e38b2970c22d15054b662ba8d3ea5af02e48c942dfa2be02dc16f860d03514b4e1098d7b1672023c60e52c181564874211870728414a2699286c4a4fb4624099527b840e0dea937c46f0e820c0c936c6e51b7949ae2158cef1a6e114c8c886c4a4b31f146a7525598d625546a3423f88e219ac9cf823f1b79493605c8f1a9b1b10641684d7d88fe25ac2158b449a8331b46a08d7d12d535066538c6d1a820a2c6c6524588ae371a630c293084520365d3880d18c148fe0f78e2ea45b0a4421142df82ee457c41f82df10c9484e0298070a40731ac6c18b909c53027c71451eb965a02dc5a651e988e202b466f5193a326204a8efd1d50982183c2ec51d58af213042b351b988ba06a28d2c0b91b2d38d60638e34a33302e467f518b816e11746d25171a7e2451e41d8806a21b033c5ef8f70a18f02b42e150bd969a1b1464750b9a2ca01f46fd5015a2ca020c6fd4ff58ede0dfa7ebc83f10013e4e08e812100453e2e010815a9b230f8c1e58af298c32e9c6c88c609edb0f841f18ac09ecb18e438a8daa9e3b115422b8bb091bb145c6fd423f847e237402e85c29c7f0c546524e3d8cfa4d5a71dc13f02d938e620e841308421b3a71bc41d08260df271ac0c5004538c60d9918b02bd1d4619e875095072a0c54386989c5f0cec0114e2d888645ec8cf833d0d310e36855845d234d0b7e16f838d034538ae44e8da919fd38a6327819c9b5f1e0c6d74e27823a008a712c31b06322fd2711d08300ea091c8244ce79eda3dac1238f788d9f467c3678422978b339c05c8bc49c43115c2298bc49c3f0c5418c8c329c3b19ac0d983a70f81386e01e92b69c1b11547064d9188ae364270bc05d2661384e0cd819900764a9a708cf6b1ef2091c72a8dcd1ed9383e9228f3320b203647b74e0d88a631ea704c01d0199381e23791d49a5f0cf42114b8997121b146974dff8d0219f43c448db91b60e0a6fec0cf1bf937062218dc09bfb3dbc5efcbdf192e02e45d84bdf816e02ec5ef4dfb8366459402d80cc9bf301b42864defa2c211fa0d0c44306c206826f3c03f0979375e00c815e9ba70c6c18a8bfc9ba31f146884dcf80a6170a6e6c057046d372e04182969b8f02e432f81a89b8b0c646354dc3a43a50840554dc1859636fe1b084229adb110c18683151b6e32941008d6c9b7b19ac23887c09b7704940ce4db98e821a626dbc31b185536c61b082d09b5f1dfc34c4a318c9628c26d5c0911b5315d49da486b8e2a21aa6d3c3a70365369632e81a89b4302b48b24d9f816e366e09d81a29b331cfc3854d91817206a26c7c4690845363605d82e4986311146184d8b828e19740d34d898c4215426c1c63d27f9236e20e82d086cf0d9c16847558eaa236a6c0c2cd05a20a34196486b81220aaa41ec86b107935fe1728d7d907e21b26b8c445033135be10082869adb0a34165471381221c4a6b4c45d247d131e26e84c6974719345d1451d8c0a14726b3c435263d238e36388e28b77138c2dd455b89c6156a39bc0090e6d1aa632a918084b71aa412d4d658ae650126b1c1d12815358632e94169abf112c9c94d5d88624e1a6abc443272100a60148f1c9aa703fc6cc41798092484a07bc17901ed230e3d188c2866f079c19b47458f461d123e5c1e70f9508b618f822c9aa310d452447ed88721fb268ec0311f25322602892c098bf11049e04c57805e3472627c055255530c6325937280f300f403c4bd1849649b239ec46323e91b2e2b186cb05b61bf439e489f82f6227a29dc6b90a7513ee1b584fa895f1aec257490989364cb2085c04502152066220881880cb01944844bad808a) (ReplayFast.packedGroup 6 0x111c9ac865127c60ddc1b187b5155e108c2388dfca6b32c74a26825d06560d9474c825d163a5134195836526b1517ea1d944d8876119412e8b1d07de0ca424553919d463a5c1238e94a6e7001c066535980664adc7a38dfca62719ac6fd4c5b814e3ccc5becb7d168a023c62d5307801201b2898c08322614b060048dfa86cb0d941f78e1ea4d719440bd93b9183a1bfc05551c58e1a1eba619c64d243e1c8460e4b7d811a2df256cc0ad26e5273e5a68c3315b2327408789552626273a886cdcf00dd389e3bd93588b37166c3134d41902233c63fc816c8e6f30c4222817b0c9e227c39b8e271ae12e4e98f91c506f52c76983825d06562c745c993f52772387c222817b235e2abc68893e320a60dac8038d90963b4c1c935825d1c3e2e4c88680ab0e724b043e28e0d163a33c46a052c182f61114238833925814c7e1bd86bd06fd1f9e3f380f0a21b49ac88687c5263d49ae983944c9b1f0ce46c74e1f9c3e49ac6415307972611149e04c7b920231ea8d3c739234d451e5578422972709748a38b45169a0c445c9939116d52e4e62f8b92a4d70c541888c48a28f09746528b93088e49ac92187af0f621c34326914718d54b4e0538f3ea28f10d4046831105164b4c636d14705552e4e9838c6d172551766e38c96a8b7016c0ac545987ca05c28ecc6db23b1514e029806c82d70f340b5460f8cb6471c45b856b0c1e174a935c25d260e49ac5b58e1f27232a8c1f1832b20a52e4e5b587c5172549ae983825d18da111c3b587630ed20cac935808d1a2238fc8298ddb1e663644053846b25762abc90f526b84ba0cac6248e3f27222b32636d30704ba0cac6528e2b28a63dbc636808d1e6649ac95b5457800e4ada636cc490f8a31b2a29c0ad1e8e2f7a653cca7190551366e88d12a6ab0ce49aa542d87ca05baa0bc66902ae06da983c43b27814b8622e915f107e06a41728653282d4b4e21a8955171145ce6c1880122be462c6a54e2b862231aa6e0c25321a92ff6046942697eb3b0c75582531d912e9e5d3808d1659168e41d82a486cb0d94188831317e90d965fe83171865097612e85a306ca4fd24e7c17115b10d9612e844306ca08044e792e10e3d273e12e85a3139e3704715917292730f8c49c4e2b84ba168c328817b06ca110c235919f1c5624e48c483e30cd644328b9cdc11c7e09742d18d911abe414a7ecc66b231138ae19c8443046211ac91644cb8daa132a6b6c575162302ec07649cf86ee4f8a2d1cb9104ba490c12e8b111fb21c341b2831f08860a3410082c90112168c6b6882d139e201c44e8d370c764c1a588c25d2486168c12e8e3f085635b44168365139e200c437942d1aae0ce496945a384ba3f643868d6d105a168c67c863b011e38aca229243162138ae71588069fb309747ec8d6d84ba45cc6b6836525c31c8c3b4876325c145ce12e8d6d0e5a1dac2d18d111c7e45caa16c3eb25a550a6298860f0b5535b612e83650402110c38f86df1ad908c623583390ed223646d782309adb370412e876b1ada45ca969cd911c1a11fa8b9cca516362e4422a83e3085646444e74fd988861eba59cc77b15e7163c45dc65d11751c7e146831f05950d962d1825d15e61c7c59c83650e1a1cb4160832d25a63f6259cc44327c60ddc8b94b1195fe2ce45b5436596222bcc12e84430f5e110c1b2846f22f6186c3d953aba62605c2606c63718192c462d1832d0e3d273e2158b110c6e2e2238fc9cf15e6168c38f870d004e3f626dbcdb71a211c7e4e7828d15e6168c12e871f08ce0fe2948d3e306ee4fd24e7caf30b460fe4560825d25224eac39187291bb6110c3d8846b25aa467ca1c88fb074a36bc82589cea74f240c01993a6a75709742d18af30ed60fe448085f8967f2bfc59f8b6aa523097422187af0b462b04579825d06ea0b34948926b80663a6259fc3770ed63f0c59cc10f1a092bce12e84430dbe2cfc579825d0b462ce46e08ddf05ea0c34237917b24d6110c9f1836b22e52c462158b8903161b140878b10a2e719448d782c10f693db622d80ee95e7168c1968b3e87bf0f7c5798c149b3f18dc2158c0d821e062a59fcc0d1b3e2cfc7b68d5b05e93db66068d9f167e168c7b683df1b6e414a7b6cc1515fe50a466d4b3f851a2cfc6e9c05300ae0c026e0c5a31a21367e2378c0c984710741b482ca983b4874055866b0dba49f2606c5a315822e768298b399eda30541f28afe9583374c60a83131905168e4fd85a2943f351c58d8b9107a218dc0b89313031127ee1f793aa8b474dac2d1471f88863704165861b06ea1ed22d1c5a317fa51341f48c0d08b22b041de825d0886490c36f8c23183a18cc38f830d0902357c59c810f011e0624400915f107e215c6cf917317391c7e221929a8b4751341f4945309024fc412e944d28a6511c24083e908861c7c38682b50426108c8cf833d06ca1ec430a85a3001e005c4fd471fa89a0fa4a2984810e3e0974a2384430f5e4f5c3b183650c2a186c91687bd233e1b7434c8deb001e27ee4fd8a1f00da50b238fd44d28a6120412e944711f60fa491880ab0c3e068438f5449a8922c6a948c4430dbe4ee43d78375252151561bb819ca873110c1b09438a8a711948e4825ca8a3043c8c1544f8886082c9bc540b8886082ca05544d98be0972a25c00f004204aaa24cb91021e351a579c3cf07ca)) (q (ReplayFast.packedGroup 6 0x11541eb896b20a621b47a3883f015a0b9439c8dbd1887369c1fa4841815e33544208ca4987b0f5c23f4bc5811a200c5d3860727f921065be8e1f10810d26046843502ea4ff40c386070691210642084551a2121060558739051602345e293fd0c0e2e9c42091e905c92f161458471100220fc996440d88d2505a1a4c34f069210341524347885e0d1a5bec153088205f4231919f18662f1490e866b172202bc2208cd508c6122c0538b7d08c60ca413b8f3d03662c6c3cb810d1e823c8c2f4920e978b118c5e2815297fb19243ba4bc5888212225d3c43502ea200c41b87e9030e2e761a582a482a7353c0a98b90926f2e9c424415398d624dc0a98d831002457c5f584571639054e49b8b9d17d6054c6774b9d926e2e746154ba7883a275a5cecd1107da24045ce8acd19492e768b98bea926f24dca1d4b9399e220125a2c2f106552cfe17b9130926f24dc6a743479002201c432883b068d24de6158b9118d624dc5668d83100a21443fc8801107e10dc652831105162a8c3ad80ab0e722c6c1ee810d06b605b42028135218e0b921a3c40b068e0a92566c323091924de49b8aa3815e335249bc3bd07da24dc5668b9315452b361de83ed126e2cfc58d4937815e2d146218c3d159a10c449b810d06661d6c12e4b9397222cfe6c1880510a210dc086875b06b60ccc6774b1d9b8e34fa173c31717f90b8e173840705c5287e35982cc90ef287c43b49378c7a24da50fd41108fd24e62188637022a062a49bcd5d1b062b32483c035025123f65f58ddb1a7d203622d8d8a8fb319f43b8476b88661dac6c140f3808a03ca3b5c10d100a21441ab437b828e19741c893a1034d0d96357877084bb46d41ad4231920e1f646ae41818016004c0364141859e0b2c08ec03d202502ce00d800d014502bea2680b325220974a26844701660d940578467067205ec2118293263a467c1bd89d704560ecc9f1811d2812194422393f51b6a2a1c09980230dae015414140b3815e513412e80b307d20fac6e2832f0302193422381410f61060605780b307d609741f4832f1b8a316a0a0d24306ee51247e140b386ca02bc1bd876b04ba5134223833908ce06040a0864d243e1ec4390880d1bbe35ec059893907c624dc118480da89a111c0a0864d0f62487c390880d06ca02bc1bd833913ae119c8cf842305d208c47a38901002e3e2a406c25d06ca02bc1bd876b1b8a119c19c944d088e06041a98f33233e4c745be80b30c9a414c22387b1127208c23b5c32322b50dee12e8b1d11fa2e720a0d44d088e0d94057846704ba0ce40a0818186f6028459f818117250dee01e803b06f50f7e2239291091102be1b2944d07be51c405743df86ca02bc236944d088e05f48cf94731866050612e8b7d028102be12e944d015e46bc50f8d911b8a0f7c5d380b308ae35f4436915f1b8e1dac4064b838ef20e42406c25d10191dae0468b8287bf3cd479983f906d709d472341418b124b6479d40b3989202345b540af86ca513450f876b1b2211bc12e8dc527c630c40bd83df088e4a449dc93f520a61da41b5931d08461ccc174851b0a9a3dc42ff9063178a136c5f58491015e02cc74d826b266640d47fd81e3006234740a092eca323162496c90668ed75134223825d014e19343d8825d143e3644a26876b1b8a34445c89255263238848c843df943e0974a2f83f907bd287ea3a88fd143e09741b2944d07de46bc22387b10f5e18543268b7d1e821e5c9f381171e79287e12e944d28ea46bc50f5475a89a23f4948947384ba513422380a70c9a1ec4a26825d143f1dac50f4c61865e3cca5c9cc61172536e639f8db8a8e305ec223846d28df467c935416b82d633ba50fcc6b19de2e440468a1ea8db4a1402f80530a195066003812a972750645c952d9a5b234da6a3c011000e029250fcb911a8e287c0878b1aa8d7007400780a0967f2cfc05081810845515ea2b9284a89b50eca268365087651867a3846d28c2122a323c6470ab218842e2546185e202aa6c8cd9128c151a618c9052a89b353ca26943a973b0cbc5ce544d86ca5134a33c46728cb10eca31c3e9091151366e88cef289a0974a3183ef163a10ec0b5544da8c60fbc12e8b1d2899504e4008d8287bf0f7c19790529b233644a09546391fa3742a30cd9119b523f61b2843b11f905ae0b58b1aa6db05f49b680aaa89b09745f5946118d53b16229847e82d730ac5f58d3f08b604ec6ed865f017220447b68ec50ff215d4044816b289a34da0a9c153240551865c8808d284e02e469f4dc59b8a3442a2fce25182b3054624544d8c9e041c0ce4ec581d23b140d1540d8d1e1a1c3c453598ff2204260ac317182949ee9f387bb0cce1b9637287889c1b032ca064153900234fc8af8dda829f054c0a7802280c3273c03083009bb7116c6e34b3f883a0a4c050803b24f52c766158aaf862e31aa4e7c30706021b849984365963a517c948945f088e097458e8365155e0fa41f583271bb60ce4235842326b23ccc5be864d139e1ed43908297001200440368e98939f097458e8365155e0fa41f5832728be0ef43b58b3f139e4c6422a946108fd2abe12e945f155e46bc58e8365289a0cac7998b7d0c9a111c3d8944d04ba0cac58e836528be2abc8d783bd0ed62cfc7068d7d28c321bc401925517212abe12e8b1d06ca51341958ddb28be) (q (ReplayFast.packedGroup 6 0x3e2e15480e90b4637ac190846504824e047118e3f11f61ac47c586ad0c2a187430f934517be1564809c58925b23dda7c5c0e905520c842d18deb04824e047118e3f08ca23ec33f8f1da84248c271fcbdf19cd388e1548321019e37ae190843d08ca4874055866b2861168e07480af0552168ca1d8cd518920f6c8c84dad9bd600740644c5ba1ca1af46d64a498b124b6471145a3855210f49e042a9855248842d1476b90820caa2d1c2a901d2090419780af1b8a168c62d864d19aa2924819931b108a1eb2306c17d0c190aa63b5925d05512abe232844111f61abc35687ae855302bc66a80e90b462abc1544d4f81fe2e463a78342952316247aa437b88b60dea41cc8410651168e41c84732442168a41ccd110ed64a642d1c0e9015e2c6c66a83d90b451dae91284650cd606cc90e80e9048220e4a3088410ed6123241cc0e90482119433581b3243a0ca4246848b0ed70e9c26945a381d22abc1208d4f17222c6c66a8c6b10722a4421c876b011a201c20585a29c431b7c1944e0d87de4f226fec4491c5137466af8c9c99ff091c7804bbb816e03ba548cc2b149307cc6354839a406353a1afd31b108a1eba154c44101d22e446358431011a0f6c0f9835f1a6e292440388051076214454882a90ea647121afc0e918d607cc5c8808d0882193490f87b10e1a1d4c154883910a22eec1af434988e60d2267cc449013e38a4164810703e20d5a639c2c106550a261448cd4920b24146394cdb9a8e20aa46ec61d11b933262be80f0998b04448c14ca79022216c6474ca58c6650a2650c80f0fd30a2c21787e8993b10fc9524c8f86660f0c99b4c7b8a0e4d82639c4330f5530f66af832a976311341a64b6b801200640974ae9a7c6502409746dfa7724fd4226817b08c63c848d793e309160fb427d8323064a451a1a6c45f07da1222153c8370fd20d3415340e981d230aa23ac58925b241621a4caff07c62ba2074c34901d238845d88dd116d60c7ca1d8beb08961b7c22b858925b2416423a8b911a7e34dc5fed2891b8d2f2e00d80151c192dae0578cb516d6344c5e58cff178a10c4225865f0dbe33e4362880122be471c6ed8b7d19b61ce46be4bb1869203a471080af01561cfc90e817d045a11bc146943b0896108c3a78bfd0e522a0a544d19f08962a225c4c44b08450d261a480e9089638fa5acc515284121de1df887686932e445ac8b89176230f47c58f1d085603a436f8348987b3e2c5ac8ca51c4230f21a4c34921792e266528f8b16b22e2261ecca717130c546fe4b599f1610ac07480af20262e246398b59198a0c546644b89885649645c490bd100a22c4647863b07ae30743248c9d022a1d7412e9183066631ec6504b89a4b230743248b890856115418a880310de30f28ccc2c90dfe1ae4397425d8862097449c5173a64a462a898c0b71b2d431e00d8015019132965c88e3f01d20c3471080af194a31cc65a842b0dbe2d646628cc999921b12652ce3f01d232947c5501381d21b7c71f4ca5994a115480950678e461ca46d74c1d88e205f48cf8c1d0f65404e218830d07ae11fc43788030d8a1b7c69b4ffb8032004c0664f8b9c42344271fce21287538ae21e9294983b1c8c60e4e2198564a7c0744e1f88b24cf2664c8070fca35b46644db5a36a35726d3d19f08460b2c656874f040a1a62416c44b0e5a050441648fd91fa33ba6c5c34107650d6619983589afb0c7c11584672351342e79a906701ca414a5accb59011e3312656c69500420d0a64bc0190016028a641c01901452ff638f87af0f6608143a58bfc9893112c36f4349869220025c4c43112722e22621c1e903d609fa619ce3f1a212df628785750ad5097608a825c969b080c04e82cc965b0c9421e8cf09547086c17142df88c610f424540e981d231aa084c13d02d903a66158b9105be03a408480af1b8a0fd46c8905285bf03a40848b2d1a2238846778aa3077e25ac436915f11f90a261df8cee81d302bc66a80e9021230cc621808d086a37146ee8f3316fa2d34a2b8d111092115c14482de988702bc66a8467015e3714624866b18864872624caff20a530ce0578cd5165a0c34046843502122df457fc3d707ba2bfa5bec90116f92f168cc8bca96fb2df40c38bbb821a2c6a5bec8011006457c4378b7d1afa115c5f54b7d97962bfc6858cff16bf02e46b04b4d87ae2f2a596c0e9108302ac1788f4682a718ec6d4410982a603a4615846108824ef207bc10901ed18368cf8c32868f11849de40e998d621040578c4901d2320c5d88c7308ae325c6e3915f068d0d268af945c85bf02340ba834881d3312470f8841015e0a2c0748b2d16b247ac5b5845d085e0b7c1a3c86d1b150b7e22e82df25c211ac5af40e9908231241458e1f086a02345a680b7068e18343ef80e88c1b117405b80af05be4b842358cac868f117405b808d086a05d41458b7d178a1ce4407886f0352194c300860d0f7e4ff42358801068e0b7c23f8cda969b0a2c70f80af17762f2c78e8b4c9b170f5c4b54ba788d64caa1a4cba710de25ac1a3834899e3117c9d64c4999e231245c84cf19c563292624c0af19aa32944208c4908ba2faa624cbdf05162f145be880f0e722fac9188653035121064208c6a96fb0a2c5e29238969b2f144378435187921065be8e1f015e0cac238866b10822d645a68b6b0516) (ReplayFast.packedGroup 6 0x47ae21080270e1a105416750b3806242ca8e2c42f2761291621a8a4480c7018c9e94f93888a3e4c91f8382a373094412190dc8033006409551b5886a063275bc255049e3ada8c8c9770eb2262a8c7c6bb0979451e22b8886a1cb02dc8dc50bd8022001c0504cf99d3233e472a4d138a9a344a69fcd3f1ca930f661e84b69da73b5c76884df1da536466c885c4a0d7111c3da5013882e103c1be4ff58032002c0524fb38a523cea7c5c0fd02553b261218ec69c5307a47144ec18ca21ed2717c43b24fd36ee04184228ecb11146dd433d867a1d926c7c17d1b1d30ae7c98198849309246154e2983da0b2a67bc62d0c5633da711c70d004d381e35884ba9bcf043c0b64c3d808a30f2611c4431845375e0ea81c9164137167278f030a523bb26dfc44711b21ed2171cdbf05c6038c0738e489b7f30cc74c42498492092c12a8ec284933b241248ee29b6f111491f837f06fa07a47c94da78c9e15426c8c8ef07012c8e0478b2293ab0c6418a89d49b170ce423583b09abf1ae49754d3f9d32037c7504b818eda0df2593c62f0c6218b45c047658eca4a1a2dcc5b926d12ab66de84710bda06ca54cd035054641aa0eec7a11095075e0eb8a9903ae2ab40e88b2683af07740eb4a99838a2a62699c6b70969344e35b8de69a23105c20783829a0b11ac3bf8d8a99f3035c723407380b201ca656c123034d2ca6048808d16510db61b68dbe994f0ce48034c6b95760f2c55e4bf598d6329c757824717e9329e635824d17e931ae75b8ee3048a2fd262dc6bb0edd30f6221803f0086236a619cea101ca391a617c41d08260e0a615cec11dae093476746f78d661bda5fcc24520652f7e05b89f2956b2ad45ef4bf18c5e18b467e4bef888a05ec5f5d19f1c5e108a5efcbdf06260c445f84bdf985e0c5c5fc4bcb8c5e18b43158d32978b19b49494b9186fe1d1c58ed31f1fe92ad618c831506362fba541c0111bad23f634a868b0f111836238860c908b1174443476ba7ea4ebc9dc474b877a122223ac10b108a4b340a242138c364f6410943f38c9248dc3d843498eba09720b5c13d1a82221a07dc3f3193903a6074876b069103a6074876b02d64a4a074c0e90e9603ec0b58db711fa455c23a48fd81d21d2c6af816b28751d2e07d816b0ed634446158beb156a3354635845707a625ac436915f16390d2695180ae82d71194074843f09161dac1a480e9087e03ec18692a302d50d263b589011c460ef49518beb1a7e2c6c6a580b90513040c6b0422d82f61d2a081c13d287903ee3b58a83187a0d245418c3308de03a40bd8dc508920a3421183310ed62fac5ef830d19aa03ec3de87bb0ca61ce46888ab511fa34fc1448427101e204c05c884f0fae33e45be8d3681f730cc237817b1b8a11241468423195a3354116830d17962fac3a78b91003203ec08192631c52381c96c85890f6e1cfc6dc8da70a321ad439486270c962f140e38d3f0172316a5e2cbc51a2634143af8fb2950f10fc9d643498ed60d245418bdf150d30f694980ae97bf03a4541943b27ea2404a1d8affa41e4f8a543d2931b2202bc8c74a83869203a421f929a8e97194493e45b788b6329a1a4c76b069202bc78e9292869303a45ef93f527721ad4226817b1f160d242db846f0f761bfc175874108461d2c54145b7987a03a21a4cf8b01d22f7c9fa93b90d6a1d1c6af832b069211bc226817b07ea1e0c1cd931d15050d260748bdf089a05ec7c58d5f065611bc8cf80e927ea4ee435a87470eea1de4328876b02f64a4c1a4919127c646bc390853f0b6e189c3338a871b5e2bfa7c5c0e917be4fd49dc844d08ca12241918325089a05ec1f693e3235e13ec8a34f1d88ca383271fc7410f112f7e5ef832328751af635e877097bf2f7ca1d4d4f8c96066a5efcd4f0ed603a421f8e2304ee0fbc9518bdf01d23de43cb8f7f26021dca711c0e9087e4f02708c3ed07de0d0a6d6d0c71b5a1a626f5c05b02b5353e3b580ce99cf21dc2114cb59f16516a62dd15720252bfe58d8cd519de2fac6a5833307860dea3b5c0e90ed6327441c943a9513080c9bc483988e205ec226946e8ed720e423880e902f61dac224919f24d650ea3b5c8390ed525f61d383f490ef0eac6a7434995fe0d2465a485d88a621da41cd21d01561b74238866b01d205ec21f8f211e8e50cc42083f307de20e40d092a087e7487421f8f2108e219ac0d983a71e8e02ac0bd8d4f08462cfc19283f681d3489407442e39c9e038476a42a992fa074c51b4117843a0b8c42e839281d30aa40748241022e0fcc6db943b189211d2524c053260e032a36bc0332515168e004937287e7045c94e82a8872f002400380ca856300dc036411781d2090405782a90b460ac419683f3051a11bca1d87a7089631242c492d91bd22a24211839b072e0d043dd92d50e821cfc3d887b318b6045c52442b18b4603a412080af07ee0aa436b82b10b460c8421e846501d209040578ce708460e6c90e87bb17be033c72a80371c7a085a673c2a90b460c840be8d5b286a2f7c6cb46d785520c8423280e9048237ac67386d70f762f7c06790bd1c211b5e074824119ce0aa4190846527e237ac7118e3f11f61b5c340867f0f12199c78e4f8b8032004c0644ce7855203a42d18deb064210f423282411f161ef43dd861f17be033c72a823d19ce42f647d86d526ad)))) (q (q (ReplayFast.packedGroup 6 0x1a443418731093a12644de476f8d221a0c398946b093a12644a380e90cc61dbc4bf89bda31215642fe8dec92ff1a44341873128d6005c00e86410cea17f47aa80cb01aa3eba3b7c00f004204ac34886830e621a5453186410cea17f47aa876f1fde45140c291908bfb50a4547449f8bfa1a44345897f093e19249eb82130e1a009c8e689d09337005c007946b00de2a7a4bfc68b0d06126c00b800f09324694074863f0bee293c9d8806f0de235d24a3c66d03aa25fa48ad1a501d117f633180e90d2219ac30a829708ca28f434185fd122a1cc4220894189160c344c28a71137a27b405c8a28922b003c24e8499003a02842ac45fd8d221a0c39993d723490a5e51e86910d06127424c9445237e0a5c6d386df0e62199c57f93f4852f511414b85ff288a05ec32591890cce17f214bd1bf087e05ec2328df91c22108c4a0801d0d2228f414b82f71e8e0baca2280e9087e17e448a866728ee1194480848707de1f0c4a34941a88a03a400e8691147a05ec232843f1c22108c14b82f71e8e270417591bf001e02946fc86830e66192c2f9819d122a041c543848727720ef450a867111a61fe44a0899b02d938468df8df91c221a4434591cd86461d0a708c46500421a546fc8e11090946fea2280e90b1246fc2a393b9234b1f0c5474a3d947a47348d249cf9c22273a8e6c4650d221a2c3a183212399469651e944514393ece9fa85c127c537e634586830936005c00784991bf135be1928d6e92c7258c0ec8910943b28740744a3d8d221a2c4c28fb301d218c40ea87c3151e112c3a18a710cae51744688803113231241468985001e00740518a5f011e1b146d4842b0e1a51bc51e4fb38d221a2c3a18a71002e00747d98a63019646927d9c6910d06003c24c801d0c82190c33a80a314be1cbca248fb2a34b298c9d889bd286246927d9d0711f6642126fcc6f31bf1127e24e8499093e05242dc9478831b10d4150818ca90f11042435485a32606a2930c32124c1520e3488683093a1264a358553028a52063268730a8df0c841674485887e1212512d46f01d128763e38a3c936718c4512499b9366287409e899aa267229ca2e49158392076c48a49778c6218ac4bb51238932448c78084df1dd9448e24d849922465104899541d981a043c9d54fd98ce22ec644e88d494fb22646b24a7588961eca531c17d1fb128960e88a24945318c40ea88f2942b18bc3168a629383195c32c89ac928f29d44a38a29142a29f44e0865702220dd2512c671114e358a4ffc1230ce11b7e0bd864f231108ee086816c81935204624823b0dbe2ec400b801d01921a4414b844d02f600844de8a2513fe02dca41929102b250744a0548380421a541a1943588ca108a5d8d481176208ea5ddc45d177508ee624868b0d06005c00783290476327403686f313a2005c00e80c9286a0b4aa40d3b90d221a0c9ca873293f302dc4fc547f92724e642d5547d8516030c1c6547b889a06721bfc43b06fd51e632485c486f70ccc1e2877b06f551de0bd86512311355e4138d5686ff0ce41f4837ea8eb0ce41f4845f076151ce5be91c7100151c6a0f8e9aa8df15ec53845518d221a0c24e84990aa2154c1608730a4ff0744087927ea8bf04d40db80ad01d551760ea8670a8af03347a354118c86127424f9410a89b032c29951b18c864ec26aaced901c2394254fd1b1153e3552a24c00f003a261405181d3147a46de19091b6a88b05eca22541182fa5042a22c645276150d64de80b713fd50c64de81bb130950a652f871513d946ce23191b2a4c3118493052538d4a494aa0cc29f1af1505e14f9372a823199431349b3827604fc4d954078c2a48c20ffc03103fd262e2a391ae92ff25fc3e1898aa7e31904a0353d98c82028a4d2c0b913494f4e34586830de14ea619c844327514f2623681b2a677023c99d53c1900a22c42d453bd8aea29c29d8c66323110e862d284aa873b0e741d046878cfa1a1c3994b378222043459b4b33980a2ccc0878ab8a75f015c86253ad8d421bb26c2c5251b093ee63518fb8a743198c2c5538380624dda8c2c64326d12426022890923094df602a806ca4b7012c2af92789f7300ac92d42ef870e171c17748e583b619c23aac0411f711c5e47287550e2d486e90d9274a4b714a492d46798f5219e22f3c5e725e94de6867858322794dce369824302f245ac6bc536988821ec29abc05704c601c2929c29f24a54d16024824b05ae11da99ec057006e096403853379016510a999c6750bb54cb621f8194a4ef137429186a324ee000492d532b8f2e3a8a98fc10f1726303298dc1d30d8945ee332846303650dd609d923b078635020ffc6ab03fd04761ba811c908f110c8bd922d0e850c7602882d9201e211c18e531980a601ba93ac6d324e92796294802b13ca1c6a983c2a31d494c063d48ebca5db319c38a8d30a5d7117405b865901dd4b6621d9013090d4b5658992a3959e024c55241ff83fe12aa950c03526414a560099418a52710f49c152898876404c244527f831249ae4538670a4bb11043d752598c5619548c1937d0ce1236e221820111b536c6221841d1b6149568bc9325034d48e623787baa44b1b64268470b8e421c2a8f1c0c323c53c7e31d94449c1f3c7c707455b8496156a8a3c1c3228d480e21f8f209b330a546cc425b805a096a6b1c4311ac5) (ReplayFast.packedGroup 6 0x33ac5798af494431184191915c855728841558b33118a33ba599caf51a822f1c0e482ab235e02249f181070cb24fd43a993b90e1a194421f846518be4e5424583df16660ef4622830d195e47144074b3394422ccc8728ced18fa199c9f3838d947a1ef2155ccf308ca0e346728da7087e19140cc92f7091612246a08bc702f648cc3f58d7515ea4fcc98a8c7d038202dc1558f79188a1e5c15984fb1efd0e36674838d1b4f1f0c677438da2ae10fc327819908ca122c6a08bc7071a31f46bac43f09160c8c244817b24660bac1b783f6871b02e4622830d05162bd40e0838d0e7248ca155c715055535066a08a21195a33bc6898463087e122c6e88e20995b10fc32292f7195a06626a0c43f28c124be8b29433125d344e3e18cf29a0b1e043be8698994b490c6754835a82a002c91a42ab886e1914188828b144246f421f819901120aac41a8cad178e32940e08af4995b45ec52a873c994b02dc23292e09857023463693fe97df15ec6744a63a306298c44340c9851a0c048ce80c905912bce0e18bef101e0f8c3e28cf315e62d84215941c95e728842268ab908de2bcc63e4bef8386200c44c88af1b3e2d845f787c519e52fbe9f291af27c64fd49dc85710112151c08387530e1a32946724beb8cc611943de4b638cce1ee259bc66523ea003c0d94b339ac202e46744aff8386115c6a081a695ef111c3d84af3a15633a255cc6630c861ef451e87be951f478c8554a718c6e0454a3f4a67827a2bca531c8b11021297e1d18dcc858b0ae4162842294ab01f401d800e949f190c332844d03324bdca0491f5036601f40074a3d8dba1ecc37f813294630a348d4840f0595289601691c1103a36cc9c14a1d80be47b250ac1bb28851d5e32c8cad0ce11a9e35384911af207f43ab870e93f3329c3c449ed807e344c25e86bb0f69279638080810a31003e007916693a3003c61549c1801e36da4dec00f1f2526b60078dbe934b003c91f499b801e2faa4c8c00f17dd0fce00783f29317003c833414f801e053a4c2c00f1b711cde007873692ef003c71a4971801e38b2367c00f0d9d25360078e38928f003c6d7492f801e28c2134c00f04d10556007815491b3003c46c411f801e047a493c00f27352456007928291fb003c91b48c5801e2312099c00f02651a6600786988047003c01146f784e21bda263c6d300a2131c9d647f3a2ee2bdc0e68b62876b00e425b42378fe60ed411b44c981f200d4264489b863e01c2413ccd7187e1c54663476f806a48d234ad3dd271a3302348c40f0331062608781888d17003c16782cb00fa479a0c7c4390126063a2f7ce9b1ce2058c743455f8abe2af41eb8ab88abf0f741f18c02852f2cdc59940c9801e1ae4493402180164b9200ec00f1a0a36e200bc8b11135003e0648a1d0192003c3b782970155003e14b8017003a198c345863f0c8219d4322800f0abe02ac065400f8042003c095801d014625c4533892f0bde29522afc2970abd1a2e14b899127611a0e33187b88bfb490c2fc453388d61efa24dc66b2461032624d80c9129a03a49ca91a48937126c7a38297093611940be8dbd14c614cc00b8e088a67032421e82970d16008400b800f0d2a0c84299828d122a108c1d4834326624634413854f2515126e0648297002e0074a26894d12ee03a42fe8297093648c423280c9087a253407486150c3e199c47e929d09120e6c8d28423056a1eca24dc68b0d221a543418dad052e126c8408f81128e42524bbc779052e12624a0c465290d245623083212351154e828909505ba3e02064c94d01d2154c48a8441019215c414b846501562502488c3e918bd1b7e083818a8bfb076c0ea89108ac310d46064553922a194421f80c90d221a0c3d9898b0e65127e6a98422849f45d424f824f04a2090c86d449f8bfa09146e0449d9e7240e4151907a893311943dd40c992ee127c4bb800f003a028436f86670aa637e424e89770932369c34886830e620a5c34593f50192118419187bb150e47fa2afc55f0ac2421c2b18f768abf0a5c2b0855d0abe3df22a9ca4f0aa64f4c4c291228aa725dc00b948326c23e4224fc49d0932154c24f8144930b2534074857714e125fe0e88c0c922b253448a49778d221a0c399894d052e2454a0393d692c711848dd46a38d4627924acc4e11dd5158614b849b20f23dd42b0907c929b0a5c91949478ac627e44d6472f80ea3b2476a45fda1a2091c875451d8b1e043c28e884c8aa314942918f3e852f0a5c51282970ae217f49f893e50aa117f614b93bd14bd17be047810f1e45154634886830e1a1cbc3208551004e4ec214bc2970bfa17bc50e876fa88a25322f7c5ef147a003c00e876f288a2564050894692b3190c8d884150f651dbe14b8a1c8bfb0a5c50e85fd14c628f4007801d288a50449ec89468bfb298c2f78297147a003c00e8a1d288a18fca0886410cea028ca2585fd1eaa3fbc0c289628bdf28f434886830e62127c5318733052e2874386868b0936005c0078499003a46c49f2802703f63e142c189591c86365c4d285ee893f1a4434194810e650a5e24f8297147a1a44341849d093251ac3b78977103246c439991cb133525de51e8297093e03a44bb89ed130a25fc40188d114e2195ca2e497fa7fe26123b7d46b0ede24544a3c6910d061cc433189470c8219d42fe9084928f)) (q (ReplayFast.packedGroup 6 0x37c40f681ef084606447e8834f12cd121600d800d002a27041a581e9208241b46f881ed03de11a421181911fa20d3c50283e312350d06068824104521a1434b838707d60fb41a0848512321dc44a1940308d225440f49041001a006c05081ed02f607bc21181911fa200b482f81eb209e07a482086930d1a1a1400a91d120fe4324414881d24a638224a1c0d10d0a1a5c1f589190ee2121400d83ed002a250c23380cb03da07ac180895184ea3a9a4a1c1eb209e431c7bf892b0656417a495c9d505ae27ca48cc00d003608a406883eb07da0d04050817b089a11ac8cf4485801a006c11480d107d60fb41a080a10ea64fd406883eb07da259c1b5c75b15150d06342869706d646bc3b88f41068227643ad89ee86831a1434b87711e8212143ad8341147d1b8e48d875b12850dae006801f02523c8c193848506d60d044914485868228121b5c10d12be0d0618c836b1e650c9e4ec8919021a2542068c9e9045207b40f786e301a235ec19389cb08be108c220843b12ad0c9e114834101a23cd46bd86e30d1a1a1434b81ef08e60c64799832708ce1b3c54c8447140d034637183410d1a1a140f5800d03da005434b81ef03d2006c050817b01a240d4242834b064e119c36783b31322064422689c91f8a0d5495a906c890b414c18c89cb08be1212068c00d003602840bd86e306821a3434281ed002a1a5c0f781e91256272c18c89d32066271406884670d9e26440c889c9069e3f0a4e2c00d03da005400d846913222a62068c9c5218e03444c649d3801a006c050892b13960c9c0bd89d3088a2a661eb89c893a7119c8cf492b88be4f0a371c3410452003400d83170dc602840bd892b1bf20cba495cbf91c211b8e0f581e91e5e3cc41228f34868308a43718d7b06820c5c7108e39065d0d0611486e31af60d0434686850d2e07bc4e284670d9e24ac22089cb063231824bcc10d1e4524ae4e9897907d224aa4bcc2290dc6255e4e489d30d0a1a5c3b8875b1e811b8e006801b01420d2c371844d12f2255a503c7c513a527363ad904092f3003400d80a106960c5c1978e2092cf28143e28a108dc7003400d80a1069605ec34686850d2e07bc4b383171c421b8c193496782f60d0434686850d2e07bc4e286e388ce1b3a1a5c17b1bf10d06114800d03da07bc00d82d506220d04050817b0696117c21f84228697003400d822905aa0c441a080a102f60a2c1de81ed03de0c9c7108dd91bba272c214845512d621b4432900703d240cc0c884451f860d2c4e443419af63ccc71c8326845302241a089e9012208a44e186e3235e10fc4abc9d312571f144e54229925627a40468229011211ac4b3919f139a255c21f89f312f23d1c4c9845712d621b48af8dc713ed273649589e9062225e47a389cd07da390c05b89a9817626a24e6cf4708d607ac00a801f03de0ecc1d8878502b525e600a801b0199259e1a98ddf04ea356a495c46713d20234044868503d607b40f4892b0e220c0c8d691af130124ae4f4808d012208a41a080890d261a140f4892b12ce02b47a3832f12da46bc3988a9904ea3b224b3c901045227a44b3808d01121a4c3428015003e1cc48d78979139a3d1c0ad89491b7e04f47b149cd802a006c42080ca92cf119c00a81e900362a644b380cb05e238724b3cf6b05463dea495c323138610fc3714229845227a224ec91907c6276a114c3bd068207ac0f789cd07660ec411481e91ce2003400a849d00de3b2224ec1ed03de07a4256849d08451c4626c903f053a417226cc2a3054240ca256cdd5054637b224ec4db011a024404481eb002a07a400d8f5512562604222843f12ce12b426c849d140e0a8c8188f6b206e3d7c775871110f20dc2775c94314220f5451f4a0783d600540f4801b207e3dec82690751ebe21e468e4967801a007c32788f49257259c4958445087e281c1ea8a2a84530ef44e68e71011a1a4c34280150e623d54114919e9d934c1c74a4e71811a036473886930d0a07b40f784231eaa1cc4006801503d23bac1518e951d9201d27aac447089a11044ad8dbf07aa257a775c00d002a3a948428ec98a0e01ba738c17d02f625b64a480b912d9383e00a8173233d27360488341011207ac006801503d2103c22f846908ce431c371832b04fa310c707850900dd1b8e04489c30dc62732721c32b1edd38d6233832a9c5b103c1d84e098e6242421a0ce09068137e622f843f233d0d064f4831706823884708434193d20d04120800d002a38b21a0c241001a005403683411c6a117c2418d5b233d0d06046808907d237e41a0895e9c73117c241919e9c6b09041fd4e2d80da3a6a710c1e903d6412c96e8e989c2307ac0f49035208e090c8294e09848207ac006801503d201b4a0f4bf983d607a45fc90449bf311cc18d8241001a00540368dc1865e3a621a0c445235e4bdc1a080ae9b7f2434046891886831f1c3e18a3e860f251c90840c988ce0a34183817b0892108c19f83410192025404c80229b7315ec6314db78cda45345894db38af62f82008c011000e028a6d7c4630cca50cc8bd873d02fa110440c91c90912380c24f4da78f4218d44254d7588da47d26a0d4730d891c2e32d8579098215b214ac2950e1533be6e3857b25ad2c4618a8b1085572bcc67782ab0f8e3372599c46d166d2bce1558cdd0f8a33cc41c8bc71f66) (q (ReplayFast.packedGroup 6 0x29b422b842b17fa0d04677401581a626744af801f0426005400d80b30322032c9268a2c8de72644863801f01a6084c059815913023c6c371c08f0683023437142a9803e03a2109c2a903be4fea0f5c46f0845034e1a089430882007c0698461233e07ac109878683d7034c44d80a90646003400d80a1088211848cf868d0d0a07ac0f48dd51af6270c379942491371184190895a81a7007c074846501a51b8e52d8c4913d1084e0ea81c91291034e220919f0c36250c863800d002a4f5c109848b09121c340698275138e375c898898c890b023c4c343b3a77202ca1beca39137227f418a898683f70c4405d8a2882b3255c4dc406d88621b1200fc06d132611bc036801f089a1b8a00fc93d00da264c23581fb27720df42268643003e00540ac891f218e11cc57989b913fa04ec4ab83151ed23d9c1fa8c7328a90df69fa806c868311944c941fb80da264c2328a388323023404789db189228aa098c6630f7d0346006801b061a26d41938951014501b605986930d1a07b40f7866300da119422092311232108c0fd874304260c8c70a406d80da198c1d984850d1a003400f8697068207ec22580d10f1217c4098837d03220fd47e241fb80da198c1d993e501661214321868d0d0a003434b87b30f622b240fd8775113617c49f4406d8cc60ecc9f280b3090a190c346800d03da1a5c22387b3159207ec03683411136106c4fc85f50bba46ac2c3489b8cc6005400d80cb0d261a3400681ed03de108c70787bf153e378c6bd8d970e86263c963896d13ea226c4ee406d801a07b400a81ef08ca3c74211806d153d26d60f681e9061a2464193844b059124660f681e908820b2405444859286246434686970dc6487422585e90f121214068494382fa250a4d4c9a9133a077c4da49a98392071c51b49978afe296a4c3c2a1016e464a48fc3e30796247a4bcc6650365136626c8f2f053e3cca4b3c6592475253e187847e8dc705f43714931828e2ce2491c45514890b7609d931e85b70b7416d90d2923702340c3490d8f8a2a2a371c471233d0df61be890d12610df61be892314111276328947a864f127451c41918322280c50b83d5123d0a8632c81c921c902a623280a882e716c429e40a9801a07b400a81ef00360a8422089930846009c0b9870d243e02a2150c6850d2e0c9c4f48967087610fc3b8800d03d2006c150894f0dc61ea40f48a11130e04340e6891a85430284150496783da07bc4b3842292e707347e8494f801a007c09442a1929e0a8c15090ae929f3d2414f8f4e92373f0c14f8fbe922f3af448d8eda8e23138c8514327804e467c21f843b001a007c00d80a112e626a44cb8129064e1c444e1894f139225e448b4327803e003409481eb03d20c5c1938e6b048639b24cbc711001a00540364711887e003400d80a1132e10fc21d800d003e07a49408f3f1f9e1c4419349a98d261a14398905c92e7009c8cf843b087e003400d80a10d0a1a5c3b8899712e603841b58f58932f1a4c342873092e71a1434b877106d6442a4b3c00d002a006c0bd80a102e5256e0f681ef087a38a4711842286d70dac50649518e5a112c714494388c611048cf491b84863b32486c91b022a2432495c1691ccd248e08689729233199400a801b262e06cc23680cc890b24642428922923307640e6895e87671a4c34683b2890b074c48643b38f7a0ecc3dc4341868212144ce449d863227a2242c1d312910ece237874286fb043c088895a8697197409e8afe8167003400d80a1189202ca1a0c1c70376257a114c6330a1e40420c8c19107860efc491419192360f2450240d18d261a14006801503de07a400d822901a20d042428753069606441be89c1088e10ec0508f2f1e6a1cc479f849d053e3ccc13c879b1e7906465068485068208a40f483451256259c0c881eb001a007c0f785f3025e250c20783b30bd20ec20c8c00d003607a41148341090a259c050834b01a224ac00a801f1232056c23489930a0e142c621895102f600540f4801b019a01a41a883550322467a4c9c17b089a467a4c8c0150036515a48cc341090a07a40f581ef07624ab4234891892cf3cbc1a88f3492570d2c006801500dd246686389191256255e05b80b913ed24ae0f48341090a07ac0f792ad218e24644d4899292333dc41a88f6a869708a472380d1068212143a9800d002a006c05089c1141a07a40f5827d001a006c050891912a20d2c49549518eb605ec34686850d2e07bc0f48467064628fc1eb90350d9e0d540c8c1911f8924660bd844d06962462242c46b0909250e006801b01423e24052492b83d607a4195827c890b12141a080d1048208a434281eb001a07b434b81ef03d2006c1c383b3076224ac0508f2f1e6235ec79a92bb0b3e17042de8f231e6e3c9c3558dc91036208c8b4887d21924ddc79c84db0bd924ae0f5834103de0ecc0bd8685001a07b400a81ef00362644211844d256912161a08229001a07b400a81ef03d2006c7a08df120da4104050834b1382121482f892b084606447e8834f13b20c64502492b83d6413c2348467218e24ac7bf4485801a006c1148f4101420d2c6f88485089a246671a919e890b006c0068341002a08a47a080a113820d2c83684851232119c8638f7f12860f5c5ef899c9287265c05b89f09233006c006801513820d2c0f4904120da) (ReplayFast.packedGroup 6 0x9cc25443718cb600c434f91c1103a365417988c70a1e18cc2c783710fce184a177c031048e220c445881d0bc6231c6448299201908960169077006204648478247098d0466754850b0df23aa408c822520a1058602d816119690a7682890950aa63c52139c82310fa3e0c68e41198232099c75441199d5209cc7a181191f020a7406c908a853b255c06b9060823309cc7a1802d20ee37d43f890430d561b6c08c8fd315561e34830909501ca422c28486f5000a14a438d88e910fa4b9c1d0909684e700cc285932083f33cb484a411992be3aa2016c02d023207e2112c27904e6418400f9042823304642808ea883f32b548474119805a40b484b879b005a046482185bf219d04668378119044a07e48284225a0de046400f906104ea3aa20fcc2631d51046603b8ea8805b00b4837811900e31e74847404b8bce4012016cea9005a41842809310808b4774828402d805a410c754850100963e04029804500e204648478ea925e2425c016904304de12920b0c0cd035a36ea05fc79d20dd00b60258f8102323f4c01680bf1d5103d603e923c817f007c828908f04a200e405f881d11c203d484086c703f24eb483784db04c6484a07ac05d071d02fe1288c3b118e494c7a18299000a1534974404b8232423c02590430d42094405f8ea909d613f4840908b12a24be447140bf8096410c08c908f1fa600b4754801f20a2035c7a180bf23ba420205fc039003e4144128854b000a494c40d925712a2422c05f93570d7603d2025c6bf008a04648478df51d52089412c80571212058484086e1009642542b1933d09b649e406b88851e8623b45a586cb0009089675486bf0232423c8288bd1105e2224112908112a2422c27e80bf05dd0896275822520de04640fc908e844b09bc0394119823241841128f81053a422c84982ef81ae3d0a14ec2251f02046406f9060823313fc08c8ea8844b08940298ea8844b089482184ff219e16f484b829d04e21e64837429d89fe1be2112c22520a20a745738ea8853b140c7544225803e4184112908f1d52014c13c8f9481eb03d483742259d52014c2808039003e4184038827520de07e697880f58f36425a00fcea901ea420400f9077007213ac02c806e803f07e400f908a83f307e47c08ea901ea42041218225212a480426d84f71b0a423c7a186c91f0d08960fc8f811d5203d484082430d9a08946c28f4300663e1c84784f70715089607a90811d52016426d84e323ee423a00fc1f91f0200c475480f52102090c1088831211e0894463881b22d2007c114c3e72009089614c829f053a00147a1854725d107e607a90811d52016406b8f430066037c84584f100dd046e418909481eb3aa40fc84db09aa1b4c028824301ea41dc01886ab09ba422c96e906f023620a440e90bb24a635e47ad8f43000a0a6484b85470d0e45ba08dc22502f242d416a8f81200a014c9c2923481eb135435881f909b600e425d859f048648d496e92f115aa401483790971fa600b407a8165023507e626a830d03e23aa40fc908b0a1208a483b8a012126001416684d918a108a626a8ea903f2422c28484bf048608a4177906f0b4309ec03b44d59d52423c2d086d303f2422c4cb84d48b43423c369824309b6138426f8ea9211641dc26a803900de30ec029881b1f0245a40bc44d5a11e3d0c26a84db09be3aa483b80330a8a01bc0088d472292192c22485bf033113567a18ea90d421b4c121930f099345a484e8bd11f0107e636982430b423e040fc908f0d42238c4cb88df213a3d0a0fcc2430b423e0402980e51e8600cc84e881b10f242cc83b85030a963e54002827b0d4a494c14f906f005a07e47e98351205a425a177c2271fa6372440d882324ae21f493a82f30b8e167c2fd42278da6014426488291106089c17792748717135491a8229a1024b7480286ab048637cc6fb906f11924c8c1c588292436470440e85c90b960bcc68e941925c615d411444a58f3641ba001c5230dfa1b0c271869f0922157439d9277213e34742528883000600bc82187171fa6455484b473b8aba1bf443c88eb0e7526e60408539216d26d62268ec093531abc35687ac897312e425d85418a8214d42d88626933b002c003815e932f0944719499388de1ef20fdc57b03f524c622d8930831318dc0c4418f8c76063a4c8c17d270d0e8601783a0931f138ca20438d8cb20e324c6c03526f9261e4c98a4e92db073c6cf495f8a164a824adc263275d255e13c8e4092a3138492d494d88564c6a4a4c4191299250e1558b608a7f14fc4f2483189e220c2153c42f054d247ea198e309233196c8ef438987fe0e22486c46f24f5226e6998c3c90d711144e8485d884e21723c3c3d11c4d1bce1e88e3a8dc711c49b644378cb647521d9c43710d50e360e48d6886fb19ac556434188be2a1a193c45b191d0aa62258c1c852b199c90b82951a09084e3338d050f7907be33381ed888211940c8c38d2461034e61880fa81a307b40f794348167243451c401f809a403c84a92ef2119005600a899308e2007c00a91af01d202244c980d3135211bc0599157132e0df2059c0d3002a46bc1d9899308de31cc863801f13520c9c0ac8f6e802b2604006801b03da1bcc00a846d03de05f4211844b0142034c00f821301a221043718f32802b0aa4069801f0426034400a89b91302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfda006c00d032107b600681ec83df00340f74213801a084a14ac00d05290c1e0068a5485f3003418342f3801a3412177c00d14790b1e0068b328583003459b429d801a2ae2064c00d019109ce006892e84b300346564255801a1a2a00ec00d0039003e006800e849b00344de424b801a26b211ec00d07e508b6006822c847300344c5414f801a053a114c00d1309089e0068736844b00344bb41f9801a251a0f4c00d24f9055600681548327003446c411f801a047a0acc00d124d053600688cc8267003447e4131801a231208dc00d0265046600686988047003401140d985e61aac58240d7a6721ec2059c31503a62a5200ac66527d9003600680150165034631f85fa815324041fc400d801a4a7405440bf838648ea026c09322e2354200dc443194d003600a80b3001a02fc4c081cd1279003600a80b3002a1a1400686970036013421d843f087a0dac3b88981014227a40468f40809b0054349868d0d0a1a5c068817d0836035c1908dad02b2013206bc17b0d261a1400681e900361cc405089e9095a35ea05fc17b087e0342038c46f026101366cb919e809711b45c44045840a1c7a016d39f04721ee2014c20b1349007e142803704fd000e08c908f017e0464847802d20ee000c75484df2102016426d9311105641847a1938b2086007c82886e701ae0e147c040039d520114026804b000a0364830800320a2007c821803703d2046484786c9005200b483b85bb0236156c7a190811f0201f429d82c700b24ba495b854f10d5012e08c908f0006414436480d920c200a4022802d20ee1a7c376934511c2237c7c091c100a63ee47a1909d00fa4204278908b213e00049a0847680070464847804500061b1c0384003800600a4022802d20ee0464847869f0dda428c46f851b24ae012c84585230b7600147a184f5210225447c08f8725d20b1c82140038232423c0169077005600bc0188f431fa6410c12c91551696425c002800309490366014802d20ee0464847869f01b20014025908b0a46053437687110b76237c012802f00623d0c8b48fd320860aec1358859131a0dcc802906f160e3e5c828414d8232423c36486c303f2414206cc045009a152482180d9212a3cb482882730232423c364802d20ee00a4022814d212e06f47e984f5210225441138f81261a4c520a6c6ff005a41dc01886b5005200b483b8119211e1a7c85185bb0a363d0c160873281b300b483b8549208600a40228119211e1a7c36186ed11be495c025908b0b763d0c7c38f81219601c2025c507008900a6754804b000a08948288045032642541208119211e00b483b80570452410c128825320c241bc27a85072102422c0a6855d1e8600a406c88791f02495c176927914be013c8024229809600141129051048204648478df50a922d2c35c80371abe41847a1821709da0ae412a906f28720e7406b8dcd05f23e02112c119211e091c1258ea92086152483041938232423c0c99061044a41441238ea90a92410a112c19320c23cb47544193848204648478df50496094412a8ea920a2410c837803709da08f2025c2410232423c016907700964184125825104aa3aa4828904320de000c7a180d70d463e043c69094800701146fa8079047a4254001807189ea4202001c04500060136283908a80070464847802d000641da025c241008a00b483b8119211e1a7c0259051048e0934754904320de00dc24784f50a0e235c84b908121163e04291895101b2220c7a191c105764b341d083731fa5012e1208045005a41dc08c908f1d523cb427a8507212a4204001908a808b3aa401690770232423c02290810d8e3e3c860802d20ee012c8288057009a43147e98f8f0232423c34f91c118ae425c038906f091e2afc5129042809b012c8288119211e098c05f4045808a012e08c908f00960934837824b26224182025c193000a0464847802d20ee1a7c02590430a92418402690810236422c36485870a36151c7a1802b2145046e08c908f0d9200b483b869f11c6237c2dd84c91e8501360259043032600142a49061023601347c0411b805a41dc08c908f0d3e156c024908b1102046a026c04b2086064c002854920c20464847802d20ee1a7c90090951102013411441938096410c01b8119211e1b2401690770d3e1bb446f916903264204039826f20de2c1c91a9004832700b483b8119211e1b2434f86ed11c247047dc8f4311be495c8b48051191249e484e80bb1f01012e025807680e30464038404b8232423c00f9061044a42040c9882904ea41bc583804a832708948408059005a41dc0188119211e091c6fa91c1103a3654463851b05320bbc46f9169066a001439a868709ae0a748458b0b1e8600cc05280a701024f8c0c985da853b086c41883851f02012414e43358232423c123802d20ee1a7c018881d03fa231c8e082f31b2a007c36481e50922427c38785290d4e164419a87e70e890bbe08c908f0d9200b4934907684e700b483b8119211e091c3649214844b007c830802d20ee00c408c908f048e1a7c112827520de09cc441888b103a178c0fe83c5219109ce93a85c70232423c00f9061048e00b483b822504ea41bc36492650232423c8648b07070e20d4802422580a2007c830802d20ee00c408c908f048e37cc6fb822521160bbc93c927506e220a464482d50652) (ReplayFast.packedGroup 6 0x17c405f8491092a290c4948a4b0c66005c52884bf09ae2594459864b2379005e31984fd0922125c24a8819230a1c343a9801689b302fc07884d90d16290a26cc0f10afa15e452940f18be229e407884d9097e24fa26cc0f109922a3445a880b01e2312449f81cd0ac227aa264c63709fa124424b85a90b4e043c3a99185128903c607884fd017e25942648563111e22bc26b81311311135e248849709b1132605f80f112ca15e44b740f18c82198434984c909fa19049a78107237a022412c80bf0922125c26b85a9094a18043a99185137e29444a281c10eba158c0788a13111a0c348af915b2476289a26bc8ad238e13f412c86410cc219dc9f08a73137e197c26b44c989fa19049a7810704b2124424b86350b5222cc44993b30ac618d405f93bb134605dc2648a468d2715c433b468da61a17a490e44fd8a1228ea264c4970926125427e80b90cbe1024264468b8aea291a342c5150231192e44e80890a59153e24b84930a9d178e3ae84a48a13178c2848a5c8997132c378437d9e8e48041be4613a7c24f922f1c6410cc6178c3e28677151a15c462489eb06324f844c181d3011a03c22f1c0bf1499176e53b8a650af2196c24b8493092a158c44691c7116e159c56c85d0858f112440480950332026416344fd817213f21f9c3f32295158e248849309c9142605f851b0a12158a2e4d09b0b5103c6248849301e2139444887e2802f14ac00b85a68b5b15c49f245498cba135491591468a13161c9f244ff88de0a7205fc549017e14242b8858314ba13fc4c18471130e158e3e28a8c817f158c2fa85f70b9214240e980bf092e16b44a28933122611c414e8447123a172e3ae8a708b5b14240e9842b017e125c24985cb14f626bc53b86430cc611c414e87bd0552111c3bc89e7141602340868187100222dc2d685ce8b97124424b8637021e4f044b645c98ac617dc2fa8509017e125c24985c9129626c448989bf03b20f8c22684eb053a2664228846f027e1dec4ca85d5062a230443a886108fe0ffc3c345c9892200544ba890f131207641f184710c860a741548425088e254c4ae83190eba044425288b510ea1f6c2d7d3b708fd16b632d8a648ac71f14284455d8c7a18dc53d454f87e622e42e844bf8c7a124424b84be8a1314242a7855d12c2124424b85f50bee28d451989250c6e073408785a9116a1ffc40586f313c6303450c8a41084a13aa2aec0bf0a12153c00a899e8a9f02fc2488497092604c45f587790a9e1fac2fb86290c8a25d42fa894b12f645ec09a85d5116e26243ac88ad0b4d156e9cc8c0c8a9f153c5f58779017e1fac2fb86410bea156c09a930d135e269c4898553039a4cdc45a455b892e124c2ad855314ae29dc49985d5039a22e440194428ab7125c24988ad116a22dc40585d514b224d40e694428aa718f424884970eb2169a2a7cbeb0ef204c405f8491092e124c4df917b0fd617dc09a862914f617d454089450baa043c45c88af0b5112fe3ac81cd097e278a2a6c6430ced152e45b88ac8a7717d46d745098a1228ec53792330e72160c2b880bf0926125429d89a714c2096439e87a112d202b40ba863d0ad2229440183f30cb629642f8892d14ae07344f1453ba4661ce42b880bf0922124c24a853b0c76023c2968897238e15a4056873d137514ee29d8549817e26ea29dc259130514260988a3a8a07113414e44ff892212544a6863b267513f624984950cbe47946e344f794f2049450744f182ee125c24a865d109622e426a44ed902e371a26bc493092a02e42b344c9a60a219a25fd36f100902fe0bb85f50bee02fc49a8933099219744988921097e251431a84d6897f19740bb8497092613c42e788b9097e18dc276890e89e31de44d040bf8bea124424b80bf115e29fc32e84d51182205c8a384f109ee04c427e89610c6e043c2d444fd8cba13544608817089a0a7422881c1110d13de27885f50bee29fc32e84d51182205c8a38131146513c62fa85f7017e29fc32e84f10c5213f453d863909ee295a27ec62902ee125c24a8da70c66298427bc5830fd513c632e84d51182205c8a388af02ee124424b83f30f42102453d8a41110e16a40dc810726b6262226cc7590c6a169a05fc5f70bea203c45c84d90c02135453b86350c6e2a044bd844d026228d405f84eb143513662fb85f509b2197c32e8a6889b322e4407817709aa29dc26b8a8109b222d44058131146a25b405f897b143613b622684eb88d60a7226cc491092e16a4083810f27c625ea26bc491092e12543d0875926de21a226ac497092604f42e844c9892e124c49a89330cba132445c85cf27461de44d08920899305dc2488497092a22bc6d38945097e18dc48793e3020e071c25289250ea6461225fc495092e369c4a28643115e12442d387530eba2bdc48e44bb87d250fa256c3d902e112a621d9270894b16b430185ae891f123c05d80b717c1123e64c80b917650db615b836c882f05bca1580f087e7125424b884a87cf0f2c1e883c515bd0ece32187b48743404ca1f412b8076320c095439d863e21221c7c665029e06ca1c5c5431a65036601880d886e30c441458f65107a0eca006c46508821934006436b804604a409780951a9d0cd620b91a2822b0cd41b58a9b022a2c221b5c10d02222dca19acb5315c2043c65e404985ae01241104191874e)) (q (ReplayFast.packedGroup 6 0x1dc5fa40ef8f8a03ba34bcd3d1b8e2fa2163c645058d19ee22188db065a0b3a323cdb1108d005e00b867a8aaf005c3e84495802e1f3a0c7c449092903be0778b1881db023c0dd80ec81df1a5c6868593031e2e3c0e680ef0c8e48cc5f587410aae17dc5f48d3d1a8a197c05c89e3021e2004402915f0ff2376c0d2945919da04d461486a186460fb4678841113ad155e0e68d2517d234f405c85790aae2fa4230843d20760c8414683bd0d42043466985d922b60fbc013815d19da47fc03b87a902763a422abcc690aae360a323c4610c82199439e917b018e19dc2c185fb24662fac4208741091a0e9c905815f123e481408085350b89155e04686a281df063c5c785930c8e19040e6923317d61b74a1093290e0a03bc2c1855717d202243f6880122be328c8558d3c81df2fac9199421281a073431e8be90d26328c69e8d2508ba197c8558579101e03bc401830d1aba456c66946478c8205f433284630e7a45ec85c8dfb010a2a0c33b85830bf619049198beb0f06189c0a485b9265216c4323440b8e1a36a20c7cb8f039a10e42c9818f1a6a48cc5f5808f0e72102c36e873d22f60bc49b5848d0e6a029c9058f3f0f523d02205c6a717d1063e5c781cd0872164c91987391a6a1194a2186c3100220148af883f10a22fa4651845d016e068c09a813b19da1b2c669810d0eb60f740c7835b18d2102c21e92e1061a0c4c6788c288d97456ca3a830d15451b0e04784630cca05f49198beb0dba42e4a1093290d1e19fc383940d1e7e12a43d487711e811a9e69e86a58cbe02e46a046a3a2a203aa350c1cd275645e234cd1530fd91a5e2c984d71a191a4e05b80b919291a2e192834081db02dc07687df0fc2457c44c937521c9192e2228494880318f46ae42e588020b922f1c31508aa0a2c6bf896a8bb70fbc6b745d99a5e27e22e8c57b1a7916de32b8bdc8b2703a42aec7c31a9914ae09d875689ef02dc22e831301dd135e9ad91bd0c8a05ec331923317d61fac4dc84d72796189a24ac64525ee066401d849388d20e3c03e91f489234f8c18391ae87e7112c14e42398b6e48ea0eec6670b2619243d687b30ece103c20a8213281e1efa069c44b189212d469986bb0f5d005e00b80d303aa29bc11c873901a6005c318865703b908e624883f3002e034c11c84650936126410982f90ef226ec53f8a23037e124a11cc01701a607542ed83f32462126430a8667281a4f5c11c870d0e42005c0698a5d14de359c4f544918bb60fcc2ec80d3002e18c424884950aba17449b4925d0c2a1c34918852b0e72225c8e384f68ba319fc2ed867d07e6110411e801714f2034c0c98a0f0ba2074449f45db802e1f0c54645d994de15ec00b455d87e6005c52e87c3151a110432687270f650fce1f98016892f192409987ac8927005c32a8497092615722e8c0d3092e172a2b7c6490f621eb420887270e4207e417c9287045115962cc875083d31efc4ef840f03d2189c38087b28ac704341ee91868a93118c3348549236515760a3880d2456176211ac2f304262d8c23782348aa7025c04d802289ab4f340b640d381a6005e00b8a8481a7135454680d3130619440f783f28a9f19a48d98463235e4f8c2a4c3070365034e0698a7e8a1311c43c2935489ef29bc24984950cae15920eec57b03b9135600b87c301d10fce3e38a3a81a7034c49f41dd892612542b288a30ce1034e0698135027a4c344dd40d383ba0fcc26a850909ee26ec41c850909aa26ec06987c314f513de1f981dd0a1213540ed84f68a5f0e241c844f78a5e13dc7d98a3289ef124c24b86550ba223043ff93e3020e05b41ea84f68a5f1f1c32a84910926267c52087a10c5e153c6f28de109ce0df2284c4d512ea14243e389608a13252c33584fd0f86262227ec64903d913c6335800c89ab124c24b86550ba223043ff881702ee15240e281a70812153c3148983038a069c22881a5038a02e4517934f087e041c3a5816c83bb005c0ee89b70cba04f426a88c1102e07040d280b914d5136608f917c84e710fc2318272895f113432889ed093a010c25784bd0d6e26d21f9c59f0b8e005c2fc41dd81561ce490e8779002e125c249849514d6196c2e788bd0fae47a42b740bf8222178a00bc1dd0b3e005c05f85fa83bb142451d84d909fa18fc00b849709261254331923302622fac39c87790cee15c4297817707e613c432f85530aca25ec54088a50c7a07721f9c177126a243c4a2865d0c7a1e841f944f18c7e198c33b852f0262005c53987a114d225bc31e84f08a5f005c53f857117d61de491987390a5e154e24b8493092a196c2b282af0b9d14be5f58779135602fc24b849322f604d42ea88bd1126291c2b8856287e7125c24983f289fb04c453d87a109b225d42ae84650cc602fc525801714ee24cc27885db135d136600b80bf0bf619143f584d78ce619149a791bd02f648cc4dc8148899306e444344bf88be5192078c45f28c5005e27e85f1092203c426c84bf002e295c2b1888f115e135c53084c91f1a46144b4934f0ea6041c2524017897e136427e85f10922125400b8563111e22642a98975237a0224296852f0c721c3440c8a7a8aa7124424a808f0c7614b200bc4d909fa124424b80170c66192c45985a9020e4d6c345855309911a2e26b89888c9712fc26c88930ac512fe26c80f109fa) (q (ReplayFast.packedGroup 6 0x7745e642d1978242ac66c41dd8f8e077442481dd10ce0774168883106e22fc43e18657189a22ce33888d50fca02441888d6c83bb20e467d8b0106e2487405587812652077468080ab0e72240431686570ce2233c46991c70ff2191c05685c3026a2db466e8d0707a2379a1b8c7c702422f1494781db15f22b4c5638afb06e220e4581489b990a0c446254891862a0c6461a42198432010401e849c8e1f09fc142803700dd068621e8465253a06842444343916601d2167c12d1fa10486168936b0241027e6fe809f059d035e9dc865101ad0486168929d06863124090830d115a233438792eb03291c3e44d83431892233445a823302421c3c44848cd8af623263e18d428e1f0b441a18c49116a46cc11988ad0242500c9ea870e91370b4445a8e0123651c3e74b9403043a344a1a1c2d106864f3a06bc0d70e1d191e32b938e8687226c16880cf08c619a40be8ffb087a0c2448087bd0f021bfc1a1846302fa10f424490b90c8d22ce8dc88b2918f1f0c58f48c588ca084a45ad29f05a122ce869824722010b2e21e82ca912322440ca42cba52e0b2a456c7c3195122968b5925291370b44090866d0b121c748d9848f1eed224e3e18d488613508418448918cb21f0c27b8ca8911f08e466b488d8dea2c5a119c7c3185903261909261046603220dec1bd20e1009e01383530e1a506a445c75d17cd222605d8b9a910b18c493f48839676062461248818d5a287a43ec667174d21d61e883dd18011fc614287f104f9091603a887504a6091486e4875a22e091c86c473b8e7620da0bfc17f23e521ae05b80bb156521a632c89ff05410b3e1648755059e1ae416448678f8633f242ccb7d11462392424c7c31a0520c63e18c868e531f0c65c436f8c6244cc4bf40c38a1e030c36042d185a20da662483678f8e0da2168c1210cda0b443e3874b06d219240ee82a90e461ca4109846f0b122122168c1210cda1c742c487c706d2199c1b7944706ce0b444248de912e24f9a1b3c36919ee1c740bd8839277220c41b3436f8f8e24041b4812110b20dbc225866702f619449dc86270a7e066a168c17d015625c4168440b913a102c3d746e1891e1b821b3cbcd06ce212a42cccb71a0e2db437a8cdc86d31f0c68a43678cb227fa168c17d088602ac90e8f4708e2370c3c085a32516211c14886ff05a20d9c1b4484b990a0a845e64849819e20347bb483d8af63402406c83d101a2f2241ec0b901762eaa41bc44322fd20c633387230e5225c417992168c2f185c6c4467b896a1aec44d436986d219ea417c31506362ffa125c64d0495208e1148294901b02dc640436f8896185c2cc87b106de1eca3f8c6b30de1012e146804a8fdb41e484184df20e200e4750459b82fe166a0f5c28d03d50d0e3be87ed068648b417947ed8cfa1a0433f8343248d1f9e22481988f9f1c8c89089b48ee30c5456d47058e0a021428c43e78f9e0f9c3b847e3862a2eca3edd4210f7d1f3e1f387ce8fa3326c05c8bb48f9f0f8c1eb8adc8f5b1e341dd477195de0f746554751a58632e43ac8cb28e9715fc67d474587a2302a1b3c41d06cd0eee19c83ba8e771cac39281188e6f1d642d5471d8af615fc695471b9e02263c77646e5851a0c7c2248a888923025438d436f8e521dd20aac66908da45940d98151044904860909223024205540e49395032b1f0c5f64155978a04860be86692806489c224915706de11b41469165036603142488155013204840ca804105a2108c98492a886df1b9423192270892122407d866908c606cc0a8943302fa048448a90b906de4cb2372c1df03b62c02242c13326d61744099871d08ca38ac0778c490dca1212398d2b323ad1c7607782a90c923fe2370c0cf1eed174609980ef27c604c42e846db8026001c09746978ef208e22e8c0ef0ca204cc9079368898f17446a541338266131c68681c717d1131e0998731098e074c0ec8aa0898f2da40e68afc834700c4263413381de04cc68686db17d2115c34b880f22be200c43681a3171e10ac62486e118d211fc4aa83d71a8a490c669470187aa043438e46db9a1a04cc07787010c860aa441c860d18d22e3c2128447011a334c1eb8b19021a14be9d5818686930f5c4aa83491006101470541a381de04cc309870082671c040778d0d1a6a34f4287857503462e3c047894d0c76201c40187e5113a21bc588853119461c34321866309fe4f9c3d6844708961d0439f8cd318d204cc1eb896b1a8a10141a441a3889a198c27f86db0346328a172c46d130d068e39b844d107213ac5f48ced016e2c6422a813b0a5e0b940d1473787c62c62172c81322be1de4421886d05ca1ee2398c83901dd1c7e41b842708aa0a2c5ce87e88e37026401141f583ea07dc00b430b87520c2a38bc11102d91c463a681010b391c3e3948723023112166518b8f1a6a12145f4470181d21f1c68646e18dc231a237ac333078a0d22373cca3062231a2372cca3062630a21d4c3a90e9e1b92370c3191a191b6e65183151a1912160e4857f09091a960dd86a48da7004494245b78cb216da00bc557002d1b369da880e8d271a4c5d780bb17b91b2e99293fe8d871b0c048808f16851b0e62c808d16f503be0778d4c8d4f14bc0d187791026457c341884310da0b9639c82e48a5f115c1e4813b0346204c408915f1086216c436852e8d47) (ReplayFast.packedGroup 6 0x4ee49fa86b5089a05ec155848f01921ccc38186ff263a0c2c24c41d783ba0654464854f0aba19643168671119e457c3e18b5f1a8504264a8810903ae2f342a78b6d1a1a1d2c09e865902ee18b433889b30eae233c65b84092486127a084c9610a9e100c2a782db0f5a21242b98659126a0424921891112a6203c40188fd1aa224c463341098dca0422424c13d0cb218b43388757119e0ff48af884916be2e12424c62d0ce223444018969181a35449218c668f5b153c16d86590c5a2e3c6348d51100623443d6867085b70b6c201cbe910922cbc32a862d0ce226cc46788d1177a200c457924308050b6e316866d18be121416d83bd126a17f4084c57312be20143fc8109021a332a16dc13d0cb20ef4338875711a20ff422e845b10060b6c4a1895d263e329216dc3e926d60b6a4a8c96112a20d9a4b0c1d1038a2cba4a8c9510a9e25842ae49698c5a19c446888031366354461f496192520654464896092cb1f0c5ca49618caa18b433888cf11a2457c4018d5116be24524a8c66d253225424afc5730c5a24d46ae8cca92bb250c6ae8cae92a748ec67449518a9e15744a888c98ae623222d4c8030f8616a24a8c195027a18b43ab845d26d622b24a5c10d1725251e09f813d17812516533878b14c524fe3e18ccc8a3b22c40ba851c927b1d7c662491da81a48e2201cb2f08062f92489cc4b1b563402487c66b08e24052484cdfb051f0a3c00d8a8291570fa4455484d87fa1b123d6c5731a79127e32a862d1a0e163c426850f1a01126e335847128664c347a3817d0882126c62f8b3f093d1b961de8c5e8b53335c6b18b94841708042218d8f051e11ac19c817d245a083410581f9029e36f43d685c2880705d42c78c0d0312043c20145218eba33120bfc6e5044a0e72097c17f025d100e2d484030a4119a608892588caf04fc3bd85d282130714084454f81b2072c296c7c719f5072e06c81cb0cae19a4296854f118d19a632b81cb01b2075454e465783b6072e0e580d916250dbe1e6816e8397072c06c87c3024219a462e8913121e2dfc698871d1a5610d432b836e839703645ec87c31202339432c923b101e200c4898121123a2dfc9fe8c5c81b3072c33480d908da48742f481b291d71f1c5b647178f8e3402298c7c7189508b61e187168397072c2988ab6839714c411681cb160219b44638921253108b629880d90cda199c23781210afe50143de88c70e7e1d042c4822d014e4b5479d48b38f8e2c02447cacf1aa22a92389c59b15d114c60ed812101b219b4298866708de50143de8ba9032a1cfc3a0871d0b12024411689088a63048406c866d0cce11bca0287bd0e7e1d0438988e3045a14c2389c0d90cda162438e866708de1ef43bc8901024222cc3898921014e024479d4713911e10ec475871304660fbc4b148eb8cb218b447548b381b219b42c4871d280a11bc090892912421104459848b01720bc47bb4885811e2212323c7d70c8d23ae3f288d50ce123a65d4871517d9191e05c86469167029c2c488e91e7521662339270909315cc5f042d18ca24ee434382d08a6314c4337c7c7179914c60eb89010a62196431687c703ae18be3a586708a63196429846298abe0f649644531919e23448af8803247623f20eec1c5032903660ee80d9244e24840ed88c68a5b07240ed8ab084e7075454b40d981b2324433381dd01b218b413981ef09fa194456d812111d615fc5a78531193d09ce45680d983ba036430286290c0218b4317866f0cce48c40f7891d0e7209cc5ed8a8f1a5903660ee812101b224bc0f7865118ba2dfc0fd8d2a81b30774480866710b213f40f78651127a03644598b8481b30c44048828b1aa207ec21a8849100e1c3441d925d054a1d4c58a8d51100623444028851100e22743f280910afe1c4c66488e50a62182c675852d0ac6036249ec1ef0ca2199c27e812118ce2b3c5a389278afe023c298c10f110a06243058609100e201444e88b10a6121660ee866724621ce40908859071a0654493893d01f6327478e8328927b048439a80910afe19b405393711521249e1c68195062215fc23286671b4228a248ac7c3170d2166493857f0f86319432b80bb10b114c629889150b5522ce2bf8657116524d62b98b849267319c37a8c44922b1c3448a492f8f8634e2049cd51012631b2496c6570ce124a63e18c6e911f19643e1888f19e5249e3e18ad0924b1f0c62049218ca207ba139c66904e5247631481ef164d09ce2a782731795244e48986511a7124563a9925c922707bc69c490f89fa34e244dc09116450b6e63a8d63169d0b6644d82db1f420b647cd47098e121462484c0a71e7523f64a18d51188908ee1ee823a91db47c479d48eb811e024459e48e9811e02445a047098e12108a44dd10321be0b5c7d8409f8892027a434c1c910d113de0e084f68167076405948919122226a323c5730c8d158e218856290eb0f9443a44a988be12a21c7c469071d238e1b3943a91b7071c92244858242121246cc05312050e76146839c91af0c8471748b582c6517a433c1bb17f9212621a8c2a906318c4a2e422d889a08b21b8c45508ae2eca0eec7c703b90b4622381930f6107763a587c705a207741b88c7f15a62eac316890118ee116c29542d18f8e33ec418837103ba2c04316890108ba19643ab86710276233c8af82d09063)))) (q (q (ReplayFast.packedGroup 6 0x31c43298ad3021231fa342c6890fb114268ec827c83f7023c0468c3883b707ec28487c70d86076c242865501561ce43728adf152e18c43e18aed09e22b94571850f0d091b96361828f18921aa63e18cd683f7142437286a90dca19ac28487c7051e1bcc006893f0e3e07ec492471f8f862d72379cc3716a207ec65846e58a121f1c361c0fb10721ca2354cac5152e07ec57242738eb22d5a00fc285003e48d20edc1db04e5194e2b288e28c5f08245c045098a1219ac238817d0ca6048431746858d0a228c30f46858af602ec2b5465388e2113e21d844f091515264478b128a1319ac238817d0cda3d1c9869433121e37ec7fd808511c6111c653815f0a9e19342ef41cb8396193c9a785490335113e706832886ff0dfc48f440d889e172a0abc471081a21f4284878502ae0eec1f5878c8c7715ec665463990720a3a319c57b170918be484930c8c3f15ec49645cb82fa11c4055921d1e8e172c9864555866611643f485548c37051490384b10d09181e20893628b972cfc67345c98dba0462177c61b0c3e0bbc4ef45ad933a1dda094c0070251169e2088e2c85b704fc2d3416d821a05b416d830a8b530e9c90e45a7821a1bcc3bd865b06ce0b6e16d87f48adf04ec1e8931e8317114c214847f031621ba153c2a70ade1c84393876104520be20c5c17503151596223860c83170434199818a854f36642b784970ece0a6e3a082f8852b200c8da81870c0e1c7a125c24b0e421c9c41182f30ec61592125c64d20d6366412587690e820a520c5c84f1006062c0c3835706b6181c151829b054d15ce40a92bc8a3b1c8439381f886970f8c1a542ef85de1ef210cc44d0ca24efc10c41af835e42aa187c58f0b95013602680e9061e14742b98593a2f617a45f54573a452191428e86610cee17d42c345519e963d9228fc86b15ae02e4554451d9626147431f87eb0bee161a28ec13101de127c914873d015a2c7c3d08aa502ea2c5c2c7863324661ce458a92bf0a1e196c8fc44c3952606ec553449b8b1e1cda1e9c7c5163d0f1e32d93ee861f0134187849b16022c7c0e9883915490c3e958804c853b1efc3de91cf0dba50843c485dd281d07a6223829c835706ac1e391fc83572aec1e98adc818707e44d04091872e4c62026c0e9012204c404880c316022b3c589864309862b6c187845503562a940268a450e1a0f5c3d9844715d506ae3318643089a4ee49fa84eb0d0e1ad439986ff0d0606ac0f444c3959e10a458984ff00e2111c2268b150e7e1d045758aa5111e4b5431d8807113a0c646d483490e1a125c58b41ab8bba5032076c13510e646542e140c38986024456d8b01162603b422586430cc605649fa883905561ecc35a8ab70e4602dc1e5831516262c5495f90ab0186204c8af82f3108621b458c8389035503b656d8aa50c762c04225864305521ecc55b870d062a16b407644c3812212ee22584fe8283308c0a043db87f621641fc42b38abe0f6c964409196362c4c24e82b30e6a2c7c5678715012212ec55b84c30c8a10fc7098f7b09af02e458a44c3814e4a8c79f42b39626127c58f8639087a2a94a21808f100a22c42618ab702fa118c332873d22f650cc056848b09120c3434c85710afa19dc586863f0bea2c5c58c8d530eb2163c21182b30b4e380c2a844c3963e2a94a21880122be4dac56d90ab162912ee12c92d2893f2fac331923302f619148de84d70fd626e49fb449d963e126e3e28b00881305ec22481ea851f076c084852d0a9e0e64147866b09fa3fe2147c10916fe0e6462f83bd0212153c318840902ba126c147830b0212153c33685fd198d126e2428bd719c6029c361813b1e55102631883bd07d234d45ec8cc7080704f41854399821224ba1b3c3c30617252c6ae42db8c061f72147c13f027a2f0a0bfc17b03d60cfc0bf424d849a2d540888b78849b04340878cc2802f130c262801683bb077440041d787aa109c23f41098f8e04220d7d161085211544a741098192042441c81ae82130934084862d0a9e2db46868c4b03a219540eb424d835e0424064854f16da343432a82a90c92341c2bf888483db149428f85c883af354440188d10c5d06be1b38109819205f423181090882075c9018dd127724fd49f191af28121ad49538733035e1c0c211839909f5075e0ed854f021203240eb849a83bb22dc8c041d7890a195490e87790cd613f405584630c5a075c5c5857f11ca233c46888b7115e1aa42908135027e2d6c2e1894313f61e3425d41d7890a195433584fd08c618b42bf88e5011e249c4d988d111aa234c66788030fca1fe44fd88831e3e22d4a1641a19002147440241098192153c08481a1087e118c0be80ab243a3d1c07d86dd167e17620d0d20308c605f433580ab243a4c3407d94330dba0e9c147899d241606841264109821207444b241098a9e04240eb86550c5a24a44b28d5110062344464867083af35345c78c690e2a359c69e41098e3a19b42a785930caa18b433888d10a9e032421e80ab243a1b74231817d0b52176420e8846819304240eb80c9179a04240eb80c90cb24ee4386862d0afe23948d788d1011229f438b40c983b6153c38e80c90c5a19440f686530ce2234444c93b90e1a4fd43368be11b520224907849c8193153c2e8862d0ca207b4329871d0ce2233c8af813d0eae116c6b080ad08ca) (ReplayFast.packedGroup 6 0x27c9fa93b90d6a0d1410c846505de1104336857b038a16243b591d30d0e01d424c87610d9e07cc1cd8963183e042456141c592020a9c2fc41238cda18cc119858916fe029c476411b837e046c597809f27ea4ee41a282fd0e4214740e28fb32801046e4808207019e06fc04f848f023617445c7411b88ca0bbc22083450cda048c39c9231093218543c1936927ae046c28e91210e061c742c492b312823e942e083290f3a3d847d6834f04da01d2091c24518c636e40914245848a15ec0914245962a32646b0845d062215ca091c1230c0a0f7c2b58adb1152205c1e0412390d2048c56d41bf837e2ea49ff880311a218c430f8be0837f027c32c81bf0cb2091412b81ef0c921934499871d035109161bd8bef0489095e69e8ced18d21b2c6ed42458cb20dec0d48c44837f06fc04f8345046619b42c4871d120218c41a2824504ae06a46344257861e06a463342459202119417784410c924da49eb87670ec21a1c3678949045212641ca839b066a0c0c4b180ad061a2abc1af88f3048a2fda119c46505de1104326921f054e1c9c39093690eea0be490482eb27b506fe119809f068a0c2412b8207037e2ea46d981a884af18c4336869304ad0c2623281ef279e192418491210dfe497212bc6e7098e23cc63441bf86f631f40df8c448467027c22093db069a0ca20cec62b0a42044426a409f832a067446388cd03920e6432c89b312ca37f408383751a261a2c11984f7115a40ec190809e833b06540e484651252231c2ab8965087e157445682570ba20674119832306820dec68942578392196448086671a261a5c3de419d83e60c5c1ec88cd03920e64327813d02de105c3fa87f70ff602248af884f106606744438257020e10143cb835c8abb155c4b281c9054202dc22e881310861b9439c8499279e23343bc85d1027a22ec30187568aaf196446681a88aab180c30f4549884e3b12295c7050c4d13e6393872105e512e63e38cb689370c3c58b41d1918e344c4b281d10c62126a252c3dd02d9126e09f836685fb2adc0848bd88427117417e420fa80a1cfc10941bf837e083a20ec65b26b9050620e814082ff11240bf448b8c6a126a1efc65f151d035e22480d681b303649ea43c58c6e51421e0c1c116bd0ea631a893c85df1054177404b82fa012a084c51b02110d26215834881af05ec06b4395883a0ea21b4c4f909710d6605c870a868702e4681433d8e2a345219bc42f03e60cda11ec44d27721c8411e433787820d6217ec33319410bde88c829f21d10b4622c83330caa0f143bd85550722184442f42b988560c641a442ad8e8e38fa147c46507be488a107c6cb231502f644d8b29174900ae2d88394801b0d1400680bd00564dac459402b841e02f41b4802a841f02f41a2936b0019072e301922e834f0f348108e870a0e162a05ec1cb017a0e6446340bd83960d140068447017a0ce4a33846f05de4c7445982d1051d02f60e5854f017a0d1400681a705a21dac48e41a7851e069c55b86591b6e19c446888030a91072e05e8345001a19b40e5830d041e065447188c71252196423088cd28ca344c22d89670a563db440788930172200c61893ff1229083e1a2800d248619b410741cb868a003433681cb11c6490c107c24b0bf1081e32a85b683cf498c6f541cb88c24cba0d4c6c31061069e318862d1539032689e80c8813f0a3404f415782ca39a2078cd3b021e2e12064c043070503061039392817b032405e85c7068a0034078843b08da05f4055921d05d6030209bc33d023103c633688b311c6159431c40c9817a171c1a2800d08da05f433680c9015648743a08f4705ee176422388e281930d14006846d265d03063a085d8817b02f42a785d1051e2c6205ec0bd018213c407740c1817a032407880c1068a003406380c5087611b40be8a21279e055c06c873f05ee0bc4462899b041e08cc466834325b61cba078c0c9017a10ec0e58485068a00342b880c1015a28844948233062e28a44b240d985fa49b470b40c9817a10ec1a2800d0c9a46cc3d8843b08da05f42449349091503068d980bd826619b447185650a9d003600680bd0b8e19b42fe88c6812710d404940bd857210ec078800d056e076c05e85c702ba04f406780b71ec502f60ca85c70cda17f2015c1090a59003600681db17d2072424282b703b60ae40068be90056146c23980c9071a2b2a015c1db056e0ae40068be90aba34d4921843b0c9a487c9b4870d0ea617445c78c690c62196458c8d451a7a02f4015400d801a146c06c400d801a194a05ec659215615dc4ff402b886a0a2c22e8177021e15844008807100a457c41d88b10352069c91d84a50b5602f406081370c22164443287cb066e079c43f85571a3a00ac156400d8572003415b46e586224af2006c1c90a9e199c006812108ba196449493cf21ca02dc1458311234d194e15c81db17b2199c00681948a5718ac295418da156203c401818d28f90ae615b81db0cde1f1c15c444f819e368a15cc66d11c6490c683862b107a21a20e2c46b0e861eea091c1c502450ade15b8c748247048c5af42b783b60adc56d84730572032464842b9915a312415c41238246187a11bc23728e90ae6232844e856f1f1c642414585720adc0a241db8ca6076c56d86e502123242372c66b001a22b2361c8a727fd194e0ed87c70cda)) (q (ReplayFast.packedGroup 6 0x17d4122c73f03f2498c6f58606847b09bc00e422f801a05fc6be831f03da112402684db045d08ce0bf8d7d063e07b4224843d0465070e5b681c3165d08ce946930d25724872117c1cd043f087c5b7857916ed087e2be857516e103967918fc301ca3f2a0d1c21f01ca3cf479b8f311e72068c797421fa0ae411482a90330346416a10cc5f72279083e0a7919682ff083c2338449051a05ec904831f1afa0e74114817f250a081402286ad045d034633180d10ced083e115820f05860c7c1ce86d704fa110c21e88e303de25f498686d284271f145ca420f863e35f41ce822b051a01f40088c9725164c9c12a8203040f1f34356828083db0a348cc919c83431db419c83eb041218bc1c084250dbd06263c092f282ef043c31b858f0cba05dc0d081ed037206220fbc6ad0f9907d625b91490072393a0f9c42b10cd07be237920c837f06fc76d41e58c8a35c202fc05f1195077e3a881c703b7076c5dc8759177d076e3ad888a814b020405241d58a8a45220e8c00d1c49072e0068c1483933b8406f8e5c838b0714613875b180907163ac875d181106fe06d8e6483533e7c87480dd20a5069e3e28cd6833b30b40cac7c5182d02be00680ae8327455c2c34123862a11540e38def2315048630980e9801a03a208dc40f036500a61468443132200a416440fb86322ea207bc319159d035e21e817d03d60a34190926f243a1cc481d40b58fa202ec05b8be280ff0fdc246400d81ee02d406b800d00fe19b447184b90cde23ac0ef844703b602ac306863108561c5c39f87410a5a1b140c9808f0816201a05ac0b501ef035c006866d11c620e433740b581ae003403f866d11c612e433788eb088e076c055860d03aa1cfc3a0852d0326023c3d7870d016a003468040d7801a01fc07d84b8801b046c06b80f7051e003208dc11b032a03de06b843b00fe03da08dc0d701f7072400640f7a8c2076a06bc0f701ae01fc5de84f10c722baa06bc0d726d601fc06b80f7088203ec49085d115d6046c4b183ed039219646658caf038a0f0208dc07f15d6072409e8ccb180e0f04084d359285903ee07d807f16b618ec32c81a881af03dc03f82b701ae3124663857f0c5a21a206bc07f056e0a848af88cf1026210c4078803016e117407b865901f64ffc3728b5b0e7224842e884990c762bac3bc80d681f701fc61f40f780fe1aa206bc1cb11c902d63168d651762187a058c3bf0a91027e40287f9095901fe04f866d00fe238c41c80b111d6075424286310a624ffc40188d10c3e1c5a058c65500fe19b4471809f107223ac31881d501623124296857f24d601b2058c65500fe19b4471809f107202c4475409f8cda01fc47180b527ea4ee435a809f08de035c107813281af027c237866d00fe238c05a93f527721ad433781c90f8e0dec66e80f7051a1c8c14d80d681ef20f433688e327721c3433781c90cb203dc296862d1fb2244a07bc66d0246238a04fc07f01ee04cc242890111220cac33787c7013e321405b844e81ef01fc337866d11c603dc624852d0afe18b43e38869190903de336807f11c602d49dc866f03921f1c1bd85311096321466e838d102602dc22e852d108614743728739242102d603f88eb0cda19bc0e4865911c602d4624852d0e3a01b440188d1106102d632c80b18f8e20f40d48530813f19bc0bb87c719ba14c44258213190901fe1a2846500fe05f407d921d01561b7404f930d1e8e21dc058844118be4f6c2e584231c060484905925c816307544b2409f80fe027c2788639016202d42a78b18816b01fc04f84f10882487405586dd02fa11942e3940d1bfe1e243a3874f24ba108c39982b527b502c603f809f09e218e433584fd068a03ec4808aa509362c6204fc07f013e02c4494843d06424a92058c07f068a03ec4b2863127fe200c46887c30c3e350a04fc34500fe03ec4b280ab0e7222b404f8d13016224a40e8848481631164199843102ea4ffc046828b062220044038e1f107e20ec30887a30f4a1b9417082a5015a02c405a81e5043e170c0fa813501ed027e1a2807f01f6259448088c701de195446689b280ff027c03f8109272a488a084c07f26d6027c03f8c490cda1c742c486e080ff119404f82ef08820d140848c5f0236488c32893f5277206648d784fb08461c0c03f834707ed046e220866d12024a6432893f5241e0662084c1bf0212046c0ce8b2f175236cc04f89210ba24fd43a98ab70cd22f1c09f815d040e0b541a2866d17c20bf45f2823d0ec21d0448681ef015a0c1419183f7034e2e7a0f7c77b027e0f0c21781ef0c3e18143018657117222f446088b7109e1f5c43088f9278a0cdc2b3843707261e7c0fb84c508ed07be3bd842f119e234446991c710ae22dc42787d5072624642eb93c5066e1e7c02881f708ed0716408915f117e233c2aa8656833b04240df809f12860dec0ce8b8f170a07bc9e78ddb0c9a1ce4409864716fd046e08481bf013e046c5978ba9178e24842e8815d156e04fc0678bb3091e364c168411b821206fc04f894306f6046c0cec9210ba1046e5a78b8f168e07bc1c6864d16fd04260df809f1202046c0848b2f1b664fd42e88753156e19a417e82a717c9048e33681c48213046c48081bf013e0d1433681230ba206740f981c5159e042462e419d962a042409e83dd1a560a9c0ce8d3a83e7) (q (ReplayFast.packedGroup 6 0x408a170c1ab25962b7a168c40f1b19073e168871b131e25620e1c1c3039e06e45e642d18e363bbc26e8ef8840b0eb48b1868283af186499a416d97161d645ca41098cca153429d85868207040c67d800d040a127c5bf810902fe07340b641178a964602084c10319f60814084873d015a45ec09a8beb0ef2198c918873908ca10ec78e932f097e51842448c1f061a339464883bd022d05b60818cfb040a04248bd8135093e2dfc0988d390c7a00340b6836719c905b60818cfb040a04248bd8135093e2dfc5f58779001a240469a83dd02d90426102810319f6127c5bf8beb0ef204c469c800d17b206e4084817f0802200442b832719ca240469a865d027a1292084c10319f60034102849f16fe2f640dc81311a7204246488a211a56307c05c82e726d63172084cbd903ae02dc0068205020633ec24f8b7f03722fac3bc866324621ce408488f119c9075e0818cfb087611941868313090e0fbc60f4109840a040c67d849f16fe04c469c863d0cc648c439c804d18ba117400681b91202456c69a8325099204f40848c1e82070034102810316fe0b8469a82d1192211540eb817f07c60a845ec9147024620441ff8429085a216c3c38c5d1a72056467241d7884e0b4464882e11a6a00341ea812317b20c540ec845503ae21c43fc930d026a05ba168c10316fe0814237850305a10b86170890119c90b860818b7f001a076410287c51a72113427f8839192206f45ec41038f8a34e4081842b001a0764102890119ca17c4698856f0dea2f64170817e820734d4006810317b211c40be82050cc60f8c0c181d90f8a02ac90e8d390ef2190c15481e918ba029c0bf808d06320434187816d05ba34c409a8455036e3244178870502923c92081c00d07c60764081914685c311c40f442dd88561c02168c7c51a710a463318419051a0a443ed920c85870fac83285e700ca362a15bc7c517d90ad60bf8111171505b60b6860106150a963218af68543111497b81e51e8e0c1c986407fa65e01fa14dd3672465027e08681cd013e45e2112c17d05d20cec112428fa8e22784968428b9f8a3a6c0c0890684ff17bc4958e8084e323a45ec426d968e4dc45bf4259827a04fc5e34255963e2c5457a8ab7154a1b346ed4245a49e356a11ecd771ad508ce1e183330ebe2412117c25901d1088e7528e5101c63c0a103cee51d4a05a473c41a3a2ae48820bfc20702fe2ef40be86650346335c32181f7196e36bc8bd873d230a20642a685f10bbe021489085370a3107de57581d9040e05fc5de81a319ae0f8c239847107e64c347a380ab243a30fc5a2897d28d1068e103817f177a07dc0d18b5a83ef07dc669820702fe2ef43e28cb722f61cf41119233026a02b439c822f0bee332c65f841d055e1c2a117c18315d61e9c6678773025a1d6408789728447081c3bc8bea83ef081c0bf8bbd0f8a164c65b41a384b2088a0bfc1a316b606ec103817f19a607dc2f88cce83ef05fc66981a316b607dc65b842b120232bc1e582dd15d5088e3e28cb682ff07dc65b81a316b6081c331817f101e200c4a68cc72342068c5ad880f100625346638811117e204c3eb82070cc6160c6658cbf0172088c39c86830a661de46578147123105fe0fb817f196d088e40987d706b2332a026c0b708ba053c7eb86e4801b0034026421f801a2b0210cc00d0f91081e0068cd4840b003469b41f7801a335491987390262335c5f5866303462d6c0fb8c3f253a4dac186832518ea301c05b82050c8219dc66585710cbe13dc5754205801a33540988cd7198e023ca1341f7999600340d18b5b0c7a053c403889d1002471c8af8cd50cc602e46ed8f65195e331c3c2864119a619dc3858583197d069e21a891a8347003466a86450cc6069c9dc81a319a646bc7d9853f0e2506f61e4813b08ae0c5405b86a68347003466a849f196e2bac0d3844d09d632bc27f8c7508ae068c44388131022457c421885b10da0c5405b83890f0d069e0068cd5093e069c65b41a383822baa0bfc8db1995053e0dd93fc81cb06cc946406b80e2238a00ec22b063e0394035814f003a141c140401d863e35f4035822b02fe07b4102801d0346181c3bf822883470e9c4d08588829f35f4115831f02fe22040fb82cd04e20072035c22b1afa0c7c0bf80e500d60e740d180c5029e4c320d1c0e509b608bc0bf8d7d063e08ac12082d5070e06f4103827b04de0b343e686b70432068c79d807520b2412461d86c922d6088a0d1c4db09ea068a10cd03d20b6420c79e8d8520e5081e1158d7d063e05fc0f6839d040e081411e420384321432035c20300d6081a0dec22b02fe35f418f81bd110200720dec22b063e35f413f82050039039618f817f0b0e0394146846705c6374c03740e58b0e0e746be822f02fe0c7c0f68449051a463410182cd04561f3435686b70d6a480414080350482039410f87ed00ea06f4844421f801a013410f810d197e15f46634207840e0b32117c17f1afa0c7c117888103ee0b34138822b003908be0bf8d7d063e07b4224843d073a08ac11782330fe61624122828100d6095c9464245845e0e746be817f063e07b42c482050406095c115823d92020912119c4db0b0d08be0bf8d7d063e07b4224843d073a08ac11982050406095426d822f240223bc11e871a84ab48843f9825504af03141c742558456) (ReplayFast.packedGroup 6 0x10a633180e8883b07447ba4419811e02e42ba80eb0fbe1f848af8803082f21346e3441187c20f7c894440b862e2d1a203c3cf173d0d4e1a98c168807136c376408989ca0222200c57d01110ffe2bc808887d7138c04443e189c202221efc4df01110f6626e8088879f1bac044423787d208da15cc1b90add074e0e982b884030fbc100425784ae35d20a0c41102810f262f58710854b0a9407441898cce06220f4c1e901d10b861ea83c9180106ae0d582e1157904a60098128879b00843bb43c1826604c407743bf8ada182c2b4439182fe355c625437fa5ba3dc48b787991efd0dee09993d701dd0dbe3848626816f02dc4448b96816f02dc05c8bfa86af135c55b427f8e1602220e4c735017a09c479f40f781ee2c020d4c1c9035107ee0fd827e86a70c6c1898c8485cf05a40b38fbc82b70154a0a91fb02b50b265e6813d1a190b161f283e3182d0a562cb85c48477190c07441f19da602220eec08909be405a0e8c4c10111073e6ae810d2755069e0d383e507c20f3c57741a785ce31aa0c3c50d039e02220b5c4a30111051e2eb86090ba9024e0ee8c0c8113024c0448cf4822b16c430b4089811207445ba81cd1619022607481150be203a408a863f01121cf48bd866508c608ec0e88b7502d6051c8bc8107030e10ec0d388dd044a4cba0d3c46302fa16e41bf418782fe07445ba823b028e45e40868b0c82d703a404481091a5208ec0e88b752886346208ac5fb028e08ec0e88b7502d6278c08a94431a2d045604480e92806045421d830e82d7045421d80e9011200342fd9403061d051e0748089021234a208ac0e9011204240e88773022a04b414a408981d204c4586823b01d207445ba81470862100449c810d07ba348c0c38089034e314c21e816b191a1184190828d236e0d4c16481f1058a0cc41ab88530ffa17c41bd416b961a08ec0e88b75028e100449c8d2307ba04345e980e908ba05ac2f88d26828f32fc0748131028e2f4c0e88b75047634a48bc8107087603a41b78ce106720fa45c88bea86df2c3422d81d116ea08ec6949179020e10ec07489e302760f445f58779077e48ec40887f910b60e441988b9107de0dbc60d43bf8cbe346a0a3c4bf01d22fac91986dd026233845e98f1d0be24cfc8ff80ef02ba051c1cad0030f2e40021a4c13101d108ee074813106922f4c11d83151a3e20048af80ef07822c3211dc349161a08ec40287f908ca0efc660843b097e122467083bd07290efe1a48bd31a4207445ba8439161a2014458810f0ade122c670890101dd0e560e88b7517aa348c09d8de6869308ec40080e922f62fac1a485e90b0e03421a4d2330e722fac3bc873d015a45ec09a86410fd617a42b880ef0c1e32ec21d84bf061d0806192820125b108ee1a488050ff203a411d813106f508ee1a488050ff203a40e88b750c7a2c3469283dd0476100c09a917b17a50dee07481d116ea2c3c693823b026a04f48bd8bd4869303a40e88b75100a21444808ce10dea0d242b185f116110d2607481d116ea1bd43a9875b230a17c469143158be203a214ac6951fa1054e047815283ef116c43341d18316024c67a418b893e03a2049c09319161f14074818b072a34a4586850308d611c467081bd17a5062e9ef8b750316024c1ca80e908e6312418a813303a2115434e8c51052a203c437918b12d62f4c1eb847103d207da18ac09319160c544808ce10796024c63c8b7508560e5423f886f052b062c6248c5110060e5414a895503ee490c690418b8692062c5ba80e917a611c44c393de86930dec081418b869233840498103077e062c4a688070fca023c1ca83151ada347a1dfc0e902b2024c1ca80e908e611ac0f481f70d3a322c62883d712450d26215839508a60f2c0e8831508fe21bc401894d020507460498c8a83171f14646409388de03a4049850327bd024e5ba818b1a5203a423781e9197e0efc0498457072a0f5c4b5886d22be236c68f418b831615c404983bf072a0c6404686990172347a0c5c7c501d24f94694409388de03a433183bf05320e543df87bd0dba1cfc5e9919b0f8a34a417281e916ea32fc1a483d71a422c340c5849703a2338438684070a3a024c08143bf98a203a423783f327bd0e6e1f88e9a87330cb4163832e872b0764586439387261e2c3cb8ff287273fc43c88ff6871f17742fd41d1a336074208ac10726b6045213fd1f116a9055e2f7827f02ce055a1c6c3cd19550dee0e387c501d234a41c68b750a060034237846b06f6322a1c6c4570856219c68f4389920204ca112c22505d2363c4ce437b837a33821bac50f07bd0c3e231866502fa1904a30829c821319940be864322f636bc40c8677061e14dc08442378672117c11b4371887250721b3c43b11550d7e32291db033220ac02981b4866f0cdc0bf42dd8f8a3402076d30d00b63d1a058c0b101da21720e8c08d05b9021e0438422839707440e5435d9b6a158a1acc08502910a560ba842705290d3e1ee817e852b023414a43478f1600121a0c75d17190cee0a4812c866f1d6c3ae8d48864f1a1497342b582fe043415a431190562082187c6750bbd0c2e12086a286130fac9d442fd9d6a1e343e042f985d62e12123ce611cb2091c72b42ef80ea33fc76342eb86e210ac23f886d10de457c401896d17ca327c8558d3a85cf0f8c3a242e382c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c6d281a5080a050c13f85f7162e163c1e387590916173c46185110a26044c00b40e5862a2c5c074849f154a00344808af50dea05fc21d830f01b303a4098849f154a0184567808d04a9030e331864102fa11c4055921d0dba2d64313874d0bba3fec994859d0b6242e42ac40a3851a119c17a812e80c3003432086630cee160c03087250e56030c063923326d6028a063c00d18921272030c00d189201849b5849c80c301840068c49093a48cc051d1cf0522198c320846517d610f497f929d09120c9436e85e926224e041fb873b01450186331800d0c8219dc8ab89010a6626842fd877f00c215142a084b123d608a498a851f2452365a030c9a10efe1e0c00686630a6624048b183c108d6455c32080c70452030c37880cf0a3e14542ac8061087a4a741a68489057601dc05983a5048e130a030c51f019e018420e8b14818f003433185331202458c1e08e3d26d60184059839d162a0c7c5a69319016f074474f40b380ee1312057c5dd1bfd028e067829d075a50840338bf2813f1dc4580406d80be17b42e14061801a455c946404b9c920a8c76c4029881e4d4a00dc403013e0c6c0748353058e2db404f831b01d20d4c186801b00523454321804b089602ca014c70d0036027c18d8353013a05f40148d150e5a0bd4081817f00da201c0738d0080370d4c146817d0052006c04e80af00c2278c40288b1005205fc1d48388813f03a40308353013a00a4186809f0806028c0ca8c1881470b1c59a817d0c86012c22582f5180624e4403889d014602ce0a087b481470a340be82f5105a304438681531825027e201835302fa00a4146801b01d20d4c16380af00c2027459d817f07aa065461686430096112c19893d104b9018607480af080602cc051802906a602dc18d835300c2027c0bf40b782fa0bd2059c0a3062e0c6c04e802908d202dc6238ac7189a490c4c38c370c520fec0598b46816f028c18d8d1506a60b1c14680a306360274014817d08960bd4057806107b60b140bf80b3821a0a2a051c0e9032a00a4201815918590276014809d043e2ad40c780b3094a07340aa409d81d202bc0ec81cd00c3100c1638b6c8053027405180e90b0600342018353005207640e681c116da0b1c212402981d20d4c201828d061a00a405b866500c102de1fc80290982069c7b8402987f2027405180e906a6100c2c1830d016e03940c0846d018e0314014928b01b225e2072c0b706a6100c146830d289e514c07240b7813a028c074835308060a3418680b7072e498ca2d9453030211249cb84910b0600340ab85f70db50606051809d034603a205bc1ab013a03a41a9846d016d039e44e8152816f19940d980b701b317d44ce40b7a8a63a6a051c0a301d102be561831b1601028e0518403016e11bc1f9828d013a0c349e384851ba6514c46c926f01b20ac4a0582cd07e2402c12780e7085a17cc0d583f10ee602bc88d40e7816e100c146830d08de12140c08663282a490205bc0a31c023d1c05b83f9034e039c7d240a3834e028a073c1a707f202bc07341a38b061b4c0f94155957a0c4c56940e781ce03960d38e9a815f037c07380af01ce15c41868d0a815f23647b8409d80ee069c04e80a387f2055204ec3f9015e027400681a700ee3a6c06d82e1038239742018353084a199403e800d1d3607340ec846d058e039405184b716ca267476e816b0be22d9a057c585013b069c03b809d0396068c057839a813b069c03b83f9013a055674d80e71dc102761fc81a700ee0e3420191570ce60fe437c83530c82069c03b809d0a8a14e40db846d02aa247a0dbc4c1251a3dc486184ac80c311b403081b6871b3a6c170c0e11c9506ae0d5838d06360b821c6c1ab071a302c1e18c02871b4b2c1c64425979a0c6c5cf41f781b6039c72f41f3861a160c201928d06a607cc18d8d01179a2db466e810308b6376c433880f084a22648ce870d02a507ce1a9840303ee040c6078b3b173e308422981f283ef12ec6098b35173230646058c11087207da262c6f9095913062608d0101722f32260c31b184202e45cf40b7816e0c6c40640e3880e0f3c0dd8b3a8103020407144b99dfa0f6478344b7807e151494544ad9d3a3a8c1ef8e9e894b2cd41898b48855b07bc156807088f70ffc0e8907886a720bc1a9440388060c6c18b8c4a88072fdc18c8c1681c714e428c40698b0603a2000c4ad0002141c756400180023ab2027c0cf019a016c8bd4001809e12b407485f500ea11ec856850109ea01a485390a900a61a7c36380e30b76100c7a288e111be236403e91c122d2098c84c80010f29038e25680e90bea01a403a824111b23d140719032809f429423d879d215900065858f450002013c02892492012426428d830704c600347ea84a5214912b6756847b215a12b485392f10f2e42ba256c47b215a0f7c854814b216211ec3c890ac88f73ab481992dd214a123423d8b011d5a4b7485290330a16059c0b490090ede3f52252c1692065128e1f286f9079e3b8a24dc4812495126666e813b1799121652493c688ef14942948f0288b3148c726410b82161fbc5a58854829f18f40dd9173029d11560be844f8cd610c221fc68f1b9504de0fc8136886f1d1c2e4414d8dba0532218d30d015648747a383c90a5510660dd8418885f2fac074442d8be207120e4c0a70391) (ReplayFast.packedGroup 6 0x3674012867d06f637fc2998e3d034a255c87390ed21de07443d48d42834b36743f88e9b10823b9476f8ee90f5207445f181c71a05030601884aa809700949198acd1c79011610d8025061a011424686ef0b161ab43578d9d004a1acc186827d0096014c98c809118f603040bcc31106be1032025c0250d660c3413e86ef0cfa0dfc7a392ae80934a148f78558808b086c0228049015a1bbc012830d0b161ab43578d9d009638f40d5802912c631bc3e28c4a80970b5c056830d04361acc3568305186a32a494987c51909012606d80ad004a1acc18686ef0b161ab4357829f0632012c01483b308de0c0471b817f12c6273468a404581b619f4377821b004a1acc186827d0116162c35886ad008a012c18c830d0091012e14c80ad091e1cf44484049815a0094014896308de340405c91f51799011683a907b26e640fa012c6ad04f60094022804901b63a92024c025008a036c02281a500960094132827b0d66090474a8e97283245ac33e868102f201243688387104a000a022c04500960844012827704f61acc35686af034e02be7318e57053e03a46ce9423015d069e022804b042209ec72a41a5804a09dc13d86b30d621ab435781a501d1012e074804b004a09dc13d86b30d621ab435781a59b3a3ac47798ef1053e1ea46378e9d059611f468a404b84f61acc0258eb3004a1ab477d829f0d5e3bf40228277034a19d40d38e9e834b0114377858a80970114377804b034a162c012827b0d66099475586ad1d960a7c3578ecd008a09dc33a8e97034f26a43d480af88fa31bc1658d14809721e440d80af008a009413d86b30d5a1abc377867f0d36090402581a7006250640fe90bb09560d14728859f0db604b45b5803b010217ec2ff8645004619cc2cd41a7921609ec75c8e95260211f410c41a584821abc35686b304f600940d2805122d2322480782d51c7a3aec012827b0d5a090471e8f11053e506440f88e7009619e20d2c0511d7a3c4c01881a724a502be012826504f61acc35686af0482069401780af1d7a3bf47668f1324a649cc0d3c81b22d2322480782d51c7a3c5a0d2ce751cda39ac73c80510062494c40d91691912403c16a8e3d1cf502be05785a5008a009413d86b30d5a1bbc7598efb06aa0a7c7c181fe815f1694017802504ca09ec359869b0482012c255887910fe45a43e9825b1d560144644900f05aa38f475d404b8dde3e0c022c265008a09ec35686b10d66060409b8075004a090478188a51dee3b1c0d28c8905aa38f2022c18104f609dc377867d070a069a012c27704f6060476a86ef004a011471e83ad16c64892022d2250bc20eb44c940258d6609dc000826504f61ac435686af0dde19f4340869b048203a433a86731352012c0db80af05aa00940d58045051a45649b58a3100fa0bfc20a84490b0e4834313851b169a17743c4838704ae083c0e5833b0bf63a0c2cf81d2815f09ec13b80e90cea26a402586731c7a1efc20d86270d0614cc057402585aa06dc12086ef04f609dc13280e90cea26a402586730d66000435886af03de11bc0df851b004a19cc33a867d0d021a6c0f9934d250a3a0c85e817b0c4e17743c485fb070e167c2da8ed103a700c40e941f38ce619d43469241074e247a012c46f05aa1acc13b800104ca09ec35886af0dde19f4340869b04823d1c0148301269a4a6c210829300ce3a0c31385dd0f120e1c2fd859f0b6a165c0cc8023004a072c0e9c4ab10f221fc8b487d3044207f486b83551fb5072e9469054837f1bbc2c341b78dde09ec13b80e90cea26a402586b10d5a4d0a025c6b30d5a1abc33f80811102012ca1b8c6e8097012c00041af9d323a140b18e6e835700a402241a79a7e07dc76a41a59dee3b1c5788f04834702048f041958d0607bc71e418982aa35220c0c0e90d5a15c435886ef0802040c32092fa82eb084c5b641558f8a341a0a7cefb07b23bc20a3c1c3028e070c17c8d00828f0bac5a38b2f035e2d3a0a1d16327121f020a0c34116b9021e0438626826f01d40188eec826312e4779412f9d4a39e40b18e8e82270cf408140e7821e044459240e5971a043406cccd1021e2d72069c587096a1aec1da8d330d7e09342008f071e0607d403a87a9011e47c41aa80d316b9035e19c862f026d0346832906307be41a205dc3df1dbd02c60df8ea6802f00340748641002e198c058849f24662fac3f592290e7249043bc85e90ae2160c58a873d026a2c640e880ad077e0abc0a340b1802e02c49288aa4816302c4580883907a502c69578017802e2c04074800d162a0344332849d08e2312490687bf0a0607a456787790e722a940bf80f7011a0f5c0e98b1701ae02c457a82a715b602ec2f140d78bee0ffa068cb15156e034400b8b0101d2003424e8c49159e240457a83cb035e2b6c2378189280a07bc39f824b0a0613e424b817f111a2a92068c0e9001a03442c1801701d24f9424e40d18bf62c5455b865f002e2c0422b80e9001a12747d980d118922a942b88357159e03dc0469484802f039458c80e9093e2a940068641026248cc5f58b1f0e721de400b87eb0e7a45ec2b880ad018604d458a80d70c1e504c567401781d2127c5528131163e18f43d08beb0ef248cc39c80e5163205d449d8ab700c2036432e8acf0efe053c6c18adb10022014114915f238e22dc4588b1506ae)) (q (ReplayFast.packedGroup 6 0x1dc00180d5225e0b14815876f00aa48d47f9882b006e05a47ab81d3219a447c0c282a304ea0c445a342c5800601dc0b181671fe6447c63d895b04ea09bc02990e322124334a0b8fb681ab000c03b8039246a4c648158fb702c6059c7f9911f0b7e09d406a80db03aa3d32160d0270ede3fb2158d0250ede3faa157c41b082a12246c3428187f60eec1fc408ba3ba022c14042a185423f32156cf7507be3de2150cfc907be3f1a14fc6d900910a4e3118292853709340f791ce852716cc3a44291a7c61f9c39a428b85160a441f583d922710a4689283e122590a360e9835909b10a2e8a0841122690a1689b914307be44aa141c209004a0a0a121ceb904863b2a0a9c153112e22848af880b082d050e08185751a0103a621481428137026c0744195832a03a213fcd9d01d101d603a80e884fb0ab4074410b821603a2027c04f01d1030e06180e882b7056c074427b90aa03a213cc7ef01d109de1e080e884db0d7c0744109821203a2102c20501d1099632580e883af075c0744261852203a212dc50301d1095e14d80e884ab0a8407441bd837a03a20f2c1e501d1080e10180e883df07bc074424f85ca03a200ac01501d1093634180e8849713ac074423189fe03a2038c07101d1089e6ba80e884434d6c074421fa2f603a210dd18501d1086699980e884274de407442118e7a03a2107c9a101d107fe9f280e883ef206407441f58fd603a20f9d2f701d1077e8de80e882b3056407441d3a3b603a20e5d2ff01d106fe96280e8836f4b1c07441b5a46603a20d5d1cb01d106a633080e8834f19cc07441a38bee03a20cdc5f501d1066631f80e8831f199407441818cee03a20bcc67501d1028e32280e881331904074402b80564e9204ac3e11e11019e0e6826c80c30184074401da73a03a2007c0e9089219140cc801d01d2003c04c8808801f455c9b583fb001e019c04a83ab08110256233806ba41a03a2033c0e926d60fec0bd8467089219141db83b1067e028c1b5806b066a019c03b87b7258d019e07480670bee0eb2035d36b05e201aa007c0e9089219140cd809502f60a3423383030602003c38283b701461edc0a4415188760e0a0a7c381189e0e8209bc76d086d00768ab801c808309f4142804127d504c637c80250df5047e11887aa810b03e437c802508de1bec04287b881f3132c01286f881eb11c40f440c9a3e231540468b76818b116c6cd40b583822eea058cedf1dc60f7c76e40979ffe40041ef8ffc810f109c3fb87f9109e21c42d740858daa4b7a040c0c9097901d631f85f70b7e16c42de8d9080bb021c1b7401b81d201d4327801b113e4bdc04b805c803702c4222822f07f608bc00d822f00ea021420781b5088a19940d980150b060bf437c8ecf0492157a03ac0e9054201d4006822f003603a404083f1016218a482940b1845e0e62040c07501d20214117801b031e370203ac07501d200341178085065e0fec314808101622ad476740b18c8a3d1c076866502f6031408f843081030cbc2018080815f053c781409b8c8a199404d85530a72124c07c81510d22247a042c08500aa263448191da810b199498b81b300a6103ca1740819d9e05a4737407581d2202404a80990892191402ec19908e20b02025c6d500931be401286f0808b100408140258d6606040228075004a1ac435686af0dde1a6c12080e91b3a0124130826723ba02040988f03103e239c3d48ed5053e1c6463787990dfa22040d480f51dcd012612086ef0302009402286ad0d5e1acc03a86b10cfe19f4331804b032a02bc05882790116021440d916900ba38f46e187bf019e012416c8891191243e2058c1950dde0eb40ca86630d5a1abc6ce8045004a060435986b10dde19fc120808102623c0c40d87a922d2017471e8dc30a661efc06780b520260f9c7d240afa1b21e64870408584820214887912721e244a414f847906a20e42042c0311af20bdc7ad9105053e4512040c075026e04c47ad8ee080bb0b541208c89075a444c3cc91348093103c9bf4045804a1acc35686af008a0124040805d04c2021405780db01621e6476740af81621e6474d40859cb602bc72a40818d5e0124022895704ce020486b8f9d01b6413a040c025008a01244ab82670f3243447cc80db208d012601286ef0092255c35686b1091a1acc357817880931abc02280250092017676687991d850126377858b0d5a1ac42c38641010248f402e80ab00910206042807d0ab10116377858b0d5a1abc022821b0b0e190401286b30d624e8402580810346255c0bc81a70f32417a0bcc58b0b0e19046ce8053009231ec886838102f1069e0ca804b004a1acc3578f47034e24041f3928d1c6e404c0bd83010539069e01286ef1bfe14cc71e8937034b008491a41a381021bbc2c581950b0e4e841d6821b00961abc28d80250d6619f43f881a31bfe14cc71e82d5034a1e6477e41a58d5e1acc35886ef0d3609046448829238217ec2cf87991de6030475e41a38b0e4e841d6821b12021a342f483e720261efc98a8067044e4a343cc8ea681031bbc2c581950b0e19049d0804b0d5a1abc6ce8045004a19fc0d285f10d1a17740d182791d364a340bd91570c4e0cac040807105e2397406a8e4a8347414c70c90ef03be4a340d18626834b1bbc2c5821b008a012c0ca85870c824e841d686ad0d5e) (q (ReplayFast.packedGroup 6 0x4dec00e814524c20f6a00ec6b9037e01a412080790039065e039824100d2075c08581c502321ae40df819b26ca474427a807903c2065c00ec47506e6007485e41978482065c10683fb0422123c16941c5813207120ebc06901321b6427486b30232071628a914f169609ea085c073048213d4273819b26f60924034819703ae042a0cbc2bd057606fa0cac241094501ce0ca8197053e47741208073038a09241d681ef0659071612080b3048202a20cbc29f23ba09041d685e7032a0c2c1fc846b050106561d6842e8283050475b800104a63b5a0a0ceaf1dc60944767411b84360cdc48b4113839a00fa071c12d0137071414b8e7c8097012c0988dbc810b161c0d391aa81071dcc0428083015d02163b9803f03b606ec057408381c63c32027c09903e9010604182e9009d00fe0a0875b04e500be0c58193005e4abc01f801b01564c343468f47243a09545a284a712fa010201fc017005e076462592af034e028c00e93e3032e103c08d943301360a440898004805f069c051817b010a00bc01f81e50fce0da40bf8bad0d764b3a042c1a702f6161c04284ad075a081410c81950a2a08d2142c0a300b60c1c14688f684db09b401a876f2632170a13fc18f263201bc0d8801302b509d62cc85950bf509361568f72835b08ec0d687b2823f18f408f4243a0aa416c1ef9056847b3c3477e83e11e0d088e293845881ab035475041ad881e01aa0a1c1430ae207fa0bbc5750205050e0068143035a040c2ba80451a862f845c287a1044603bc0bb8227834634ea111c1030aea350c0a18b85087206b45f08901062a33a415c8d3a8287040c2ba818b03fa050a0d6c1ad020615d410341ad801a06b40818575008a08bc0d1819b01de03c66a18d3b01e22e144f19399091506b60068223020615d40e681ad045e2e12111c1030aea00340e08be0840f0b746a141fd8f8a350a0eac1d51d16058c73a41d58b9a3a341ef8e8883a70afc017416181a20a840b0849c835b0764680418584b233b409d8be8825f04bc80f40e181c23f920b0c165012d04be80e83df204503867f383df1fc502c625680e102d202c2021c2ed044d00fe01f804303a5019603b805911fe0194387411d891a039612f80e4822b118c0ae40e58b4e0d32070c1570bce39dc73983df1ce9036606c83450222039206fcd1107ed02ce04a85fa80c70ce40328063287d0276420832c812b027404a81a3062a0814059409d802e068c03b83150382076406f809d00363ecc6188b99179e0fec1598bb7079e1d6c77183271dd102766c381d9039a4a3459a809d08e203b498683cf00ee1be42518ed707f6354c17d40df834606640fa818b245208442c380df0186210424640df88ca08442149433036605f4217831503220e9c6a9843b265e1b8c0b040bb81763b7206dc3ad095902960cc817b22fa1f9c313803f014902560d18315012a218a06acea307c23a7a04ac5bd034601dc0d380950a821be411e40d3891210f439a8067000902be9958ea6812b068c2c3407d834e16c42de8199174609fc3d88ac9082a00249fc862680a302640c04005800a01f406980af00a237b404a803f1c0e0454214853c819707040e68b2a812b0014111407d81a60014057805126be00fc1114051800a034c77d8f0307c23c2a017c179034e42842df85450a6a037c3134025809604c41264005802e0254785802f00a213bc0248131004a1a24002934b0f163c4a028c0951e163b940988793000900be04a8f0b00963a9404a8f0b040e4fcc6aa80951e16034c77d80d5040e4fcc0178ed9025e38147658f1100a20904121811d0dee0d1c78940519d4a11f418e80db0532398c95b807d254e016c04d80ca805f3b6409782071c0a3b2c7888ea508fa034c77d80511de239e4017800701c200f475c82430d56403c18e882901b60a648e0881d1cc607f494281ad0b46044418180c10826146c00e80a681c3355475240d59d4a424c56a820727e6355204ac0d30dd202540bc81a71bda161c2a285350a82189c06a812f01bf010c07e88f51f15035685f83c90535034e14f8f0b075a1e4400240959de23c2c1ef8efa806f0f7c988879d1fc500ce0698095006e000c06a83df01be445498890ff01b63eac98c803301c23d4a06fc16702d20b0206ac0d52222059c0b482b081ab4c4487b80db1f524c6401980e11ea1034e04a803725e2034c89f80d50f36445206ac039262243fc00180db26323eaa069c0950072034c01b83e10006035488e80df26323ed206ac03902ce035206fd31101b6441a06ad2352051034e04a92f1007200dc0bc923501a600e498c85c300de004c00181d511ea48a2069c0030b7e1e5c7fb8163205d025601b809501a63bfc1ef8ef4812b025477f40d381a616f406a40d38716001486781d5000635cc7298ebf0546037c0218e7f03a6058c0c28e93168e09d433d80d284eb010c0d381790a6a189c2ef82b5052630bc41b40dfa2da03563cb8f18806f3c3c01b913b00ee035489783d9050a000c06f902b00aa1dbc4158ff31eae05a488f827501c2442206fc00300ee058c0b38ff3223e31ec13a80532212036c7db40d580724e9491a85bf20560b147f94037a27600dc8a183d9225e00e406a902b00ee4c647db800302ce447c06f827522110b160b1800281ab00dc8a183d9225e00e491a4037800a) (ReplayFast.packedGroup 6 0x4c09980171a2a2db4683843924a2008a009c1a302fa083c3c1877f08d610a40248063002616f403a8173024e1504015861a8047156c1e24021869e005a00fc01707ba003e25f817e8017045c1e24005800217ec2de813310c6001403e928d093a014409e8395034a02ba003d17d02f614f40524005834e16fc2d8817b0a820292000c001016617ec004800b0026007c1158005251a30c47d9800f006203da002c01f0026002c004800710c617ec00084ad034a001404b813d00a20a9c2c3401f8026002c00480070002027c448801f095a069404b813d02b2014200fc0010012218c448801303264a32009c00b10c602cc0008469002601cc66f4013834e11a40d9830d0456007c1d3820e8017002443181a70002002c07b809f00c2004c9e4400b8012002c010928d02ba061404b4021a61a004e43181790bf603b490e80ab240a057ca068dff086e0a52005c00910c6069c2fd817b18620fd4005826d261a3d1c058899d0509002e00483e707ea0344000847d000e251c0ae812e8013218c0d385fb001205ec11081df029214e42c340098166218c000830d091a0fbc1f681790bf6002410f82110b5a2a0c4ce805b00463fec13e8294801302cc4318001061a12341f783ed002e001c0bc85fb02ba10bc0e5802f04ea17140949361095a032c0c281d11d15001e43181790bf60004186813301de010c1bd91c90b66106c0424005818e03da000c00110c602cc2fd8021064a0014256931104d6001c63d85c1006a004c944817b120d001e0028863095a4c4406880b3002e0c8c0d382a102ca002c04b400590c602cc1918325034e05e4003931109020fbc1f680050012247c46e85868013218c0bc85fb02ba002431085c500d600be3a381ca8013218c00b8009034e05e42fd85b90c4e010c13a81d5039600ca004c17d02ba0912002c01710c6069c0bc85fb000a052448f817b079a06146ac400590c617ec2e0821b002e00dc002802f00ce23749144007802e17ec00380b10b8200243ce80ba806f14dc39a40099dc61e64786400790c6005c15780b3064a0c8c0d385fb04d600d40038009001720d491a81a508d24b02004c2e705c60382003c0b3064a005c1358323006e0024003805504fe04743ce8185203d002643185fb002e0abc01a806f0012002c02380e102c6014c80f404782d2059c0298fba806f218c2fd80b3064a005c157826b006a0c8c1ef804700f605a401b407b90c601bc00580090bf6005c157803501c2058c80e8053819a056a023c017000e015413f811d0f3a061480e4035834e31ec01a85c102924a2490c81df025100862fd8863000200842568053008e3d1c42080738186161a029c1791f664a340558f4705522d12010c863034e17ec00093110042014c13f80090016001c01a8073106a056c2348f850f7d01ce06881b302c211a492183e680a7218c988802101a202cc12f81330bf60694029809700e60034030849d0656490c15383e680e704f40b280510542490c0948c7a80a703440d3817b18623ecc1f381610b4e14cc0a489b903e500862fd8021251a3ecc023c01700630704028402184fe002400380ab1f0a3d1a000c1f1016617ec1218001091a008441593610e1e45f4946930d243a0ebc41a40218002123409982430bf607c4003805504fe00c49468fb3002e04f40284001802e07c4000802100aa00c680c901707be406a010c00103e200c4010901a806300040f8802103ba4062010c06f106a16a40104001848607c40b1800126c23f7c7f083df1fb9000612181630bf600040188fdf0b821e5c87e40318bf60f7c7ee85c10f2e43d2000c1f100a6011c1218163016609bc00081e304c617ec2cf82411fc23e8c87d90d521e617043558031008604fc09c90c91052470440e8495018235e403d851b0532336c7a64051856e2f32021c133043603ba00ec051003a090406e804300fe062c00b80730482007402880dd008601fc0c38069095a02cc04a8241039a48a40be82110212500c25183cf02da010426983f709363c32039c241003a014406e804300fe061c03484ad00e64a7400b802f039a102a03fc18700d212b4059807f00e6100c8ab868d251901fe1979157013a4a32021c0dd048202540288099009e01a42a285350a86069c0e9821301664c2c0218083065e01fa041c2411b020b4420a84430bbe0fec0d9928d25a101fe12080a90281010e1208095009e084c03481d30a8607dc0828c5b0086123406f807e8087090404a804f0a8607dc62d806903a602cc10981a70a6a02640218151083e189c2ee842e80870414027854303ee01a40e985452616090404a821301ba01441fb830b0086020a082c04f0a8607dc03481d30a8a4c2c12080b300a2025410980dd28060d9c0414043808608fa06ec2410df201e6034804e80e7061c03481f080b310e468a40518482013c0348076803b01cc273801c807b0ad400b401d80e60144120801d00b2240a00ec073007a0074034819b26f60bbc27380990302063c9c8946d01ba091a01ec4f300e5007600e84e700e50076120807303ae042c00e82410cfa1334267803d169601460d5861d00d2014201ec75500d206fc13c8617007a09a428b8217042a008c1b0836d020a0e7c08a83f8803b09040398069038a075c08581190d7206fc13c80790c4a066c8e89365032e)))) (q (q (ReplayFast.packedGroup 6 0x6ec6ad80251d461e4400180218042036a00fc005001a06ec05c8e55001a001420c8103013207d4005800d000a106408181bb0172365c7b8801f25ba1e44001814b00420932013c7390369007e00681bb000a02e47b88f790b42395200ec00d0376001405c865f0d4a2df41fe84ed1151004604980e900010036006818b001a00140cf9229003a05dc08181b500221ce41ba8b4e80230074081800d000a02e432f819f069206d45ca80110e722d1c2a88b7c803b067c0069229002e002c00280b9069210bc00f8b3b003a1df414480ee803f00340da8739085e1de40cf9229002e001405c865f003e009c5a790ab08ba204c42186e5168e0804596817f0472250a013c00d085e1de40cf9229002e001432f8323144205fc11c894312021a84678822b03ce00a200fc00d036a10bc36e83490e8e007c39f83231442053435e83650ee6068c0458072803f00340da842f08ca0d2400b80050cbe2d3c71e91c3256a068c21d83ef07fe02d41868486801b00345b6801f1286067c95780170016007c24c8005287a376a00fc19f255e005c00580050172240414485d0801b002c00281c708ae236c3e2915f10da25ac0138943001a005c00288db10261f5c05c865f120211ac00f85d104b61ce41a58c6f16fa041c6fe8102801b05d4006824a804f071c0058457000a236c8af886d12d6009c0ba800d04622d3c0218016804f005c09d81c70016115c00288db22be21b44b5881110b61f14021802718de00bc20481ef06622e0a013c0170086071c0058457000a236c8af886d12d602e432f844d27724fd411886b5186a1cb4081872302ee143c03f877905e608e42e8817f1262490c64f4005800a2e140c5820704b611ac2378017055634040218c98801b11342258b46800b005c002800d036a1ce40138c63001600c40dd8d430c7a073c026817f1932288404a4031804e06ec0c1800d18c610d400b80f11a7634f415c80a0801b0d24002c005001a066c099400d800a01d4034800d0062089a03ac075004e06ec0c1804f0192050c79d4075800a009c0c18079014d001601381bb0306067c04f80a50b0e01d485e85451056081c01281ad000a17942564075804e06ec03a40a5804e06ec0c1804f014e03240228f3a813f009c0dd8183013e029c06480450b0e3cea04fc09903ea151c03acc631a02005c046831907c63cd479993111c8d00be3e28ca8804f00bc01381fd089607f4118800d07c610ac0ff85870336068c13b81230062324a013c09f004d004613081b5085e119421e8010804f081c21e802f020600340dd8183033e350c50a880108ca10bc0da826122be0294008d03b064207b401386d30022325c0f592b300e902960cf8c99091e462c06280ef01432404674409f86923402017c1830016312404c819f013e12740fa8069004a001418a802e813f4a7c217809f0efa0074610409f9892060c04a81bb01de03c400b409d80d207d204bc42902e5024e21480f880bb10a402e408588521502016c4290059020e214943280ff10a4360407d885206da03dc4290c4d01d63a789ce80d710a40354073862a0002035ca1d25ea06c2033c429085e1e0c480845f013207d403480b309a203e41a68001082a0082031c473028d00c60dc803080c306ec0a9405b84760aa202cc23b14e901561f2837080a70b0c059404988da0892023c241051d010e0ec81bc800f10a42d885bf000d008e0118b9500860d1401180d90ee604b43ae897280873524011c3450ee604b40118043039a18f4086804725da1d6c081808f1e5201241ae8b2d19d501269d38e7c808f0734219875b023d010e5c58023868a1dcc096802300861d7c088834507ba3fa491483ed043e064421740438ebe04441a28773059d008e3af84330086011c4a181cd13c6008c402810301de22c405f819b02d5011e3af811108660f0c199922904ba0d6c4298b2f0ffa04ec11640438c6a1d7c0888433068a1dcc09684631fa207340218943046638ac0334043868a0fdc43a8fe880770fb4072403786ee0a9201ac3ff1d4100ce6e282231ca211dc77840318cba04f40878637128a0ff4011931f0f1e024a017c175031200aca0e868d038500ae2158058804314d40bc81a70a820e3c313401f885214ca00cc03b00320282009c0392219001610280048017002c18a8017001624043cc879d07ca0f441ee8013085e0d240da801f05aa008471e91c303361794012828b24be08f2010c42f08ca06d41a489010352066c01285871c7a02648e18e450539007e607817f144231f2009c3d107c6002c4808cdc8017002c009801707ca0f441ee817f1e3a303a009c00b002e0f8c1e88cdc80170084009801f08d607a40288339085214cc107877f0f321e4c1de801707ca0f8c0ce800b00661dfc3c1802b08d607a468a8d0d05922db40e18c850c7a00bc20a803080671dfc39f8229045604dc104814f050500c60cc842908ba211445d880f0b1a200ca0781a103f100be23581e91a2a1dfc3c1802b16da18f4686865d0e72035c39f86ff0e0e321468085d908ba37b492a818d020e0c24625402b867205ec22281250eca329c317830912921602005c0510056055468682c90b1e18d432e85d3001622e45b688af088a460c0838b1c8057343c684858f068648ba009c01f0f320ef401080f504ca005c1f283e3033a) (ReplayFast.packedGroup 6 0x6e0018001000e088403c8349039100660018005080e3a8a00ac003000e00140068245000208841868c3319f2033c23091c9039210bc034813100410036000800902ba002e2f4842e801300240028001034602541f6800d00163a6a006c00108be122422080070442001403380d28013000400a848d003200540008009021200343b9821f000e088400283ed07460e9c00d811b01c5006e3b98001000e088497e803d0725006600a800105be002200ac00d0002002422f80832806087c108810902fa005400c843d06420c9400d8d530082108a00dc01d0ee600040038221000a006c7748113008d00761f2801a8033005400080090212003400c800b0ee600040038221000a3ba401f81cd1f8a40d41aa817e80371dcc00080070442001404d40198002117c0419403043e08440be83ed0906354c9a38328802b003400494030002042400382210bf6005419282bb057a03cc0df802302fd005600080070bf6084408482211c3601e4011800e801b00040049403043e0844084817d000e10ec1f483670672456c2548049041610fc58e400980062f94000800704420024597800d000e00140e68e68801b000c00080070442039a004c4bf0001001e003800d025204b40008015036a006401292670b7e002200cc007001a068c0964015800e003418a812c801b062c00040078002062c00380150346001c00c8377006e0d8c00083e9002a10ec002929508ca10bc0da81cb1bfe1d3403c812b01021f34081801b02f2003200dc00500650066003801500f2000421d8f21000e005400c81a3252a4aac00d88d7046e095a00dc007002a068c095800108763c8400d4019800e00540d1801d06f2000421d8f21252a007c00c802700370d2400d4027800e01e400a401f8002288400285db165a0c94284401d800210ec7908007002a086c10081a3003201e400dc003000a02f413887351ca1005600d80b2800f000c000843b000a066c0038377032a3c8400d86f91642101c0e68ea2800f066c000843b000a001c0ca8f21002a006e78e8000802b000c5cf40078002086c0cd8315000a0ef41f786f9002a001c7864015879e2cec6168c25039a0dc2003c6f9000a00043cb878b1e1e17a410f92291d4500160018007000a00540cc807c802b000400d8077002a001c48081a50075006e0008077002a0c8c12b8003000e0c54002cbe50002062c1a48004802b000c03b80070002005418a818b003609dc5e38be104ae2cbc91482db144205fa00dc007002a0c540d2807700020fb4032935100ee000402b826700de00e400440158002062c00083490006001c5f280058006001c597922917da10e4002400f800204243b9822f0e6a209c0fd8f3f02263d62003c001043e0424117842f0bd2001c2fd807d0132008c009800f10f5004e78e817e800f068c0094001802a006c00084710346001c049837d00e5000600a81a300022db400a801b003a004c099800103b24874055806d016e2e12009c4710126004c6e7807324ce0ee46de401d862a005200dc003179a000c1f181d9002a000459780512486113412d824b046205fc22889430fc6109c23f833310da215c3c383150ba10056001801b00a2007400a80a308a9005600a868d0bf5005600e80690029007600d800102e9006e0018029003a007c5e693f5277208ec00d824f0d1a00548d781e5252217ec639837900fa1414143401f8006009c0ec8029095e007422380f504622f9400f85d10206050c24780cf033605ac2c38fa6803f111c118824b01ea171c12c801e80530074000800301ea2cba00ec00300020074597802702f608ec8d793e315d22dac7fa80fd0f9e146403d401d82fa0074013c121004e00045b6402780060004624802702422d1c18c83e303b22cbc07a817f007a1d740438170804f000c5f2800110722e2a00ec23b089d003654f805c800b002ca0e4001800a003400081cd1a0e043c0058170800b0f8c002802b00020734a0e8188801b00140158001039a1fdc4018c0d03110016001800d000a016c5e6400d800a00040e683e3003a05fc006800300b62f9200ec003000a00046248103129a20143fc801d01ea2f9200ec3e3039a043c0b840058002073400580051a0e312c21a941c800b000c00580010306001407a81e901f611bc0314005801600040e6817f000a0234633800d8c6e073a002c183000200f40e6842b001614ba000c1a3000600141f181cd000201140818587011e253440388050fca1fe4075816f015a04d42e1800d17c100060e6801d062a05f4035804b000212cc13f808501a900760e6801d062a0044235846f030a007e0ae80cf091e3d8a00ec00509420c540018be107fe0f8c0e6813303a2022444a87ff02de05c412c810d00a605fa006c3ff062a3a84099930308f5001600681a3039a0c5468085870009003600181cd03460c545e6817d1a020014042806b004a01ca002c13303a20ffc01a930320f1000e001819f003e01a4081801d0e72001403880ce800b00340028003003e01a408180610e1a023c00b81bb030602e401381a31e3604ac0538f5d00b2043c0c440278006007c0348103004e007200fc00d0376001405c801f1eee013c0a1401f809e067c002800d0376060c0bb81030da6023c79d4003801a001420c8103013207d40cf8005003e024400684190206)) (q (ReplayFast.packedGroup 3 0x34039886302fa02142c3400d8002000c231809280170004001800b043d000e0008007044248a40068001000e088400a80a701320274001800d0002001c1108015014e00146ad801917ca0c5404b8465002100660018007000a39a40008221021e2cba00ac001253e4dac00c400d8002003494e800d00020c9419080150033000c04a8be5001200040038221069200b45e38019173e01545974019800602545f28001000e08845988ba1176a043c10e8fc0802b00040038221245100360008007044248a40018001000e088400681ff009e0722006c005000e003400a81af0002055c9f9801b00320c8c067848f1ca9) (q (ReplayFast.packedGroup 2 0x20c005819b02be03fc0808a83034604240be8007044205e40348023192e4c4c02e936b0876003a002c0010006002c0cd8211000a00340c3805f036900360008003043e002423180830016066c0af80ff133a068c08480070442001427381f50132008c101918f02a205fa005c0010006084400585fb143a) (ReplayFast.packedGroup 1 0x17001a001400581a303360004001846302120024003822103ea0264011842f002637fc47d400d8002000c10f800908c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33788 : (runProg 6 (evenMask 217) (s33788,get4 s33788 0) p33788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h56 h60 h64 h72 h76 h80 h103 h108 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R Z7301 u80 80),(R u1 Z3 1)⟩,⟨Z920,Z4416,Z920,Z920⟩,⟨(R u29 Z1470 29),Z5340,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6369,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R Z7459 u80 80),(R u65 Z227 65)⟩,⟨Z1038,Z4687,Z1038,Z1038⟩,⟨Z1637,(R Z5534 u103 103),Z1637,Z1637⟩,⟨(R u113 Z2508 113),(R (R Z6764 u4 4) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7661,(R u65 Z447 65)⟩,⟨Z1195,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1195,Z1195⟩,⟨(R u108 Z1859 108),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2713 113),(R Z6857 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4174 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1357,Z5163,Z1357,Z1357⟩,⟨(R Z2051 u56 56),Z6054,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u127 Z3042 127),(R Z7080 u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7345,(R u65 Z32 65)⟩,⟨Z957,(R (R Z4498 u56 56) u120 120),Z957,Z957⟩,⟨(R u93 Z1496 93),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6470,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3679,Z7493,(R Z294 u72 72)⟩,⟨Z1111,(R Z4915 u76 76),Z1111,Z1111⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z6785 u4 4) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z502,(R Z4075 u76 76),Z7725,Z502⟩,⟨Z1229,Z5057,Z1229,Z1229⟩,⟨Z1931,(R (R Z5770 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2768,Z6893,Z2768,Z2768⟩⟩,⟨⟨Z729,Z4212,Z729,Z729⟩,⟨Z1393,Z5206,Z1393,Z1393⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7110,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,(R Z7408 u80 80),(R u65 Z69 65)⟩,⟨Z989,Z4547,Z989,Z989⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z317,Z3724,Z7533,Z317⟩,⟨Z1137,(R Z4947 u76 76),Z1137,Z1137⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨Z2575,(R Z6806 u4 4),Z2575,Z2575⟩⟩,⟨⟨Z524,(R (R (R Z4108 u56 56) u76 76) u120 120),Z7805,Z524⟩,⟨(R u93 Z1293 93),(R Z5094 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,(R Z5830 u103 103),Z1961,Z1961⟩,⟨(R u127 Z2831 127),(R Z6943 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u8 Z782 8),Z4248,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1415,Z5247,Z1415,Z1415⟩,⟨(R u108 Z2178 108),(R Z6234 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7189 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R Z7432 u80 80),(R u65 Z128 65)⟩,⟨Z1022,Z4615,Z1022,Z1022⟩,⟨(R u93 Z1581 93),(R Z5483 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z6742 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z367 8),Z3794,Z7609,(R u8 Z367 8)⟩,⟨Z1170,(R Z4981 u76 76),Z1170,Z1170⟩,⟨Z1824,(R (R Z5668 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z6831 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4147,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1335,(R (R Z5134 u56 56) u120 120),Z1335,Z1335⟩,⟨Z1987,(R Z5982 u4 4),Z1987,Z1987⟩,⟨Z2978,Z7045,Z2978,Z2978⟩⟩,⟨⟨Z800,Z4336,Z800,Z800⟩,⟨(R u60 Z1431 60),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2220 108),(R Z6309 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3393,Z7232,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7308,(R u65 Z20 65)⟩,⟨Z924,Z4442,Z924,Z924⟩,⟨(R u29 Z1476 29),Z5350,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),Z6382,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,Z3649,(R Z7465 u80 80),Z247⟩,⟨Z1042,Z4702,Z1042,Z1042⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5543 u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6769 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z465,Z3881,Z7676,Z465⟩,⟨Z1199,(R Z5014 u76 76),Z1199,Z1199⟩,⟨Z1863,Z5736,Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z6861 u4 4),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z693,Z4183,Z693,Z693⟩,⟨Z1362,Z5173,Z1362,Z1362⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6070,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3049 u124 124),Z7085,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7375,(R u1 Z41 1)⟩,⟨Z962,Z4508,Z962,Z962⟩,⟨(R u29 Z1502 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6534,Z2329,Z2329⟩⟩,⟨⟨Z298,Z3688,Z7503,Z298⟩,⟨Z1118,(R Z4923 u76 76),Z1118,Z1118⟩,⟨Z1736,(R (R Z5582 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R (R Z6791 u4 4) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4083 u76 76),Z7745,(R Z506 u76 76)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5064,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z1943,(R (R Z5784 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2778,Z6914,Z2778,Z2778⟩⟩,⟨⟨Z748,(R Z4222 u103 103),Z748,Z748⟩,⟨Z1401,(R (R Z5218 u56 56) u120 120),Z1401,Z1401⟩,⟨(R Z2158 u44 44),Z6138,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z3169 64),Z7135,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R Z7415 u80 80),(R u1 Z100 1)⟩,⟨Z994,(R Z4560 u103 103),Z994,Z994⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),(R Z6719 u4 4),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3738,Z7543,(R Z347 u72 72)⟩,⟨Z1142,(R Z4957 u76 76),Z1142,Z1142⟩,⟨Z1789,(R Z5627 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6812 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z533,Z4122,Z7835,Z533⟩,⟨Z1310,Z5104,Z1310,Z1310⟩,⟨Z1967,(R (R Z5848 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2927 113),Z6956,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z786 8),Z4262,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1419,(R Z5260 u103 103),Z1419,Z1419⟩,⟨Z2204,Z6254,Z2204,Z2204⟩,⟨(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z7193 u80 80),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨Z177,Z3594,(R Z7438 u80 80),Z177⟩,⟨Z1026,(R Z4627 u103 103),Z1026,Z1026⟩,⟨(R u93 Z1591 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R (R Z6749 u4 4) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3816,Z7635,(R u8 (R Z374 u4 4) 8)⟩,⟨Z1177,(R Z4986 u76 76),Z1177,Z1177⟩,⟨Z1847,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1847,Z1847⟩,⟨Z2628,(R Z6836 u4 4),Z2628,Z2628⟩⟩,⟨⟨Z577,Z4155,Z577,Z577⟩,⟨Z1342,Z5142,Z1342,Z1342⟩,⟨Z2000,(R Z5998 u4 4),Z2000,Z2000⟩,⟨Z2990,Z7057,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4354 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1440,(R (R Z5299 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u108 Z2225 108),(R Z6318 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3401,Z7245,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7312,(R u65 Z24 65)⟩,⟨Z930,Z4462,Z930,Z930⟩,⟨(R u93 Z1485 93),Z5364,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2307 45),Z6418,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3654,(R Z7480 u80 80),(R u8 Z263 8)⟩,⟨(R u93 Z1077 93),(R Z4904 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5555 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6776 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,(R Z4052 u76 76),Z7695,Z475⟩,⟨(R u8 Z1204 8),(R Z5024 u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z1885 45),(R (R Z5743 u56 56) u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2752,(R Z6874 u4 4),Z2752,Z2752⟩⟩,⟨⟨Z714,Z4196,Z714,Z714⟩,⟨Z1383,(R (R Z5183 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2089 45),Z6090,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7090,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z7398 u80 80),(R u1 Z45 1)⟩,⟨Z971,(R Z4524 u103 103),Z971,Z971⟩,⟨(R u29 Z1506 29),Z5422,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6554,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3710,Z7510,(R u8 Z303 8)⟩,⟨Z1122,(R Z4928 u76 76),Z1122,Z1122⟩,⟨Z1755,(R Z5600 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6796 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,(R Z4094 u76 76),Z7761,Z510⟩,⟨Z1254,Z5071,Z1254,Z1254⟩,⟨Z1948,(R (R Z5798 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2782 u120 120),(R Z6933 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4231,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1407,Z5230,Z1407,Z1407⟩,⟨(R u108 Z2164 108),Z6170,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7148,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R Z7421 u80 80),(R u1 Z104 1)⟩,⟨Z1002,Z4583,Z1002,Z1002⟩,⟨Z1553,(R (R Z5469 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R Z6726 u4 4),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3759,Z7567,(R (R Z351 u72 72) u103 103)⟩,⟨Z1146,(R Z4964 u76 76),Z1146,Z1146⟩,⟨(R Z1812 u103 103),Z5636,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6819 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,⟨Z1322,Z5116,Z1322,Z1322⟩,⟨Z1971,Z5935,Z1971,Z1971⟩,⟨(R Z2942 u125 125),Z6999,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z790,(R (R Z4300 u56 56) u120 120),Z790,Z790⟩,⟨(R u60 Z1423 60),(R Z5269 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2211 u44 44),Z6278,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3325,(R Z7199 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3616,(R Z7445 u80 80),(R Z190 u72 72)⟩,⟨Z1030,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1030,Z1030⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5510,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2457 u44 44),(R Z6753 u4 4),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3830,Z7644,(R u8 (R Z379 u4 4) 8)⟩,⟨Z1184,(R Z4992 u76 76),Z1184,Z1184⟩,⟨Z1851,Z5700,Z1851,Z1851⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6843 u4 4),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4160 u103 103),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1346,(R Z5149 u103 103),Z1346,Z1346⟩,⟨Z2030,(R Z6018 u4 4),Z2030,Z2030⟩,⟨(R Z2994 u124 124),(R Z7071 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z883,Z4370,Z883,Z883⟩,⟨(R Z1460 u76 76),Z5316,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u108 Z2269 108),(R Z6338 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3424,Z7280,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3471,Z7334,(R u65 Z28 65)⟩,⟨Z934,Z4471,Z934,Z934⟩,⟨(R u93 Z1490 93),Z5371,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6450,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z290,Z3672,Z7489,Z290⟩,⟨Z1095,(R Z4910 u76 76),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6781 u4 4) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z481,(R Z4062 u76 76),Z7707,Z481⟩,⟨(R u8 Z1215 8),(R (R (R Z5043 u56 56) u76 76) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1920 u103 103),(R (R Z5757 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2756 u56 56),(R Z6881 u4 4),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4207,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1389,Z5197,Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z6113,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7096,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,(R Z7402 u80 80),(R u65 Z65 65)⟩,⟨Z984,(R (R Z4538 u56 56) u120 120),Z984,Z984⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6582,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3718,Z7516,(R u8 Z309 8)⟩,⟨Z1128,(R Z4939 u76 76),Z1128,Z1128⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R Z6801 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z516,(R Z4104 u76 76),Z7784,Z516⟩,⟨(R u93 Z1281 93),Z5083,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,(R (R Z5812 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2787,(R Z6937 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z778,(R (R Z4238 u56 56) u120 120),Z778,Z778⟩,⟨Z1411,Z5240,Z1411,Z1411⟩,⟨(R u108 Z2174 108),Z6202,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7165,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R Z7426 u80 80),(R u65 Z118 65)⟩,⟨Z1018,Z4599,Z1018,Z1018⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z6735 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3765,Z7580,(R u8 Z357 8)⟩,⟨Z1155,(R Z4974 u76 76),Z1155,Z1155⟩,⟨(R Z1817 u103 103),(R Z5655 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6824 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4136,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1329,Z5122,Z1329,Z1329⟩,⟨Z1975,(R Z5966 u4 4),Z1975,Z1975⟩,⟨(R u60 Z2958 60),Z7028,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z794 8),Z4318,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1427,(R (R Z5281 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2215,(R Z6301 u80 80),Z2215,Z2215⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z194,Z3632,(R Z7453 u80 80),Z194⟩,⟨Z1034,(R (R Z4659 u56 56) u120 120),Z1034,Z1034⟩,⟨(R u64 Z1624 64),Z5522,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2491 49),(R Z6759 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,Z7652,(R u65 Z434 65)⟩,⟨Z1191,(R Z5003 u76 76),Z1191,Z1191⟩,⟨(R u108 Z1855 108),Z5720,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6850 u4 4),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4166,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1353,Z5158,Z1353,Z1353⟩,⟨(R u8 Z2037 8),Z6038,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2999,(R Z7076 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z905,(R Z4392 u103 103),Z905,Z905⟩,⟨(R (R Z1464 u76 76) u124 124),Z5329,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6350,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3434,(R Z7293 u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R Z7304 u80 80),(R u1 Z6 1)⟩,⟨Z921,Z4422,Z921,Z921⟩,⟨(R u29 Z1472 29),Z5341,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z6370,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R Z7462 u80 80),(R u65 Z232 65)⟩,⟨Z1039,(R (R Z4694 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1643,Z5537,Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R Z6766 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7663,(R u65 Z452 65)⟩,⟨Z1196,(R Z5010 u76 76),Z1196,Z1196⟩,⟨Z1860,(R Z5730 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z6858 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z671,(R (R Z4175 u56 56) u120 120),Z671,Z671⟩,⟨Z1358,(R Z5167 u103 103),Z1358,Z1358⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨(R u127 Z3043 127),Z7082,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7347,(R u65 Z34 65)⟩,⟨Z958,(R (R Z4499 u56 56) u120 120),Z958,Z958⟩,⟨(R (R u93 Z1499 93) u125 125),Z5398,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),Z6474,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3680,Z7495,(R Z295 u72 72)⟩,⟨Z1114,(R Z4916 u76 76),Z1114,Z1114⟩,⟨Z1723,(R (R Z5573 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R (R Z6787 u4 4) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z503,(R Z4078 u76 76),Z7733,Z503⟩,⟨Z1232,Z5058,Z1232,Z1232⟩,⟨Z1936,Z5772,Z1936,Z1936⟩,⟨Z2769,(R Z6902 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z745,Z4215,Z745,Z745⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2154,Z6123,Z2154,Z2154⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7112,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R Z7409 u80 80),(R u65 Z70 65)⟩,⟨Z990,Z4555,Z990,Z990⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6658,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z320,Z3733,Z7540,Z320⟩,⟨Z1138,(R (R (R Z4948 u56 56) u76 76) u120 120),Z1138,Z1138⟩,⟨Z1782,Z5618,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z6807 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z525,(R Z4114 u76 76),Z7806,Z525⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨Z1962,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6944 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z783,Z4254,Z783,Z783⟩,⟨Z1416,Z5249,Z1416,Z1416⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7190 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,(R Z7434 u80 80),(R u65 Z129 65)⟩,⟨Z1023,Z4616,Z1023,Z1023⟩,⟨(R u93 Z1582 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6743 u4 4),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u8 Z368 8),Z3800,Z7621,(R u8 Z368 8)⟩,⟨Z1171,(R Z4982 u76 76),Z1171,Z1171⟩,⟨Z1830,Z5674,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z6833 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z566,Z4148,Z566,Z566⟩,⟨Z1336,Z5138,Z1336,Z1336⟩,⟨Z1996,(R Z5986 u4 4),Z1996,Z1996⟩,⟨Z2979,(R Z7053 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1432 60),(R Z5290 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2222 108),(R Z6310 u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3394,Z7238,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7309,(R u65 Z21 65)⟩,⟨Z926,Z4443,Z926,Z926⟩,⟨(R u29 Z1477 29),Z5352,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6386,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z249 8),Z3651,(R Z7466 u80 80),(R u8 Z249 8)⟩,⟨(R u29 Z1044 29),(R (R Z4714 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5547 u56 56) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6770 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z469,Z3887,Z7679,Z469⟩,⟨Z1200,(R Z5015 u76 76),Z1200,Z1200⟩,⟨(R u108 Z1864 108),Z5738,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2731 u125 125),(R Z6869 u4 4),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z694,Z4184,Z694,Z694⟩,⟨Z1368,(R (R Z5174 u56 56) u120 120),Z1368,Z1368⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6078,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7086,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7386,(R u1 Z42 1)⟩,⟨Z967,Z4518,Z967,Z967⟩,⟨(R u29 Z1503 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6538,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3691,Z7504,(R Z299 u72 72)⟩,⟨Z1119,(R Z4925 u76 76),Z1119,Z1119⟩,⟨Z1737,Z5587,Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z6793 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4086 u76 76),Z7746,(R Z507 u76 76)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5065 u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1945,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1945,Z1945⟩,⟨Z2779,(R Z6917 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z750,(R Z4223 u103 103),Z750,Z750⟩,⟨Z1402,Z5224,Z1402,Z1402⟩,⟨(R Z2159 u44 44),Z6146,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3183,Z7143,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R Z7417 u80 80),(R u1 Z101 1)⟩,⟨Z996,Z4563,Z996,Z996⟩,⟨(R u93 Z1535 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),(R Z6720 u4 4),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3741,Z7544,(R (R Z348 u72 72) u103 103)⟩,⟨Z1143,(R Z4960 u76 76),Z1143,Z1143⟩,⟨Z1791,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2587 49),(R Z6813 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z534,Z4123,Z7844,Z534⟩,⟨Z1315,(R Z5107 u103 103),Z1315,Z1315⟩,⟨Z1968,(R (R Z5853 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2928 113),Z6974,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z787,Z4270,Z787,Z787⟩,⟨(R u60 Z1420 60),Z5263,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2207,Z6258,Z2207,Z2207⟩,⟨Z3317,(R Z7194 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z183,Z3613,(R Z7439 u80 80),Z183⟩,⟨Z1027,(R Z4631 u103 103),Z1027,Z1027⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5499 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6750 u4 4),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),Z3818,Z7637,(R u8 (R Z375 u4 4) 8)⟩,⟨Z1178,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1178,Z1178⟩,⟨Z1848,(R (R Z5689 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u60 Z2648 60),(R Z6839 u4 4),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z586 u4 4),Z4156,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨Z2001,(R Z6006 u4 4),Z2001,Z2001⟩,⟨Z2991,(R Z7068 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4355 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1441,(R (R Z5303 u56 56) u120 120),Z1441,Z1441⟩,⟨Z2231,(R Z6326 u80 80),Z2231,Z2231⟩,⟨Z3413,Z7255,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z7314,(R u65 Z25 65)⟩,⟨Z931,Z4463,Z931,Z931⟩,⟨(R u93 Z1486 93),(R Z5365 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z267,Z3656,(R Z7481 u80 80),Z267⟩,⟨(R u93 Z1082 93),(R Z4905 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6777 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z477,(R Z4055 u76 76),Z7697,Z477⟩,⟨(R u8 Z1207 8),(R (R (R Z5025 u56 56) u76 76) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u45 Z1886 45),Z5745,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2753,(R Z6875 u4 4),Z2753,Z2753⟩⟩,⟨⟨Z715,Z4198,Z715,Z715⟩,⟨Z1384,Z5185,Z1384,Z1384⟩,⟨(R u109 Z2110 109),Z6105,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7091,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R Z7399 u80 80),(R u65 Z62 65)⟩,⟨Z979,Z4527,Z979,Z979⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6558,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3712,Z7512,(R u8 Z305 8)⟩,⟨Z1124,(R (R Z4929 u76 76) u103 103),Z1124,Z1124⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z6797 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4095 u76 76),Z7770,(R Z511 u76 76)⟩,⟨(R u29 Z1255 29),Z5075,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z5800,Z1950,Z1950⟩,⟨(R Z2783 u120 120),(R Z6934 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4232,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1408,(R (R Z5231 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u108 Z2165 108),Z6186,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7149,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R Z7423 u80 80),(R u65 Z115 65)⟩,⟨Z1004,(R Z4591 u103 103),Z1004,Z1004⟩,⟨(R u29 Z1554 29),Z5471,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z6729 u4 4),Z2382,Z2382⟩⟩,⟨⟨(R Z352 u103 103),Z3760,Z7570,(R Z352 u103 103)⟩,⟨Z1147,(R Z4968 u76 76),Z1147,Z1147⟩,⟨(R Z1813 u103 103),(R (R Z5639 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6820 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z555,Z4131,Z555,Z555⟩,⟨Z1323,Z5117,Z1323,Z1323⟩,⟨Z1972,(R Z5954 u4 4),Z1972,Z1972⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z791 8),Z4306,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1424,(R (R Z5273 u56 56) u120 120),Z1424,Z1424⟩,⟨(R Z2212 u44 44),Z6282,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R Z7200 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3617,(R Z7447 u80 80),(R Z191 u76 76)⟩,⟨Z1031,(R Z4643 u103 103),Z1031,Z1031⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R u108 Z2466 108),(R Z6754 u4 4),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z406,Z3833,Z7646,Z406⟩,⟨Z1186,(R Z4997 u76 76),Z1186,Z1186⟩,⟨(R u108 Z1852 108),(R (R Z5703 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6845 u4 4),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,⟨Z1347,Z5150,Z1347,Z1347⟩,⟨Z2032,(R Z6022 u4 4),Z2032,Z2032⟩,⟨(R Z2995 u124 124),(R Z7072 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R Z1461 u124 124),Z5318,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u108 Z2270 108),(R Z6341 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3427,Z7281,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,Z7337,(R u65 Z29 65)⟩,⟨Z936,Z4491,Z936,Z936⟩,⟨(R u93 Z1491 93),Z5375,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6454,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z291,Z3674,Z7490,Z291⟩,⟨Z1101,(R Z4911 u76 76),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R (R Z6782 u4 4) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z483,(R Z4070 u76 76),Z7709,Z483⟩,⟨(R u8 Z1218 8),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1924,(R Z5761 u103 103),Z1924,Z1924⟩,⟨(R Z2757 u56 56),(R Z6886 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4208,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1390,(R Z5200 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3067 60),Z7099,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R Z7403 u80 80),(R u65 Z66 65)⟩,⟨Z985,(R (R Z4539 u56 56) u120 120),Z985,Z985⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6586,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3719,Z7523,(R u8 Z310 8)⟩,⟨Z1133,(R Z4940 u76 76),Z1133,Z1133⟩,⟨Z1762,(R Z5609 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R Z6802 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,(R (R (R Z4105 u56 56) u76 76) u120 120),Z7785,Z518⟩,⟨(R u93 Z1286 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1956,Z1956⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z6938 u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u8 Z779 8),(R (R Z4239 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨(R u108 Z2175 108),Z6210,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7179,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R Z7428 u80 80),(R u65 Z125 65)⟩,⟨Z1019,(R (R Z4606 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z6736 u4 4),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z361 8),Z3767,Z7582,(R u8 Z361 8)⟩,⟨Z1158,(R (R (R Z4975 u56 56) u76 76) u120 120),Z1158,Z1158⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z6826 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4138,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1330,(R (R Z5123 u56 56) u120 120),Z1330,Z1330⟩,⟨Z1976,(R (R Z5970 u4 4) u80 80),Z1976,Z1976⟩,⟨(R u60 Z2959 60),Z7029,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u8 Z795 8),Z4326,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u60 Z1428 60),Z5283,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2217 108),(R Z6302 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3339,Z7215,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3633,(R Z7456 u80 80),(R u1 Z195 1)⟩,⟨Z1035,Z4667,Z1035,Z1035⟩,⟨(R u64 Z1625 64),Z5527,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2505 49),(R Z6760 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,Z7654,(R u65 Z440 65)⟩,⟨Z1192,(R (R Z5004 u76 76) u103 103),Z1192,Z1192⟩,⟨Z1856,(R (R Z5721 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6851 u4 4),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4167,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1354,Z5159,Z1354,Z1354⟩,⟨(R u8 Z2039 8),(R Z6042 u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u60 Z3009 60),(R Z7077 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z906,Z4404,Z906,Z906⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5332 u103 103),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6354,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3436,(R Z7296 u80 80),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R Z7305 u80 80),(R u1 Z18 1)⟩,⟨Z922,Z4426,Z922,Z922⟩,⟨(R u29 Z1473 29),Z5345,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6371,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z7463 u80 80),(R u65 Z233 65)⟩,⟨Z1040,(R (R Z4695 u56 56) u120 120),Z1040,Z1040⟩,⟨(R Z1653 u80 80),(R (R Z5538 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6767 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3876,Z7664,Z455⟩,⟨Z1197,(R Z5012 u76 76),Z1197,Z1197⟩,⟨(R u108 Z1861 108),Z5733,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2719 113),(R Z6859 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z682,(R (R Z4176 u56 56) u120 120),Z682,Z682⟩,⟨Z1359,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1359,Z1359⟩,⟨(R (R Z2078 u72 72) u103 103),Z6062,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u127 Z3044 127),Z7083,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7360,Z35⟩,⟨Z959,(R (R Z4500 u56 56) u120 120),Z959,Z959⟩,⟨Z1500,(R (R Z5399 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6478,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3682,Z7501,(R Z296 u72 72)⟩,⟨Z1116,(R (R (R Z4917 u56 56) u76 76) u120 120),Z1116,Z1116⟩,⟨Z1733,(R (R Z5577 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2529 49),(R (R Z6788 u4 4) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z504,(R Z4079 u76 76),Z7738,Z504⟩,⟨Z1238,Z5060,Z1238,Z1238⟩,⟨Z1937,(R (R Z5775 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2770,Z6905,Z2770,Z2770⟩⟩,⟨⟨Z746,Z4216,Z746,Z746⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7120,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R Z7411 u80 80),(R u65 Z71 65)⟩,⟨Z991,(R Z4558 u103 103),Z991,Z991⟩,⟨(R u93 Z1532 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6662,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z340,Z3735,Z7541,Z340⟩,⟨Z1139,(R Z4953 u76 76),Z1139,Z1139⟩,⟨Z1783,Z5620,Z1783,Z1783⟩,⟨(R u49 Z2577 49),(R Z6809 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z528,(R Z4115 u76 76),Z7809,Z528⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z1963,(R (R Z5839 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2916,Z6947,Z2916,Z2916⟩⟩,⟨⟨Z784,Z4258,Z784,Z784⟩,⟨(R u60 Z1417 60),Z5253,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,Z6242,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7191 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7435 u80 80),(R u65 Z130 65)⟩,⟨Z1024,(R Z4623 u103 103),Z1024,Z1024⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5486 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2412 109),(R Z6745 u4 4),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3811,Z7625,(R u8 Z369 8)⟩,⟨Z1172,(R (R Z4983 u76 76) u103 103),Z1172,Z1172⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z5676 u56 56) u120 120),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2616 113),(R Z6834 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z568,Z4151,Z568,Z568⟩,⟨Z1337,Z5139,Z1337,Z1337⟩,⟨Z1998,(R Z5990 u4 4),Z1998,Z1998⟩,⟨Z2982,Z7054,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1433 60),(R (R Z5294 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u108 Z2223 108),(R Z6313 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3395,Z7239,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7310,(R u65 Z22 65)⟩,⟨Z927,(R (R Z4454 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1483 29),Z5358,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),Z6402,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3652,(R Z7475 u80 80),(R u8 Z261 8)⟩,⟨(R u93 Z1070 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5549,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6773 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,(R Z4050 u76 76),Z7680,Z471⟩,⟨Z1201,(R (R (R Z5017 u56 56) u76 76) u120 120),Z1201,Z1201⟩,⟨Z1867,(R (R Z5739 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2734,(R Z6871 u4 4),Z2734,Z2734⟩⟩,⟨⟨Z695,Z4190,Z695,Z695⟩,⟨Z1374,Z5176,Z1374,Z1374⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u60 Z3054 60),Z7087,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,Z7390,(R u1 Z43 1)⟩,⟨Z969,(R Z4522 u103 103),Z969,Z969⟩,⟨(R u29 Z1504 29),(R (R Z5413 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6546,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3707,Z7506,Z300⟩,⟨Z1120,(R Z4926 u76 76),Z1120,Z1120⟩,⟨Z1749,Z5593,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6794 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4087 u76 76),Z7756,(R Z508 u76 76)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5068,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1946,(R Z5794 u103 103),Z1946,Z1946⟩,⟨Z2780,Z6918,Z2780,Z2780⟩⟩,⟨⟨Z767,(R Z4224 u103 103),Z767,Z767⟩,⟨Z1404,(R Z5227 u103 103),Z1404,Z1404⟩,⟨(R Z2160 u44 44),Z6150,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7146,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3561,(R Z7418 u80 80),(R u1 Z102 1)⟩,⟨Z998,(R (R Z4575 u56 56) u120 120),Z998,Z998⟩,⟨(R u93 Z1536 93),Z5462,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R Z6721 u4 4),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3756,Z7555,(R (R Z349 u72 72) u103 103)⟩,⟨Z1144,(R Z4961 u76 76),Z1144,Z1144⟩,⟨Z1799,(R Z5630 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R Z6815 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z536,Z4124,Z7846,Z536⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨Z1969,(R (R Z5858 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2933 113),Z6976,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z788 8),Z4278,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1421,(R (R Z5264 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2209,Z6262,Z2209,Z2209⟩,⟨Z3319,(R Z7196 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3614,(R Z7441 u80 80),(R (R Z188 u72 72) u76 76)⟩,⟨Z1028,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1028,Z1028⟩,⟨(R u93 Z1593 93),Z5501,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R Z6751 u4 4),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z377 8),Z3821,Z7638,(R u8 Z377 8)⟩,⟨Z1180,(R Z4989 u76 76),Z1180,Z1180⟩,⟨(R u108 Z1849 108),(R (R Z5694 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2651 u56 56),(R Z6840 u4 4),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4158 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1344,(R (R Z5144 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2002,(R Z6010 u4 4),Z2002,Z2002⟩,⟨Z2992,(R Z7069 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4356 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1444,(R (R Z5308 u56 56) u120 120),Z1444,Z1444⟩,⟨Z2235,(R Z6330 u80 80),Z2235,Z2235⟩,⟨Z3417,Z7263,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7318,(R u65 Z26 65)⟩,⟨Z932,Z4464,Z932,Z932⟩,⟨(R u93 Z1487 93),Z5368,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z281,Z3660,(R Z7484 u80 80),Z281⟩,⟨(R u93 Z1083 93),(R Z4907 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6779 u4 4) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z478,(R Z4056 u76 76),Z7703,Z478⟩,⟨(R u8 Z1209 8),(R (R (R (R Z5032 u56 56) u76 76) u103 103) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1905 109),(R (R Z5748 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6876 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R Z718 u80 80),Z4199,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1385,(R (R Z5188 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2115 109),Z6106,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3061 60),Z7092,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R Z7400 u80 80),(R u65 Z63 65)⟩,⟨Z980,Z4531,Z980,Z980⟩,⟨(R u29 Z1508 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6570,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z306 8),Z3715,Z7513,(R u8 Z306 8)⟩,⟨Z1125,(R Z4932 u76 76),Z1125,Z1125⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R Z6798 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,(R Z4099 u76 76),Z7773,Z512⟩,⟨(R u29 Z1261 29),Z5077,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1951,(R (R Z5803 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2784 u120 120),(R Z6935 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4234,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1409,Z5233,Z1409,Z1409⟩,⟨(R u108 Z2166 108),Z6194,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3209 u125 125),Z7150,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R Z7424 u80 80),(R u65 Z116 65)⟩,⟨Z1007,(R Z4592 u103 103),Z1007,Z1007⟩,⟨(R u29 Z1555 29),(R Z5473 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z6733 u4 4) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3761,Z7572,(R u8 Z355 8)⟩,⟨Z1148,(R Z4969 u76 76),Z1148,Z1148⟩,⟨(R Z1814 u103 103),(R (R Z5643 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6821 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z556,Z4132,Z556,Z556⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨Z1973,(R Z5958 u4 4),Z1973,Z1973⟩,⟨Z2952,Z7011,Z2952,Z2952⟩⟩,⟨⟨(R u8 Z792 8),Z4314,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1425,Z5275,Z1425,Z1425⟩,⟨(R Z2213 u44 44),(R Z6294 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,Z7203,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3619,(R Z7448 u80 80),(R (R Z192 u72 72) u76 76)⟩,⟨Z1032,(R Z4644 u103 103),Z1032,Z1032⟩,⟨(R u64 Z1621 64),(R (R Z5517 u56 56) u120 120),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u108 Z2472 108),(R Z6755 u4 4),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3841,Z7649,(R u1 Z408 1)⟩,⟨Z1187,(R (R (R Z4998 u56 56) u76 76) u120 120),Z1187,Z1187⟩,⟨(R u108 Z1853 108),(R (R Z5713 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2677 u120 120),(R Z6846 u4 4),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4163,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1348,(R (R Z5153 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u8 Z2034 8),Z6030,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2996 u124 124),(R Z7073 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z900,Z4388,Z900,Z900⟩,⟨(R (R Z1462 u76 76) u124 124),Z5322,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2273 108),(R Z6342 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3432,Z7285,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,Z7343,(R u65 Z30 65)⟩,⟨Z941,Z4492,Z941,Z941⟩,⟨(R u93 Z1493 93),Z5385,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6458,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z292,Z3675,Z7491,Z292⟩,⟨Z1107,(R Z4912 u76 76),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6783 u4 4) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,(R Z4071 u76 76),Z7710,Z491⟩,⟨(R Z1223 u56 56),(R Z5049 u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1925,(R Z5762 u103 103),Z1925,Z1925⟩,⟨(R Z2758 u56 56),Z6887,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z722,Z4210,Z722,Z722⟩,⟨Z1391,Z5203,Z1391,Z1391⟩,⟨Z2133,Z6115,Z2133,Z2133⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7104,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R Z7405 u80 80),(R u65 Z67 65)⟩,⟨Z986,(R (R Z4540 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6606,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z314,Z3721,Z7525,Z314⟩,⟨Z1134,(R Z4941 u76 76),Z1134,Z1134⟩,⟨Z1763,Z5610,Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R Z6803 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,(R (R (R Z4106 u56 56) u76 76) u120 120),Z7789,Z519⟩,⟨(R u93 Z1287 93),Z5088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1957,Z1957⟩,⟨(R Z2810 u56 56),(R Z6940 u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z780,(R (R Z4240 u56 56) u120 120),Z780,Z780⟩,⟨Z1413,(R (R Z5243 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u108 Z2176 108),Z6218,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7182,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R Z7429 u80 80),(R u65 Z126 65)⟩,⟨Z1020,(R (R Z4607 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u29 Z1567 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6737 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z362 8),Z3773,Z7606,(R u8 Z362 8)⟩,⟨Z1167,(R Z4979 u76 76),Z1167,Z1167⟩,⟨Z1819,(R (R Z5659 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z6829 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4139,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1331,Z5125,Z1331,Z1331⟩,⟨Z1983,(R Z5974 u4 4),Z1983,Z1983⟩,⟨(R u60 Z2962 60),(R Z7038 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z796,Z4330,Z796,Z796⟩,⟨(R u60 Z1429 60),(R Z5286 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2218 108),(R Z6303 u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3341,Z7228,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3639,(R Z7457 u80 80),(R u65 Z221 65)⟩,⟨Z1036,Z4668,Z1036,Z1036⟩,⟨(R u64 Z1626 64),(R (R Z5528 u56 56) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2506 113),(R Z6761 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7657,(R u65 Z441 65)⟩,⟨Z1193,(R Z5006 u76 76),Z1193,Z1193⟩,⟨Z1857,Z5723,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z6853 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4170,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨(R u8 Z2043 8),Z6046,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u127 Z3037 127),(R Z7078 u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z907,(R (R Z4406 u56 56) u120 120),Z907,Z907⟩,⟨(R u29 Z1468 29),Z5335,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6362,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3437,(R Z7297 u80 80),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7307,(R u65 Z19 65)⟩,⟨Z923,Z4434,Z923,Z923⟩,⟨(R u29 Z1474 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),Z6378,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R Z7464 u80 80),(R u65 Z239 65)⟩,⟨Z1041,(R (R Z4696 u56 56) u120 120),Z1041,Z1041⟩,⟨(R Z1654 u128 128),Z5540,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),(R Z6768 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3878,Z7665,Z459⟩,⟨Z1198,(R (R Z5013 u76 76) u103 103),Z1198,Z1198⟩,⟨(R u108 Z1862 108),(R (R Z5734 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2720 113),(R Z6860 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z692,Z4182,Z692,Z692⟩,⟨Z1360,(R Z5170 u103 103),Z1360,Z1360⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6066,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3045,Z7084,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7368,(R u1 Z40 1)⟩,⟨Z960,Z4507,Z960,Z960⟩,⟨(R u29 Z1501 29),Z5401,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6494,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z297 u72 72),Z3684,Z7502,(R Z297 u72 72)⟩,⟨Z1117,(R Z4921 u76 76),Z1117,Z1117⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R (R Z6790 u4 4) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,(R Z4080 u76 76),Z7743,Z505⟩,⟨(R Z1248 u72 72),Z5062,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1940,Z5777,Z1940,Z1940⟩,⟨Z2777,Z6907,Z2777,Z2777⟩⟩,⟨⟨Z747,Z4219,Z747,Z747⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨(R Z2157 u44 44),Z6134,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,Z7129,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R Z7412 u80 80),Z88⟩,⟨Z993,(R Z4559 u103 103),Z993,Z993⟩,⟨(R u93 Z1533 93),Z5457,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R (R Z6716 u4 4) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z343,Z3737,Z7542,Z343⟩,⟨Z1140,(R Z4955 u76 76),Z1140,Z1140⟩,⟨Z1788,(R (R Z5621 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2578 49),(R Z6810 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,(R Z4116 u76 76),Z7810,Z531⟩,⟨Z1309,(R (R Z5098 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1966,(R (R Z5843 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z6951,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z785 8),Z4260,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1418,(R (R Z5254 u56 56) u120 120),Z1418,Z1418⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7192 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3591,(R Z7436 u80 80),Z139⟩,⟨Z1025,(R Z4624 u103 103),Z1025,Z1025⟩,⟨(R u93 Z1590 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6748 u4 4),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z373 8),Z3813,Z7634,(R u8 Z373 8)⟩,⟨Z1173,(R Z4984 u76 76),Z1173,Z1173⟩,⟨(R u108 Z1846 108),(R Z5682 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2617 113),(R Z6835 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z571,Z4154,Z571,Z571⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨Z1999,(R Z5994 u4 4),Z1999,Z1999⟩,⟨Z2989,Z7056,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4343,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1434,Z5296,Z1434,Z1434⟩,⟨(R u108 Z2224 108),(R Z6314 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3399,Z7242,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7311,(R u65 Z23 65)⟩,⟨Z929,(R (R Z4455 u56 56) u120 120),Z929,Z929⟩,⟨(R u93 Z1484 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6410,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3653,(R Z7477 u80 80),(R u8 Z262 8)⟩,⟨(R u93 Z1076 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5554,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6774 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,(R Z4051 u76 76),Z7689,Z472⟩,⟨Z1203,(R Z5019 u76 76),Z1203,Z1203⟩,⟨(R u45 Z1873 45),Z5741,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2744,(R Z6872 u4 4),Z2744,Z2744⟩⟩,⟨⟨Z696,Z4194,Z696,Z696⟩,⟨Z1380,(R (R Z5179 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2084 45),Z6086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3056 60),Z7089,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7395,(R u1 Z44 1)⟩,⟨Z970,(R Z4523 u103 103),Z970,Z970⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6550,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3708,Z7509,(R u8 Z302 8)⟩,⟨Z1121,(R Z4927 u76 76),Z1121,Z1121⟩,⟨Z1751,(R (R Z5594 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z6795 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4092 u76 76) u103 103),Z7757,(R Z509 u76 76)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5069 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1947,Z5797,Z1947,Z1947⟩,⟨(R Z2781 u120 120),(R Z6932 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4227,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1406,Z5229,Z1406,Z1406⟩,⟨(R Z2162 u44 44),Z6154,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7147,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R Z7420 u80 80),(R u1 Z103 1)⟩,⟨Z1000,(R (R Z4576 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1552,Z5464,Z1552,Z1552⟩,⟨(R u109 Z2364 109),(R Z6723 u4 4),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3758,Z7559,(R (R Z350 u72 72) u103 103)⟩,⟨Z1145,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1145,Z1145⟩,⟨Z1801,(R (R Z5634 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u49 Z2589 49),(R Z6818 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z550,Z4126,Z550,Z550⟩,⟨Z1321,(R (R Z5111 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1970,(R (R Z5864 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2934 113),Z6979,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z789,Z4296,Z789,Z789⟩,⟨(R u60 Z1422 60),Z5266,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2210 u44 44),Z6270,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,(R Z7197 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3615,(R Z7442 u80 80),(R (R Z189 u72 72) u76 76)⟩,⟨Z1029,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1029,Z1029⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5504 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u64 Z2449 64),(R Z6752 u4 4),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3823,Z7640,(R u8 (R Z378 u4 4) 8)⟩,⟨Z1181,(R Z4991 u76 76),Z1181,Z1181⟩,⟨Z1850,(R (R Z5698 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2670,(R Z6842 u4 4),Z2670,Z2670⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4159 u103 103),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1345,Z5148,Z1345,Z1345⟩,⟨Z2003,(R Z6014 u4 4),Z2003,Z2003⟩,⟨(R Z2993 u124 124),(R Z7070 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1450,Z5313,Z1450,Z1450⟩,⟨Z2241,(R Z6334 u80 80),Z2241,Z2241⟩,⟨Z3422,Z7267,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,Z7333,(R u65 Z27 65)⟩,⟨Z933,Z4470,Z933,Z933⟩,⟨(R u93 Z1489 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z282,Z3671,(R Z7486 u80 80),Z282⟩,⟨Z1091,(R Z4908 u76 76),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6780 u4 4) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z480,(R Z4058 u76 76),Z7706,Z480⟩,⟨(R u8 Z1213 8),(R (R (R Z5038 u56 56) u76 76) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z1906 109),Z5754,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2755 u56 56),(R Z6878 u4 4),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4202,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1388,Z5194,Z1388,Z1388⟩,⟨(R u109 Z2116 109),(R Z6110 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7093,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R Z7401 u80 80),(R u65 Z64 65)⟩,⟨Z983,Z4534,Z983,Z983⟩,⟨(R u29 Z1509 29),Z5432,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6578,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3716,Z7514,(R u8 Z308 8)⟩,⟨Z1127,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1127,Z1127⟩,⟨Z1760,(R (R Z5604 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R Z6800 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z513,(R Z4102 u76 76),Z7774,Z513⟩,⟨Z1278,Z5081,Z1278,Z1278⟩,⟨Z1953,(R (R Z5807 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2786 u120 120),(R Z6936 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z776,Z4235,Z776,Z776⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨Z2172,Z6198,Z2172,Z2172⟩,⟨(R u127 Z3254 127),Z7161,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7425 u80 80),(R u65 Z117 65)⟩,⟨(R Z1015 u4 4),Z4595,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u29 Z1556 29),Z5474,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R Z6734 u4 4),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3763,Z7575,(R u8 Z356 8)⟩,⟨Z1154,(R (R Z4971 u76 76) u103 103),Z1154,Z1154⟩,⟨Z1815,(R (R Z5648 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z6823 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,⟨Z1328,Z5120,Z1328,Z1328⟩,⟨Z1974,(R Z5962 u4 4),Z1974,Z1974⟩,⟨Z2956,Z7025,Z2956,Z2956⟩⟩,⟨⟨Z793,Z4316,Z793,Z793⟩,⟨(R u60 Z1426 60),Z5279,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2214 u44 44),(R Z6298 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,Z7207,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3620,(R Z7451 u80 80),(R (R Z193 u72 72) u76 76)⟩,⟨Z1033,Z4651,Z1033,Z1033⟩,⟨Z1623,Z5521,Z1623,Z1623⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6758 u4 4),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z429,Z3854,Z7650,Z429⟩,⟨Z1190,(R Z5002 u76 76),Z1190,Z1190⟩,⟨Z1854,Z5718,Z1854,Z1854⟩,⟨(R Z2678 u124 124),(R Z6848 u4 4),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4164,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1349,(R Z5157 u103 103),Z1349,Z1349⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨(R Z2998 u124 124),(R Z7074 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z901,(R Z4390 u103 103),Z901,Z901⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5323 u56 56) u120 120),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u108 Z2279 108),(R Z6343 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3433,Z7290,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,Z7344,(R u65 Z31 65)⟩,⟨Z954,Z4496,Z954,Z954⟩,⟨(R u93 Z1494 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6462,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z293,Z3677,Z7492,Z293⟩,⟨Z1108,(R Z4914 u76 76),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5568 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6784 u4 4) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,(R Z4074 u76 76),Z7721,Z492⟩,⟨Z1228,(R (R (R Z5052 u56 56) u76 76) u120 120),Z1228,Z1228⟩,⟨Z1928,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1928,Z1928⟩,⟨(R Z2760 u56 56),Z6889,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z724,Z4211,Z724,Z724⟩,⟨Z1392,(R (R Z5204 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7107,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R Z7406 u80 80),(R u65 Z68 65)⟩,⟨Z988,Z4546,Z988,Z988⟩,⟨(R u93 Z1529 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z6614,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z315,Z3722,Z7531,Z315⟩,⟨Z1135,(R Z4942 u76 76),Z1135,Z1135⟩,⟨Z1765,(R (R Z5613 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z6804 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,(R (R (R Z4107 u56 56) u76 76) u120 120),Z7794,Z522⟩,⟨(R u93 Z1292 93),Z5093,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1960,Z1960⟩,⟨(R u127 Z2828 127),(R Z6941 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z781,Z4247,Z781,Z781⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u108 Z2177 108),Z6222,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7188 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7431 u80 80),(R u65 Z127 65)⟩,⟨Z1021,(R (R Z4608 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u93 Z1580 93),Z5479,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R Z6740 u4 4),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3793,Z7608,(R u8 Z363 8)⟩,⟨Z1169,(R Z4980 u76 76),Z1169,Z1169⟩,⟨Z1821,(R Z5664 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6830 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4146,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1333,Z5133,Z1333,Z1333⟩,⟨Z1984,(R Z5978 u4 4),Z1984,Z1984⟩,⟨Z2965,Z7039,Z2965,Z2965⟩⟩,⟨⟨(R u8 Z797 8),Z4334,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1430,(R Z5287 u103 103),Z1430,Z1430⟩,⟨(R u108 Z2219 108),(R Z6306 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3392,Z7229,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3641,(R Z7458 u80 80),(R u65 Z226 65)⟩,⟨Z1037,(R (R Z4679 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1627,Z5533,Z1627,Z1627⟩,⟨(R u113 Z2507 113),(R Z6762 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7658,(R u65 Z446 65)⟩,⟨Z1194,(R Z5007 u76 76),Z1194,Z1194⟩,⟨(R u108 Z1858 108),(R Z5727 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2708 113),(R Z6854 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4172,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1356,(R (R Z5161 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u8 Z2045 8),Z6050,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u127 Z3038 127),(R Z7079 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z908,(R (R Z4408 u56 56) u120 120),Z908,Z908⟩,⟨(R u29 Z1469 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6366,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3439,(R Z7298 u80 80),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33788 ok33788)
