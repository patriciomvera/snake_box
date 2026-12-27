import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 90673421238057828838834188) (lf 954870336271843392) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624713357) (lf 1116987273641574444) (lf 13624713357) (lf 13624713357)) (node (lf 9150666052579048063176) (lf 13153894427) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 1144050655733727352) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 9371954894725486215220) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107217) (lf 90169080578056) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 123157382692916) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 9372081013107238862932) (lf 8389369941) (lf 8389369941)) (node (lf 113039213249465437307715638) (lf 107761669537806) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 417827) (lf 963864884029186092) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9297942725255005323292) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 115457101795695841518534718) (lf 7305793459875714990136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 1080973869248479299) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970471896088716) (lf 7896026214343152943150) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726061) (lf 16845946950) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669491) (lf 136349911810076) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038103) (lf 9298276005921082507318) (lf 14967038103) (lf 14967038103)) (node (lf 16309182643) (lf 8781541966586139164680) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 17046683715) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 12885540928) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 891797947497889800) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968363734) (lf 101165002326036) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413499013) (lf 900827139535339566) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 9371954881531346681884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 8560226106682844512324) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (node (lf 925743) (lf 136352529055822) (lf 925743) (lf 925743)) (node (lf 62128917192783) (lf 1116988373153202222) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 1130537662727225452) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95667109314694) (lf 13087506460) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 139648580960286) (lf 1515577) (lf 1515577)) (node (lf 123159665344712) (lf 9298276011418640646208) (lf 123159665344712) (lf 123159665344712)) (node (lf 134706483601589) (lf 82472767504396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 878296495940796446) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 14227767374) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1130517865075179532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130805) (lf 7305793441184017317910) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005875364007) (lf 900818892459933748) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8264961087021922041886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 936839992360697894) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 129755660517446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 1080981565829988419) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 7822284277342989189172) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 5534662808028219293704) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 12885426211) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 105564793733166) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056413) (lf 1144030862041055310) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 7674512145478718750734) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095695) (lf 1144001175226966046) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 138552827412566) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1130511268139532302) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 7305793448880598712356) (lf 2072701) (lf 2072701))) (node (node (lf 127555698213000) (lf 900827140072210486) (lf 127555698213000) (lf 127555698213000)) (node (lf 15638012101) (lf 9298275992726942973982) (lf 15638012101) (lf 15638012101)) (node (lf 13282196226605860044872) (lf 1130537659237564472) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162407) (lf 135255768875116) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 130304812884133) (lf 1008913531800387648) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027366541) (lf 8265105209906579554348) (lf 14027366541) (lf 14027366541)) (node (lf 16040943787) (lf 936857584546742342) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960357789828) (lf 3252619) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759956) (lf 86871887822876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 9150485880549023481910) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 91268592222216) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087519248530) (lf 16107044899) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 139650057355316) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 9150666042126304673878) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 108861181181966) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1466531) (lf 1116987276527599660) (lf 1466531) (lf 1466531)) (node (lf 14295834821) (lf 9297969746852769595420) (lf 14295834821) (lf 14295834821)) (node (lf 7852630117) (lf 936833944576983060) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 8781587028970692018232) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1135017065582231619) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 9371765740242601426990) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517101) (lf 1071971070926241872) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611119757) (lf 3539325) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669463) (lf 95668115193886) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1008911876090347584) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 8707800026287440527368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782210711) (lf 878296495806578716) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 131954281152576) (lf 12953559213) (lf 12953559213)) (node (lf 8523604047) (lf 1044920334828765192) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957162926262) (lf 7674737328758622568468) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10846928735012479320070) (lf 1008901984982138926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044231) (lf 7895981169550786134046) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 9076734940747651481668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 925761) (lf 139651063988302) (lf 925761) (lf 925761)) (node (lf 6510223433) (lf 8855446057362144362542) (lf 6510223433) (lf 6510223433)) (node (lf 61030076637231) (lf 1130538762373087342) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1006739465) (lf 11544059948) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023605) (lf 105564659515436) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354475966664) (lf 1008916274136858696) (lf 136354475966664) (lf 136354475966664)) (node (lf 136905641205973) (lf 91268860657676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020038606860) (lf 878307491057238046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 16643981390) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802128) (lf 1130538755796418572) (lf 193520556802128) (lf 193520556802128)) (node (lf 16712114409) (lf 7674737329858134196246) (lf 16712114409) (lf 16712114409))) (node (node (lf 15637733541) (lf 954862082686738484) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 963857187447881758) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1130533259983028262) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 9003056057440805912656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 1135024764781297750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 9371810779537410097204) (lf 16309182611) (lf 16309182611)) (node (lf 1144045712696983726) (lf 7674485120582419595272) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 117659421818926) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1080987063388209230) (lf 2056415) (lf 2056415)) (node (lf 66528440377399) (lf 7674521152677973508110) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15100797085) (lf 810742501865848876) (lf 15100797085) (lf 15100797085)) (node (lf 12953575609) (lf 138553498501216) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 936833944174329870) (lf 1925351) (lf 1925351)) (node (lf 14020088513050138345532) (lf 108862657576996) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745468587) (lf 963870386754863158) (lf 11745468587) (lf 11745468587)) (node (lf 14027399305) (lf 7379508371979579588652) (lf 14027399305) (lf 14027399305)) (node (lf 16175145191) (lf 891820483057057819) (lf 16175145191) (lf 16175145191)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1135012667535679552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906611397) (lf 9150593961442522431532) (lf 15906611397) (lf 15906611397)) (node (lf 68726792478765) (lf 1130533262130511942) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1080963973643878454) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506990739664) (lf 7674728314962298044424) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 47830836371475) (lf 16643981347) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056347) (lf 116560447045686) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 9298276029010826690656) (lf 14832803997) (lf 14832803997)) (node (lf 136905775440055) (lf 9002947934765865107470) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10773348923200854310916) (lf 1144008871808360492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295801989) (lf 8265006121918684200988) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 127555697705016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 1071952929991475342) (lf 116553870327875) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364581849158054887438) (lf 9298023799943902789678) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590573) (lf 13959913552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154370575) (lf 3441023) (lf 3154370575) (lf 3154370575)) (node (lf 135802505322663) (lf 109961766567966) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711868629) (lf 8855392024062220468288) (lf 16711868629) (lf 16711868629)) (node (lf 68727329300533) (lf 127552476479496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870386419851410) (lf 900827138327379996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058205) (lf 13422411848) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 16845438984) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393785) (lf 8707800032884510294036) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120685952352403462) (lf 1116988376039227438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8264925058224903012382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1130533259848810532) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 1117009266760155220) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 9150666020136072118318) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 16846323828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 663567) (lf 11677491246) (lf 663567) (lf 663567)) (node (lf 136901614297269) (lf 117659287601196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007709) (lf 9298113886230101524552) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 7674728317161321299980) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 954849988058832926) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 123159530176596) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 1130484879860072462) (lf 15101305041) (lf 15101305041)) (node (lf 1121531563521933496) (lf 8707800033984021921814) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416491657) (lf 963877534721294388) (lf 12416491657) (lf 12416491657)) (node (lf 110514274869385) (lf 9150539910550412492830) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130538757541249062) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 130855843250256) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 1135030259721961539) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879364) (lf 9298059832039456702516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584211053) (lf 7674512142180183867400) (lf 7584211053) (lf 7584211053))) (node (node (lf 46731190509573) (lf 1335374) (lf 46731190509573) (lf 46731190509573)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1144046255204073550) (lf 1728667) (lf 1728667)) (node (lf 69826975260759) (lf 90169483231246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033680028) (lf 878307491996762156) (lf 15033680028) (lf 15033680028)) (node (lf 565315) (lf 139654083887216) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891)) (node (lf 1139548161054572732) (lf 7305793449980110340134) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15772016811) (lf 1135007172595253302) (lf 15772016811) (lf 15772016811)) (node (lf 7181295691) (lf 864785691690139692) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 1130517868833275972) (lf 132506789388489) (lf 132506789388489)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 109956397858883) (lf 1433647) (lf 1433647)) (node (lf 1062970472298791108) (lf 7084360467899201519662) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177963) (lf 1130538759688732742) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 116558702215196) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134471) (lf 9298122883533751631926) (lf 14430134471) (lf 14430134471)) (node (lf 16443662547) (lf 107761266884616) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044239291965458) (lf 16912769148) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389140541) (lf 136351656640566) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 135805995245751) (lf 130851414065166) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15369347237) (lf 819750800632234030) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 1134992876326469660) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 385069) (lf 117660831105102) (lf 385069) (lf 385069)) (node (lf 1712209) (lf 9371846805035894243374) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130538761970434152) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1335363) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239497) (lf 9150593972437638709312) (lf 15101239497) (lf 15101239497)) (node (lf 139104933028083) (lf 135249057988616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 237595) (lf 1080971123422527516) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 131954818023496) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 1130504670935449612) (lf 17114587295) (lf 17114587295)) (node (lf 1693419988264583224) (lf 90170020102166) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12282290311) (lf 819754099167117364) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 7896017198347805163550) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 882796796832153638) (lf 7449927719) (lf 7449927719)) (node (lf 3277079) (lf 9002947965552190685254) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 1135023667417153620) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 7379517383576880857140) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735727) (lf 6789032397843495747592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 663561) (lf 13087703092) (lf 663561) (lf 663561)) (node (lf 12953526453) (lf 138550008840236) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 9372062992111659581512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513076) (lf 8560226075896518934540) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399822) (lf 1116979577060089886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 139652204838996) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 1130494775464869902) (lf 843843) (lf 843843)) (node (lf 2072827) (lf 130851950936086) (lf 2072827) (lf 2072827))) (node (node (lf 101166211170440) (lf 1135014320561684532) (lf 101166211170440) (lf 101166211170440)) (node (lf 15638012103) (lf 9150548917749667250206) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 1130517868027969592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 130857453863016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (node (lf 134702859493557) (lf 1135039060579942512) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443416787) (lf 8265105214304626065460) (lf 16443416787) (lf 16443416787)) (node (lf 7584194665) (lf 7674521149379438624776) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548459) (lf 109963242962996) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 9150666041026793046100) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 7305793436785970806798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1335331) (lf 954857689941966892) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 6641539521041959993372) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 10403037198) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529118) (lf 108862791794726) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3020201997) (lf 900827140743299136) (lf 3020201997) (lf 3020201997)) (node (lf 14027415749) (lf 9150485875051465343020) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803273) (lf 1130534361507938372) (lf 136905372803273) (lf 136905372803273)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 963875879145463872) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906463885) (lf 1135001672419491884) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 13154607172) (lf 7449976939) (lf 7449976939))) (node (node (lf 1188989884648439812) (lf 3309941) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322458773) (lf 1144050657881211000) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 9372062981116543303732) (lf 16443416773) (lf 16443416773)) (node (lf 132507192074449) (lf 7231871349203642138632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 15033172003) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 8855446079352376918102) (lf 6241820701) (lf 6241820701)) (node (lf 140204444672243) (lf 7674737325460087685134) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351843) (lf 1008900885470511148) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 9371729701549977747484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 1130504671472320532) (lf 7852597349) (lf 7852597349)) (node (lf 140204310388959) (lf 107764488110136) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 1080973874818842696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298741900) (lf 8264961095818015064110) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104396091621) (lf 1044949473161969744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505339063) (lf 138548935098396) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650887) (lf 8855337980866691924032) (lf 16577650887) (lf 16577650887)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 116561118134336) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1130512367248523272) (lf 6376054863) (lf 6376054863)) (node (lf 9372063017957968363702) (lf 7305793440084505690132) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229502117) (lf 107214061289518) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 9372026939125384740892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1130537656955863062) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 8707800059272789360708) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 532525) (lf 138546787237955) (lf 532525) (lf 532525)) (node (lf 6510223439) (lf 9298113871936450363438) (lf 6510223439) (lf 6510223439)) (node (lf 62129856700463) (lf 15838961772) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95668115988618) (lf 10940039198) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354475983060) (lf 9372062987713613070400) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104933028069) (lf 7305649320498383061004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 783713201077731358) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 14362001486) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 1130531059214909452) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775554745) (lf 7674728322658879438870) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486322024707295297670) (lf 900827139937992756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9150404802561591132190) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130517866820010022) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 130855172161606) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 1117010366271782998) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 6789041405042750504968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 109962840309806) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1008923970718318670) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 81373390077966) (lf 2023543) (lf 2023543))) (node (node (lf 14966579343) (lf 1144021518340046878) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 139652339056726) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 891790796242771982) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347548) (lf 8560172045895129923620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127555698196616) (lf 100060793167926) (lf 127555698196616) (lf 127555698196616)) (node (lf 13490495625) (lf 7084333445201925619756) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860028488) (lf 1130538758749208632) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211559) (lf 135256305746036) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1080969474624847936) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611409) (lf 9150548925446248644652) (lf 15906611409) (lf 15906611409)) (node (lf 9224444023324234301610) (lf 1130517868967493702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3277175) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 94568469331996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 9298059833138968330294) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 7674674271766769500168) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954862087049461892) (lf 16107462768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 105565330604086) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 9298239994716249522262) (lf 15101304989) (lf 15101304989)) (node (lf 140204444672215) (lf 8560226076996030562318) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1351717) (lf 1135001675037114412) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 819740899323330588) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 1130537656821645332) (lf 7315693637) (lf 7315693637)) (node (lf 1148555359906676926) (lf 9076734934150581715000) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 1130534362313244752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100617327796375) (lf 98966650126366) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1080969471202017344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 8781587002582412951560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145159) (lf 878297595318222876) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 136352327729216) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 1130531058946473992) (lf 6375989279) (lf 6375989279)) (node (lf 9372058511608756486326) (lf 8560181044298291658772) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10847144912193109418018) (lf 1008901980485607470) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575462789314) (lf 8264916051025648255006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667130412) (lf 963886874261880899) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 7583965257) (lf 9150593962542034059310) (lf 7583965257) (lf 7583965257)) (node (lf 69826438291503) (lf 16846274670) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122893) (lf 11543273516) (lf 122893) (lf 122893)) (node (lf 1405189058262908980) (lf 109962706092076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778333) (lf 1080973869248528456) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 7674674273965792755724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127663780156267462668) (lf 900827138461597726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 16912449614) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 10403020812) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 8560181045397803286550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416508041) (lf 954870335466537012) (lf 12416508041) (lf 12416508041)) (node (lf 12101532530700077023300) (lf 1008893184392675358) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911047) (lf 1071947981182058534) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 127557308317776) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 1135024762163740739) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 7822320306140008218676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 78074452492296) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 123156980039726) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1144037459110920270) (lf 1826971) (lf 1826971)) (node (lf 69827109511255) (lf 8707538820807587446798) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15101075615) (lf 878300894926897196) (lf 15101075615) (lf 15101075615)) (node (lf 12953559225) (lf 139653010145376) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1130517865209397262) (lf 1990887) (lf 1990887)) (node (lf 114852565098911132447113276) (lf 114360215797796) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11611234443) (lf 963870381587324982) (lf 11611234443) (lf 11611234443)) (node (lf 15638012041) (lf 8264952087519248678956) (lf 15638012041) (lf 15638012041)) (node (lf 16712016103) (lf 891820488761327684) (lf 16712016103) (lf 16712016103)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 1135014321366990912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832672909) (lf 9150666019036560490540) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930605) (lf 1071965573368102982) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 105563585773596) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 9150539923744552026166) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371463) (lf 16644333688) (lf 47830836371463) (lf 47830836371463)) (node (lf 9224227824150015983770) (lf 117659958689846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2072797) (lf 9372063005305799114848) (lf 2072797) (lf 2072797)) (node (lf 136905775308983) (lf 114358739402766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10773348927598900822020) (lf 1144021519279570988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 9298023790048298139676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 134152767569976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 116561319460942) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465358) (lf 900815588220796974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 16846028880) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301854223) (lf 3473791) (lf 5301854223) (lf 5301854223)) (node (lf 135801968320663) (lf 10603839518) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 9150539929242110165056) (lf 15101255881) (lf 15101255881)) (node (lf 68727329169461) (lf 129751499767816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 107212853329948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 116561655005256) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 698136016963354636) (lf 15101321375) (lf 15101321375)) (node (lf 66528440295481) (lf 114359142055956) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282355879) (lf 1135002774548742190) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575395639430) (lf 8855220868584682405918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1071946881670430756) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 8560226107782356140102) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 1117009263874179139) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 9298239972726016966702) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 16509747227) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 106505) (lf 13087653934) (lf 106505) (lf 106505)) (node (lf 12953526455) (lf 123156845821996) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 8855446071655795523656) (lf 778323) (lf 778323)) (node (lf 139104664330421) (lf 7674737324360576057356) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551816850382935736334) (lf 963857187447791646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 131955623329876) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 1130485979371716622) (lf 1843409) (lf 1843409)) (node (lf 1024123) (lf 9076734915458884042774) (lf 1024123) (lf 1024123))) (node (node (lf 15637880997) (lf 1116991674574110772) (lf 15637880997) (lf 15637880997)) (node (lf 14027399367) (lf 9298113863140357341214) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 16845684774) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 134154378182736) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573461) (lf 1135030264486920288) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200348022960848916) (lf 1008905279020580916) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913489) (lf 81372987424776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 639043) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 139649654702126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1135043453861691470) (lf 2056395) (lf 2056395)) (node (lf 69826975260727) (lf 91268994875406) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 123158188507292) (lf 900827139401121836) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 138555109113976) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315)) (node (lf 1139548160517701820) (lf 7674728331454972461094) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8633859947400709554314) (lf 1135014320695902262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214667) (lf 7822284272944942678060) (lf 5302214667) (lf 5302214667)) (node (lf 16175145189) (lf 1130531062973005892) (lf 16175145189) (lf 16175145189)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 109964249645128) (lf 3154436111) (lf 3154436111)) (node (lf 990906280788394124) (lf 8264952088618760306734) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507057873069) (lf 13288128539) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946263563) (lf 3219847) (lf 1946263563) (lf 1946263563)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 8855446061760190873654) (lf 16577650899) (lf 16577650899)) (node (lf 16443662515) (lf 7674737322161552801800) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238822162438) (lf 16912449603) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 138550679928886) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 747682759421771784) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 134149948997646) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12148056197) (lf 864786796906020910) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 9298113862040845713436) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 936833944711200790) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 9002902928456405270596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 7583686701) (lf 131948912164931) (lf 7583686701) (lf 7583686701)) (node (lf 53331750412361) (lf 963865983540903982) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 15570526312) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96217938911367) (lf 116561319460899) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950549) (lf 9371954901322555981888) (lf 16711950549) (lf 16711950549)) (node (lf 136905641320629) (lf 6789041407241773760524) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 253979) (lf 1116999920441557020) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446814) (lf 1130511268005314572) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1693419988264484920) (lf 7305658333195195957270) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 15503646887) (lf 819754092724666420) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 9150395795362336374814) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663)) (node (lf 3293463) (lf 114362497499206) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 16308920467) (lf 1144030862041055299) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 7896026217641687826484) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 7231754255613330292744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080049508360) (lf 12215148598) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 136902151184565) (lf 139649520484396) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827037) (lf 9372081006510169096264) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618382004) (lf 8707800028486463782924) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 86441664369572064459407374) (lf 1116999920575774750) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 828747553117241358) (lf 942147) (lf 942147)) (node (lf 2089211) (lf 134150485868566) (lf 2089211) (lf 2089211))) (node (node (lf 127555698213028) (lf 1144013272338382900) (lf 127555698213028) (lf 127555698213028)) (node (lf 13490512009) (lf 9298122870339612098590) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860044900) (lf 1130531062167699512) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 134155988795496) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 1144046255204073539) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 8855446060660679245876) (lf 14295916693) (lf 14295916693)) (node (lf 7584194641) (lf 82472499068936) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 12080234548) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 9298239993616737894484) (lf 6510321749) (lf 6510321749)) (node (lf 113039213253971786519593046) (lf 7674728318260832927758) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 303139) (lf 954857684640227372) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8264852999531353325596) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 16845488142) (lf 1597603) (lf 1597603)) (node (lf 14093884496544902529086) (lf 114360350015526) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7315234853) (lf 105558351306816) (lf 7315234853) (lf 7315234853)) (node (lf 15906513099) (lf 9371846803936382615596) (lf 15906513099) (lf 15906513099)) (node (lf 16712081641) (lf 1130537660042870852) (lf 16712081641) (lf 16712081641)) (lf 3522871))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 130303739125925) (lf 1008911880586788928) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832771269) (lf 9298113870836938735660) (lf 14832771269) (lf 14832771269)) (node (lf 16040960235) (lf 13154345028) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3342709) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 1144052854756982908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 8265006136212335362102) (lf 14295802005) (lf 14295802005)) (node (lf 132507057856721) (lf 7305658325498614562824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810733704834072708) (lf 15033172035) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 136351522422836) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9150593984532266614870) (lf 8389369885) (lf 8389369885)) (node (lf 136905775538391) (lf 8560181040999756775438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368227) (lf 1080958479508570156) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 6715425576528734748700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678942) (lf 7674737348549831868472) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 1117002669690388552) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 8855256906177794457646) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175177957) (lf 1130531063778312272) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 3473789) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 139648446742556) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 9150485886046581620800) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 878288799225069596) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 117660629778496) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 936833943771676680) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968232630) (lf 7674728321559367811092) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 1130538756467507222) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 8781587035567761784900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 7583834157) (lf 138551552344142) (lf 7583834157) (lf 7583834157)) (node (lf 7583965263) (lf 8265105211006091182126) (lf 7583965263) (lf 7583965263)) (node (lf 69826438324303) (lf 16846258284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95668115988614) (lf 10603749406) (lf 95668115988614) (lf 95668115988614)) (node (lf 66524279136309) (lf 98967589650476) (lf 66524279136309) (lf 66524279136309)) (node (lf 136353804878024) (lf 9372081002112122585152) (lf 136353804878024) (lf 136353804878024)) (node (lf 139104933028053) (lf 90169349013516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 878297595452440606) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 15033172046) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1130534357749841932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130793) (lf 8560172038198548529174) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416508069) (lf 107214463942708) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 8265006123018195828766) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864341) (lf 1117010363385823299) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 9150449850652492824628) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 7231763262812585050120) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 11677581358) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 1080981565829988430) (lf 1827027) (lf 1827027)) (node (lf 69827109511283) (lf 7231799294908138962958) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 891797947900542990) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347516) (lf 8560181053094384680996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400875) (lf 107214598160438) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 8264925065921484406828) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 12348489755) (lf 136905372803303) (lf 136905372803303)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 1080969471201927232) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832771213) (lf 9371909854331165917228) (lf 14832771213) (lf 14832771213)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3309943) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 95667980976156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 9371846809433940754486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990160) (lf 101164197019656) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 954862087519248516) (lf 16107044931) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1400987) (lf 109963377180726) (lf 1400987) (lf 1400987)) (node (lf 1810645) (lf 9372026971011221946454) (lf 1810645) (lf 1810645)) (node (lf 140204444672183) (lf 8707800029585975410702) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10773132750418740527108) (lf 1135014320024813612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 8264961085922410414108) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 1130538756333289492) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 114361557975096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 855780147877691534) (lf 1144024267454660680) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 8265006131814288850990) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 1130537660848177232) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255893) (lf 1116998268757852224) (lf 15101255893) (lf 15101255893)) (node (lf 68727597867061) (lf 9002947931467330224136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003734659206) (lf 878300893853155356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 1071941932593037320) (lf 8523603999) (lf 8523603999)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929))) (node (node (lf 10847144907794593103878) (lf 1080959579020197934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963880284776317062) (lf 6715398556030482104350) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1130512369127571492) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 9003056050843736145988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1080980466318344259) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 9298167915131978907694) (lf 7584096337) (lf 7584096337)) (node (lf 69826438094895) (lf 1130538762775740532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 122889) (lf 13087637548) (lf 122889) (lf 122889)) (node (lf 106115288719541) (lf 11543363628) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1135017065582280776) (lf 761939) (lf 761939)) (node (lf 136905641074869) (lf 9076626823570268815372) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10537312397) (lf 86866653634590) (lf 10537312397) (lf 10537312397)) (node (lf 8523341871) (lf 17046683726) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 16845471756) (lf 15101321425) (lf 15101321425)) (node (lf 16712114361) (lf 108861718052886) (lf 16712114361) (lf 16712114361))) (node (node (lf 15637880999) (lf 963869287243235380) (lf 15637880999) (lf 15637880999)) (node (lf 13490512069) (lf 1080950779504345118) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 9003074071839315427408) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 1135024766928781398) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 8855337974269622157364) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 7231790284410349322248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 131953073193006) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 1117024657037197390) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 9076473702282449567758) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15101075613) (lf 819749701120606252) (lf 15101075613) (lf 15101075613)) (node (lf 106115624304824) (lf 136355548954736) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 127554355527716) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15772000427) (lf 1116992774085738550) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 7896026213243641315372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 1130512371275055172) (lf 15638257865) (lf 15638257865)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 1144019866924638272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 9372026947921477763116) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 1130534361642156102) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 8265105215404137693238) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 111830139851395719213236274) (lf 8707745983091911983112) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 123157516910646) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 9298276037806919712880) (lf 1810589) (lf 1810589)) (node (lf 140204310421719) (lf 127552879132686) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12148121765) (lf 810743601377476654) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1080949679992717340) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 882790749182656534) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 135252279214136) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 117658683621454) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929432590) (lf 8855337970971087274030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 1130533264412213352) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950551) (lf 9298113881832055013440) (lf 16711950551) (lf 16711950551)) (node (lf 112434676557187077582389300) (lf 130851011411976) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 963870386419851398) (lf 954848888547205148) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 117661166649416) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1130481581190922252) (lf 17114587351) (lf 17114587351)) (node (lf 66528306077753) (lf 127553281785876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745419399) (lf 1135002771931029550) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 9150368773764572102686) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 16845668388) (lf 7986864231) (lf 7986864231)) (node (lf 3195157) (lf 8707800060372300988486) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 1135023665269669972) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 9372026949020989390894) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 16846340214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435924489) (lf 12080930868) (lf 5435924489) (lf 5435924489)) (node (lf 136902151184567) (lf 131952938975276) (lf 136902151184567) (lf 136902151184567)) (node (lf 778315) (lf 9150666034429723279432) (lf 778315) (lf 778315)) (node (lf 134705544077493) (lf 8707754992490189996044) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960965571011592206) (lf 963877533244899358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 136353669906516) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877)) (node (lf 1040507) (lf 114359276273686) (lf 1040507) (lf 1040507))) (node (node (lf 15637717129) (lf 1116999922052169780) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 8265105202209998159902) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1130511270958104632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 135253889826896) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 1144037459110920259) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879316) (lf 1080962874132250676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211049) (lf 6124994647185017716744) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182981059645083369476) (lf 1597518) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 9150593983432754987092) (lf 1663131) (lf 1663131)) (node (lf 69826975162455) (lf 7674674275065304383502) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15033958558) (lf 94568939372588) (lf 15033958558) (lf 15033958558)) (node (lf 614467) (lf 139654620758136) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1130537656418992142) (lf 1925283) (lf 1925283)) (node (lf 9335178535360133824700) (lf 107763280150566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1417261) (lf 1144014371850010678) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 900814488709169196) (lf 1925323) (lf 1925323)) (node (lf 16712016101) (lf 1130533261996294212) (lf 16712016101) (lf 16712016101)) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 954873077803057219) (lf 7449468967) (lf 7449468967)) (node (lf 1062963874826322060) (lf 7379517380278345973806) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980484331) (lf 13288824902) (lf 16980484331) (lf 16980484331))) (node (node (lf 3020136461) (lf 3375485) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407855654) (lf 123155772080156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 9150593966940080570422) (lf 14430134423) (lf 14430134423)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965446) (lf 16913031292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 139650191573046) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 882790748243132424) (lf 6510338127) (lf 6510338127)) (node (lf 140204310323383) (lf 135249460641806) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369412773) (lf 864786790463569966) (lf 15369412773) (lf 15369412773)) (node (lf 47834057990151) (lf 9371900838335818137628) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 1130517865746268182) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 532527) (lf 131954482479182) (lf 532527) (lf 532527)) (node (lf 62127843434569) (lf 1008901980485697582) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 16846225512) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 783713206178758790) (lf 10940022812) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 136350046027806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711852233) (lf 9150666030031676768320) (lf 16711852233) (lf 16711852233)) (node (lf 139104664576213) (lf 7674485122781442850828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 1135014318951071772) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 138551887888456) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 1693419988130267192) (lf 91269531746326) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 15503515783) (lf 878301994975412276) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 9297969747952281223198) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 891803996086911014) (lf 7986798631) (lf 7986798631)) (node (lf 3326231) (lf 9003056051943247773766) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 1144030866671910996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 7674476113383164837896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 98967723868206) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 1080980466318344270) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 114358605185036) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546511) (lf 1134993975838007326) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 131955757547606) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1130504671069667342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056435) (lf 135249997512726) (lf 2056435) (lf 2056435))) (node (node (lf 127554490237064) (lf 1144021519816441908) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147913) (lf 9371909846634584522782) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 1130533261190987832) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309861) (lf 135255500439656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 1135043456478969976) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 9150593965840568942644) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 7231862342004387381256) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 116560312827956) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 9372026969911710318676) (lf 8389402717) (lf 8389402717)) (node (lf 113039213253971786519593014) (lf 8560172033800502018062) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 319523) (lf 954870334929666092) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8264925057125391384604) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1130485979774369812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902398014) (lf 127554489745446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7315234829) (lf 107215269249088) (lf 7315234829) (lf 7315234829)) (node (lf 14027415693) (lf 954857684640317484) (lf 14027415693) (lf 14027415693)) (node (lf 16175145161) (lf 1107993270875504708) (lf 16175145161) (lf 16175145161)) (lf 3178809))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 130303739125901) (lf 1008911876090257472) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906513093) (lf 9371900847131911159852) (lf 15906513093) (lf 15906513093)) (node (lf 16040943819) (lf 16845930564) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 3211639) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 1144052856904466556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 7896107283534492270646) (lf 16443416725) (lf 16443416725)) (node (lf 1085498367919587536) (lf 7674593206973476683784) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954848892909928580) (lf 15033983072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 138550545711156) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 9371954913417183887446) (lf 1843421) (lf 1843421)) (node (lf 136905775538359) (lf 8707754993589701623822) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1400995) (lf 1080971124496269356) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 8264952078723155656732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 1130512368053829652) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678910) (lf 108863999754296) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 1117002671837872200) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523106831) (lf 9150404811357684154414) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 1130533262801600592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 3506557) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669479) (lf 94568603549726) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 954868679756595264) (lf 16577650839) (lf 16577650839)) (node (lf 68727597867123) (lf 8560226073697495678984) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118208171532423) (lf 774708756574732316) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 123158187999296) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1130517864806744072) (lf 6376054815) (lf 6376054815)) (node (lf 9150697582724241866934) (lf 8560172037099036901396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368103) (lf 963865983540813870) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9372062967922403770396) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 16845553686) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 9002947964452679057476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 925741) (lf 139646433083459) (lf 925741) (lf 925741)) (node (lf 62128917192777) (lf 9298122879135705120814) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 1130537662861443182) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 783713206178758790) (lf 13087522846) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023607) (lf 100067101294636) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475983048) (lf 954873077803106376) (lf 136354475983048) (lf 136354475983048)) (node (lf 139104933028021) (lf 7674593209172499939340) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020038606868) (lf 864777994370547742) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 16107044942) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818512) (lf 1130537656284774412) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712130745) (lf 107762206408726) (lf 16712130745) (lf 16712130745))) (node (node (lf 11208532105) (lf 954862087988478004) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 8855337962174994251806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 135253218738246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 1117010368419266646) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 7305550239107557474312) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161436819) (lf 13087801408) (lf 14161436819) (lf 14161436819)) (node (lf 1007677) (lf 116559910174766) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 1135024762163740750) (lf 1827019) (lf 1827019)) (node (lf 66528440377431) (lf 7305586271203111387150) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12953313437) (lf 878297596391964716) (lf 12953313437) (lf 12953313437)) (node (lf 1441187619047702584) (lf 136354475212896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1130512367651176462) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675216444) (lf 8707755005684329529380) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3154485291) (lf 954863182198366262) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 8855220876281263800364) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 16845832248) (lf 132506789404873) (lf 132506789404873)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 1116998268757762112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906513037) (lf 8855446056262632734764) (lf 15906513037) (lf 15906513037)) (node (lf 68727060930667) (lf 1130531063107223622) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3342711) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 98966515908636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1008906378532208694) (lf 1761367) (lf 1761367)) (node (lf 132507124957392) (lf 7305793433487435923464) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 12214452278) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 9298240000213807661152) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440087) (lf 8781587005880947834894) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10773348927599370608674) (lf 1144008874291871788) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369674949) (lf 9150404801462079504412) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 16845537300) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 9003056044246666379320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 1144024269602144328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100948774286038799349235726) (lf 9150449847353957941294) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 1130538760359821392) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3408255) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418967) (lf 105563719991326) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150857) (lf 1135012667535769664) (lf 14430150857) (lf 14430150857)) (node (lf 66528305913909) (lf 114358336749576) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963857191810515078) (lf 878307490923020316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 139650862661696) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 10402988040) (lf 15101321431) (lf 15101321431)) (node (lf 66528440393833) (lf 8560226080294565445652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144912192639614982) (lf 1080959575597277230) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035937878814244998) (lf 7895990176750040891422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 1130531060825522212) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 127556503011396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 1080980471888609364) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078771784) (lf 9371954891426951331886) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110620845065368920025317422) (lf 16375832692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435940873) (lf 11678277678) (lf 5435940873) (lf 5435940873)) (node (lf 12416639157) (lf 116559775957036) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1144024264971239496) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 101164465455116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 107212987547678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 117661971955796) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 698139315632504846) (lf 1843421) (lf 1843421)) (node (lf 16712016057) (lf 8560226081394077073430) (lf 16712016057) (lf 16712016057))) (node (node (lf 15637733513) (lf 963869282075697204) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 1116979577060179998) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1130537658029604902) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 129756331606096) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 1144031961552699459) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9150485879449511854132) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 7305577260705321746440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004465157) (lf 639011) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007679) (lf 136351119769646) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 1135039055815114830) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 82472901722126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12886196380) (lf 864785697394393132) (lf 12886196380) (lf 12886196380)) (node (lf 1597507) (lf 138554572243056) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703804) (lf 134151425392676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11745452171) (lf 1116999922186387510) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 936856485035114564) (lf 136905372803301) (lf 136905372803301)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 1144021520621748288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611341) (lf 9372062976718496792620) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091627) (lf 1130537660177088582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 10469621788) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 8855401025763917086774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256632915856606773254) (lf 16644595832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575901) (lf 131953610063926) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 698134917183275016) (lf 16980353181) (lf 16980353181)) (node (lf 140204310421687) (lf 129751902421006) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11611185285) (lf 878300895061114926) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 1116978477548552220) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 1130511268676403222) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 7674737355146901635140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 4362461229) (lf 117653516173379) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644899552838074382) (lf 9150485876150976970798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 1130534363923857512) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 117658348077086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711868617) (lf 8855446067257749012544) (lf 16711868617) (lf 16711868617)) (node (lf 112434528969722038816768052) (lf 134149546344456) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7896026205551422750854) (lf 954870333855924252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 123158724870216) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1130485979237498892) (lf 14967038111) (lf 14967038111)) (node (lf 13872496543863466164280) (lf 134150351650836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503581351) (lf 1135014320159031342) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 7822230222052832739358) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 1130504672680280102) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 8781587036667273412678) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1135023662652096579) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 9372080992216517935150) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 5239505895649074839560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 663565) (lf 12080144436) (lf 663565) (lf 663565)) (node (lf 16711622839) (lf 136350985551916) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 9372026963314640552008) (lf 680011) (lf 680011)) (node (lf 9298276040563618513108) (lf 108861046964236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960982613777399830) (lf 1080971123556745246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 138552693194836) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 747682759824424974) (lf 827459) (lf 827459)) (node (lf 1007731) (lf 127553416003606) (lf 1007731) (lf 1007731))) (node (node (lf 15637880969) (lf 1135006073083625524) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614601) (lf 8855401012569777553438) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1130512370469748792) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 129757942218856) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 1135039055815114819) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 8265096207105371308084) (lf 14295916741) (lf 14295916741)) (node (lf 62129722695761) (lf 7305586267904576503816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626131) (lf 14228414548) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 105565196386356) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 9298167936022699835476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162423) (lf 101164599672846) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15033958556) (lf 107213927071788) (lf 15033958556) (lf 15033958556)) (node (lf 680003) (lf 139654889193596) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130538755930636302) (lf 1990851) (lf 1990851)) (node (lf 2089087) (lf 7674737338654227218470) (lf 2089087) (lf 2089087))) (node (node (lf 3020251173) (lf 1144021519950659638) (lf 3020251173) (lf 3020251173)) (node (lf 1663115) (lf 8855337969871575646252) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 1071964473856475204) (lf 15638241481) (lf 15638241481)) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 7449468943) (lf 954873085252239432) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472298791052) (lf 819750794927980590) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104127639725) (lf 13288562758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038151) (lf 9371954895824997842998) (lf 14967038151) (lf 14967038151)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 17046986878) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 109964048269376) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1130511267736879112) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 82473304375316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15369281669) (lf 900815593925050414) (lf 15369281669) (lf 15369281669)) (node (lf 56630151012359) (lf 9150593952646429409308) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 108864805060676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 7583834159) (lf 136347495546947) (lf 7583834159) (lf 7583834159)) (node (lf 5436465225) (lf 1080959575597367342) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 1130534364192292972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86871016292486) (lf 10469531676) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653868811560468630) (lf 138549069316126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950537) (lf 9298239982621621616704) (lf 16711950537) (lf 16711950537)) (node (lf 139104664576181) (lf 78074720927756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1144021518205829148) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 139651399532616) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 936833944040112140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 101165136543766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059360903) (lf 864790088998453300) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 7896026205547059920926) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 1008923970718318659) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9150404814656219037748) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 76974940848136) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 100067235512366) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 1135023662652096590) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 130851279847436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966579351) (lf 1135014319085289502) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 136353804124246) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 882790748645785614) (lf 1892581) (lf 1892581)) (node (lf 2056427) (lf 101166076067876) (lf 2056427) (lf 2056427))) (node (node (lf 1044936279761125512) (lf 878307492667850806) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027399365) (lf 8855446048566051340318) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757368004680) (lf 1130534360702631992) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326245) (lf 130857722298476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 1135043458626453624) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482325) (lf 9298167918430513791028) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107241) (lf 7305649318299359805448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 117659824472116) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9372062998708729348180) (lf 6510321693) (lf 6510321693)) (node (lf 113038991888536552793096246) (lf 8781532962685419290638) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 352291) (lf 963864889196724268) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8855220867485170778140) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1130493676355878932) (lf 1876069) (lf 1876069)) (node (lf 14093884496544365527102) (lf 135251071254566) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 59926403915789) (lf 954868679756505152) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906463941) (lf 1008900880974069804) (lf 15906463941) (lf 15906463941)) (node (lf 16712016073) (lf 1130538759554515012) (lf 16712016073) (lf 16712016073)) (lf 3211577))))))
set_option maxRecDepth 524288 in
private def p32522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21b28b3c21d03594596391865b0af9423603e908ca2c7168c24191129fff0de47ff51618536453a8afc5bb09220e8a8aed14700be21cc8adc0830f5f214c3d742bd8b9e01c41d842bb85760bfc15e50fb82f643ea8acc6d704aa1b6a8a7c17d229d455e0be8295035e22642f05155894a0ec28a9c011001a04b28a8c00d025d453e2d98065035d1d0e34b87430e4d0eae1bd83aaa29b05f406e8293035e1ee608d87e50dc321ec3dc428f80ee0eba081c19b02060a2e14782f7051504d625183aa826304d400c81308db71b842b186daa297114428384228fd721f43f551498d5a1abc65a51478b62177a8a2c5a70349450e15982a903b511f623e84f6a2830234055513f8d2e1b62151c5a30db10a8615182a1062544f61ac82b4a277037c0974f0f888a02d43218f0ea273037c0854f0d9e1a19e4785472982020a22392c7250ad61ca289bc185038717440e1513586a641ea899c8b7100f0bcc40988068ff322543fc51318dde1bac58e512f88c21a8a440c89b110144b604680bea257061c0f58028a2530a540d751278432198a892c01b0af9448e2df83a186e60e82890c37300d20e8a88fc251062544760c285cd0af91f5e3eb889b0f59446e2ee81ad1133199c43647ed91321fb2416d107105922ae45588ad1061430e00c90c2a2330f241de8d22a22f07a4116511588e2228c41ac8951069444e1bc83e3008e0e4a888c57d0eba1a7427b510f87c2180244fc2c716351e7e44f879f10ae150a886c8a311271ce43d0c7a11125442e18c87648ec713f43b1438386e20e0a884c7d5220f226440f419182f606423b2c7530ec944160368088a207170430050fd8eba43f2880c3710b0a0f0c1c150ff8cc607a418950fd8d3213da87dc2610b0e00ec0c947fd85961f8444c87fca1f31b4c3b850f781be041a87ac53906c61e2a879c50d0712106a878c75b0a6a1c7c3c450ef82760d2c05b8158a1db17e4875c4530d2143a61ab90e78eb61c0c3c450e58d9e1af42be50e38eaa1bac3bc50e190ba217c40747738eb60d5c29887890b920cb428487730c0a043286fc53121bb1d6c1ab878aa1b7125c86cd05d0f991e4e2898772821b1d643b887730d2e16742be410982120044086479180161e4c3c843b380f60eca272c75b0e061e2427286a2a1af15143bf90d59fe621521d9c37b0952173c1d950d386c21e32868c6750b5a1782867c587032143361ae8786a197121c26150c989460ec2863c32b02e143160ae812f2187007c05f50c182ea142c0b750bf84b20c4a85ec50d083d42ee12882b6a173014408547ffa14e1ffa85bc89910d9427609e909ca16b037c099478d8eb61e321d6c37b075942ce22f84f6910707a410647b591361ed23ccc799110542c66b98d7109ed42be853886ea15b214c40d50ab82ba04b4854c01f0179429e44d87d6a14b057406143ad894a0f4c1d650a387aa42862e290989167038418947df82ba22ca3cec79d0fbd025e0a18096a13f025405f509d89ee0bf40a7509b86f60eb284cc37b075d42361bd908ca107065c01447c9a1061f2284bc6390465425621790938f461f3a3d4c7a90f911d8e3a98762916702fc00f812c905722cc41550918c0a197a847c75b038617342e8878ca11b174c1d7508b830a070a844c0df0259421e5578169152542160a28176905320a4841c8ad10a9420607f80f9005141fe34f8726a0fb15c436c507b83d208ca83cc37b076541de0b5816d151141d682f8544a0e70dec2e983b2a0e306142e981c2a0df141c228841aa0db117c246506b915a20a23dbc87b0f6d21d64448874a0d31a5c36b47f58a0e106a3d3c7a70fe9419e284833320cb1d643b948179136205a40cc87511122062831c855107722b441d50618f82215a3d1c7a310551ea63d488550a89417e7fe88569087217c421505d8f4220fa82dc32d06d941665609057965e059c55250559036214c3ee5053865240b23f9c7f3112a1f0a3c3c75b0f0d414640b889b10dd413e09f8143017d4136356831f0ecd412e3028636a0931fcc44a88a2a08f07a411750458b861802821c1e90c66066410750418b2e1b642b58600a07f157c391503d8ad615c432f503b8abe158432f424d841a0c4c0c5824d04d140e63d288a6a06f0264306902ca06b1724391500f8642403a819cff3113940c63aa85290c7e1de280fc31d203d40be0c38189062540b60f48212a0571f8444c8814a0530924813c24317ed40961fb84f6a0470be411750218eb20cdc31a8774a0031d4c800501f8ea614143568766a03b401c1b3501b901a1f0645087c0a0330cbc0f48195202e103c1075017832a0cbc10647f191421fc280ac37d06fe13da809c3fd09ed404622e8474a01f14143098768a01b0944805c1e9065e0c4a804c1390a0a051a803cffd101940161648af8a007093c14f50018a0a1d9a7ffc5a30725218e3ea866791321f82332c6650ad2199a062c0b31fed030e0618017018920463d388108f1f1e3c431855c916721f44594ffd9142227a7fbc7551fed3fee4058ff9915a1f227fbc52b027618fc1a7877f02b23fd645a87d190be1f427f9c8ad11553fc604c82129fdf22ac45987a90f4622744158769099e10ca7f6c32f041d3fae45588ad10151e963d287c49fd311047f3c51d0a893f9609c84ff062e051a2a4c3f50831151e2a484cb0a8d) (ReplayFast.packedGroup 6 0x3a2240c4811135481e35c857c9de3481c778520b86a20db2904c5431006215a903c0d11ed548160f8857ca40703a4014511b8b92446a900c53d02e543060b790c1029d47fe1ae8312a3fb05148fdc53d02e147e6284876ca3ef01b489d51f58b9641e28d6c0652359455e0309156a3e7105c27b51f18a0e106207dc0fb01d147be2c187350bbd47b62c78384a3c712141c94fff843606b22f1c25301d117862e1873f237d15562f185550bc11e4606e803501161e42245c48b1ffd435e038909a9ecb1ccc86b4f638a72059204bc3f7012d3d867b18f6507863d828ebd18d0b0a00f44378817070946e62d883a0a36f018410d91a58b6606b28c6c5850bb945ee39785daa2cb45cc8bf4f63877a0edc7b1510fa21e448a8afc5830e6a178a8aec5f50e8a1d24351857ca2af47a42df821b221d446e81e8720a20740ec881510f904a1fa40d6400b8f6e002a87cc5d307613fbe3a98feea1c717248b250d78b66455a867c3c122b942ae02491e2a11f16cc88d50878b0246da83bc5b323ad41362db917aa01f01cc85547df80e61f7a456c185211d228603c918c91170a5486b487f80d2469243ec37322bd21ee03491b890d705ec86748698eb243e23b9c77321bd219e29290e290bf1664887485da0ee421a0a3c139028d054e09d815282b304ec0ac476b8ea61daa0c7c17b031d06360bd818c832705ec0c94149827205220a5c13902950e1e1b8838682b704ec0ad41578276055a0aac13b02a906c60be81b0835305f40d443a386e60e8a0d6c17d035906ae0be81aa8ef71d543bd47818eaa1e023bec7550ef91de63aa877890a71d4c80748138ea641323b3c7530ecd0e961b983a48ed31d4c3b4477f8eaa1dfa3fdc8130ff51f4e40987d28f8f204c3e347b390261eca402c85f1009202642f885c8f3720243cd47b190121ec23cbc8530f2d208e42988228f77214c3dd482790fa209a401c8a110051e5645087948d2b22b434a4847915a211a3fbc8ad0fed214643d888a8d2b21fc34a455d90d61572427c8690ab92136433855c89b3214426c484b90961362424c84d09b1211e42384d8900b213c26c480390921362179c80505e51e5640182f280171e5400547978f2e002a3cdc79b001547ae2b88636a3d316fc03484270741479e2e583aaa37b018c8de517f80d245fa147c37b051d45160c19144a25f1d74897512380d2448a3c9c7590f2543be29590ee875b01ec1d640e9828203a2351c75d0d4507ce0c381f28f0b1d6c3c247898eb61e223c5c75b0f15053e09e814e834b060c0d2460b8ebe182a3b8c7590ee11dbe3ac876e8edb1d643b643b186f60ec212ec18904b911ae1bf846a82cb04fc0b247758eb21dd2800c325200121de2e78876a1e30d7487850f58eb643d2838c07d20e140862899020a3ab0c1c18082b6842f19ac32f41af8b6605f48ea81ae8423084417c8216a3cb01c484c51e3829a041608291e1803e02aa8efc07123bb172c84c42bd87b60dec25182bca16f05440ba47e18b621f8485b9146a01b0d6480647c58f8a0bcc42f8804a31b037c8ee481f82ba02f23f4c8090fd11f860be83730fc2207c0d7918d0745477615981328f7b1a4c248829b0f79476e00780c0a23705f410e86752235476644c85dca32f1724302857c8f7b046c37f91970f79475e399912923ab22642ef50c580da43128b4d1690bb9474e27684aa826b173c09a51d190ae20ce4508832a39f00cc04144898ba20a9c3a1447d891211f28e6c17d044606b21c2c3710709471e3a691c6a39705f40d751ad82fa16cc8d6517b82fa46f4111917a838701e40c282b30385459e0be9166912b1214262483f8926136441f8895109547262c285ad0cea1772839c07d20e546de33c85dca2ab01ec8aa489b88f613da43bc37b00f612a41d848658c9e157443b889b10c94536032914ca1af01742de8731236d222628f90d68d6f163c23786b690f3222443c47b980be037414d84910f7245fa8e3c483098945f62cc917c910b1fa435b8809110947160ae812ea3871a74246517d890a45f2400c8ad10020bca1e7c5c5079d4706197828ca37f1a5c39051bd8b6e10ac1d051bb8ae2198a8dcc29322fd0f760218088875f0dec2e283dd075d46de8948693236b1bfc8cb87e887270de41c951b38ac2198a3f6c7ed0fc146c617c822ca35f010404451ad852606ba154c4a7055204c2137c27704de0c4a894c17d225146ae3018614a35305340b751558b8a0dec1ec9154a34f057405f51a586e60a6c8af917f22e745cc41151a382ba44b28d0c7ad0105104e209840109ed0f3e2cc83cea33f086406050c986f6170c1ec90c8a33b058c05f519b8e0615f2158c69b06250ab615682b10625466633f9190a32f2024447481b913621942ae47998f32206a8cac17d00ba44a62de9128879f0f3c300519386e200cc1c251918c0a198a8c7c67f0b82198a8c6c48f23170a4409951898cfe42428bec37922f9461e3e087caa30b07c41895183858e2c5a8c0c17d0b7a0a6c0d7517d80a245f28bfc17d0b7e06ba8bec3e1072545ee41191730359453e0a6804921ed1ff6149873504ca1ff48a75179801a00742d18483072545de0a6800d0032121408351758e4a1c9c2e490dea2e7214c3f3517189ce10628b7c5810bbd45b62e4872b22d715c433444a18942127427b5169a20e)) (q (ReplayFast.packedGroup 6 0x16042ee53839c52459c6e0538189d60c0c3c5537f8a0a0c943b44ffb9ff60d9a9becd6d077a35929b9c5050ed14d2e213937315c94d1e09e813f02dd34ce3e388a90ed1002e00580f49a2f34cc9a593471a2d4d2e699813d027e035c069934b1a4934ce9b8806b269a34ca9bdd37b175e02d45e4537b81622ba29bcc03f0b264ddc01b5371a69a4dc29bbd05507054dd61e89258a6e735b410d8dc4a31f18148c74d339a6638c29b8ce31209e34ce9b880d11a654dc606b8e30a67f0c34181933ea6a71654302867f0b824d4c31b536fa09e42c29b6c13d027e05ca9b5cdc1078a36e29b4ce29078a37da9b3c6b90ee14cfe117933ea6cb04f409f8170a0fb41f431b536385a20a229a9c2fb09c64d4a980c04f26014d862e0865ea6bf03346b4535da6ba0f1c1e48deea6bb34941e18d1ca6b701a4847535980be0e8a9abc60522394d5631b9353a6921dc29a8c6c50ee126e614a89b8a69f0f4c8ee534d827a04fc9a5c55302e14d262cb87490c014d1e0698d4aa68b050c09f80c78452031a988c52126214d0e02e9166a6834d0410f821b1b954d0627a84eb09c613c46ab821d21614cfe0a1813f018d4cf61a08366a677413c116533986f21082434c50f066621a299bc1b5036e41e299ac6190c4a15f2999c4fd203a1da2998c1b70ba9181e3af860709ed4cbe0c3818504594cb6090812700514cae255845f09914c061419300a6530de41be8418a64f188c30b857ca64b1afc368857ca64715ac2af86dc908310bc3d18840a64318a4210531f89fe0c82937c34924dd418627f832120c2150a98ec4430a3a4c6e27f832120c2151298cc0b308864c5e0ac87c90a8d1ece3d98860a62b168c2458393262702940a7531182b24c3e3e4854286430c8404e81489f43116420e4ea79f423a9c1dd8fb2a61b0f141e18eb0a6173eac74c83c91f5d4c2628886c526054c1e0d98230a60b06e415d530386721dc296bc51725ad4c062d281a4846b1c2c29a8788846308d41808230a5ff18a420c52fd88ba211a97dc1b30575322632c92f298b3322463782c718b1322616482c319114be60d992f7a3aa08ba97ac53125e70d843c552f19ffa49fa668c6ad0d5e3342977c50920c94bb627e8812a5d7119c07452e9865a41920adc52d069e1be40ad52e7869e14b43bf52a781d64a9a899c7550dda093c899877ca5cb1a7423552e38d3e4982970d10d2001056e08a87811fea056a96fc0b72571425e0569096a5bb1c343c44269a09209a296dcff324e14b662d285a10ee949be28f926e9127224c42c52d78672419296ac6b3251d4b4e3638770a5a306fc89e52cf8c4e186c2be52cd86864ab629292aca5970d0c3be52af8a524aba964c31f0d661d9a44bc809112d22ae22e86eb08ea22ac3be52a3866e4a8a963c52b069e4aba962c6410efd4b0e12882889073167c1c94805900a229a3d3c7a710714b060dc82b4a57f14b493852bd89da107a95dc1a705394a3e18f928f0ecd4ae61a38527022a1bbc0ad829f256f1fe43e652a38a124a8a95ac65906c208bc03a8232a5673fcc3bf52b18f8e20e2957c63f0efd4ab6375877ca5570c94282860d0ed14aa60ca8286a54f1a9414452a581d60a2a635c6ab0d5a31aa951c62b20c94a86404853ea53f424c21952778eaa1be41279276a53b0d3c3be929b9fea056294cc5c90e414a5e2e783aaa52b20ac21652938c9a1dfa948c6ed0df23422947d04904d54a36457928b9ffa204a944c77f105610ca943c307041d4a16180820ea50714043558766a50314a4938527f8d56400293ed0330ecd49ee40288b4a4f320d42385277a2661e0293ac47909ed49ce37c877ca4e30d24937c6ed0ef949b61278800a4d703cc0a54843908622d2934c4870db5499e08786e3057149960d9822c9e771e8c2174e7780f6426a73acf3b1cee01a40338e749cef3cec74280651ced3cee02d805d00be3cea01bc593006d0b2e92082630595108e06f80490845498e2df81aca4c3038412e52118e5a1552854c075242104de0ae8073215204da8e2c0732389497e33e85dca4bb0d8c29c8788a4b714c43c4525980ee47728f6c46f23d9495e3d18848a4ab097c0c951bb8ad646ea24fc5a7093d494e18992518d360972927c83d0925478e1e691e2a49b18240f9524b8ae2158436e52258b0e16b433a9225006d127e02983928933127c24c84f68f6f1edc0c95249881a404a8b4c5ad0ce610948b451a780e6469a245c0510915491e2c88036a2cf16e48b3524184c64902922c07b2141490e2c9838287ab17141ea52418b22064a91fc3f50c151ffe12882b885971ffc16547b78f6e03d291ec55308b1207e039881e87ab0f54147523ba3b6022291cc67d077a177291bc3b722ad48d603088631ffd48ce2478553098d45a68b483a0a4630e0c82885dc806f00dc0fc8190a45f00f41308192a45b019414991caa457129486b5229807e0ee40c990af228d489e197902ca44b429c43785dca44720743ce8192a44301a42df9166a43f05340b8521d80d646ba90dc045011148660228210a42f164c0c8905507090ebe03883ae8fb701ac04447b78f6e1f6a211c4870215107620e84df0845462e333919f22fe007c8c552158b7e01a410e8425221d467e2df80690cce467c0d652138c5a1a2a908c229241f1734845520d86b60ae244dc4690d3e) (q (ReplayFast.packedGroup 6 0x456e1ab90dd232e1e2286ad2c721aa3fa28abc3610cba06dc823513d81fe053a893c25102024d8a892c34f0ef9443e19285050f823ff40a392a72001439e0d9913ca1b7149493950b58e0e1c4499a50a38a620d743c450718a2a4c52826c5030641408e28f85429ec7390c2be875d04aa402a721c1b70cae411a714c51b09fe150a711c65921e9022e86d8156806b0c0417a820e8017022c01a800a9c27408c1b64e098a8637f686a877c9bef0d649324def8d8e1dba6f5c30705ee06541074dc5865e37126e5c32f05ba06546e2d2872551370618c92829b7b14140a44db986020bd431682129b5301d489b447d80a211f441c4d9b8c6a1e4a6cac53d02e936261b086590f0d35c6384919a9adb0d8c29c90f50f1219548cd4d6986c63d8a6b2c04b041606926afc3ff082213da6abc59d26ad2106291845d108212526aac0310b0e433a6a7c0e124a1352e02e91a49a7f00fc2c983849a5b01b485a4d298c0a34962e5865e9a4316bc39785de9a3b099c0c947ab80d245a23c8c817273513ae8bc9098860747640d640c7852606ba02ccd1d00b201c41ed8d2480b334740638d25269a01ac02c8e0901a2359202cc06b1af201649a6806f00da015c9ca8e43027a050c1818d1701a210540558d711bde07d47b585850f550c0e1b98e4307720ef46f78dc11b36167c889841502fa46dc2428d3f0fc61e446c44059a69a13ac70680591a52031c18683031c463494037806b1a424df4116934a9a4b46bc9b840c789d60ed468e83e307d24e540638e0d1c46348482780d11ad93486037806b1b8a455c6b640c79a42390c09e8143018e345a690cd17076a04f40a180ab03ea3484037806b1de2161c3d58deb1bde36e48ab8d5e9a4304f40a180ab03ea34942c287ab209e3482692d04f1a49307e034910e8f5700fc3d5479d80d24132278c5bf00d2199c89381ac89d7016427583eb1a5d13ae02c84eb039e34ba275c79d1c86165427585c11a9e4d4c300937104161d3c8d781d889d7345c60f800d027a050c27581f5015513ae7218c1f001a015c68e840f082a01ac2758e43027a050c055820b1a5913ae27a84eb09c613c46e58df71c52384c91b90b09a5b34846928d1b0faa199c8b3938301a2355a692cdef01a2357a690cf6b01a2355268ec0591a5d346e01f85930321307e7219371082a01642078c1e8f3b390c02c8d1b26e21e740208d2e983f4dc48d78c1e9a37390c006879d1a2d307e6908d251a5a347468d83b724291e7609e81430c5a02aa02cce431a9601649a6922f082a345a02ccd1700b201dc6de40599c860dec3ce938b00b20c34181822d1ad2352c1da8059248a0dec3ce938b26820c0c186822d1a960ed4721841506124dbc9b59369026a0afc71883c51abe36546fe84290536307a6a5cd4b26de345a6a5cd4b1c3a345c6d48dbd20e136a603b90709ad317148cc4d4b9b5235a40168d4a9b53390c6b480310066428c20a8da8a147390c3ce8d71827a050c0634d699c86345c2078d691a2e35c4838813f1b6701d48964d71861a0c0c09f822f018641c26b4cd171c8601642ca86050cfe35a431b840f041635c4721840f0b8219fc3028663043236cc114907181b24d7a6d9ce43081e017c06c8dc12742498c81592429ae303647b54d699c86345c3ce813d028618d40554d5b803a44926a7c01b003a1654302867f0b8215f4300865f09d60c0c87347ab870641540c8479d801a4dc4025804d0056016472190a31ad235c499d939f039a468402f8d5b1a9e41c4041879d0f56441c6d94d4f801a4dc40248d4e9ab703346ad479d8f3a456c3ee51a1819a35926b8c0591ad2171c00693711c861654302867f1ae135a66b4800d26e2390c02c85952342003499f80cd1aad35a6851800d26e2390c02c859526764d146b491a18c0a19fc2e08d719ae24682887c5bf221d35c63028013002a0bec271939d0cbd35a60d3800d267e03346b28d69242a35c29a2c00d081e4dc299dc00d26e20134207922fa45e0eec1e28e08a45f37ac1df8deea343029c31b50a380b2003485180d91c611e762c9922e80b302047218d1700b210543ce936f26b9016602c879d9a2e390c06c840f1c45016668b80d900b21e72838c0cd1abd016606c80591a2e390c8388077081e4d7a838d07101b201648d0933b209e4d7a99dce43061a0c0c99d9398a34341c42c2904f019a355c8d0805d211d41c606c805906f6345c9c5804b268a01f4040830d027a0c0c09f904f046641c40f182d302dd4d1603e934526be4dbe2078e429a9f03346a751a189ea13ac27184f126dd36f609f912c80b3345c9d28059006603643ced3a11c850166721813d0286016406c840f015636f40fa820b103a1e747b54dbda7364e82063c20b01550166721800d00b2205c9cd80d9274101668d08143027e017c02e80591b7a031c6b2479d8f3a21aa9d2cd171c8603649d2840f1c514e9672193a1006647249d1c58510de205c1c153a1881e10546f7539f801a413a9cec10d09d60c0c3c4539b8b0a0e0a6d9cd55237a36ca9ccc6050b961a043315397a0ea1da23ccd05f0ed11ade3cc86b6a72b00340209370a72705040a185730aea00a29c8c5c90cc54e3e02181068f6f164413387b6a71b218c0c8538b8282050c0c2807d00514e2627a813d09c6050c055804d08314e1e2968158a70b) (ReplayFast.packedGroup 6 0x1ca298ac251262949ce08087290516095493954a58fa20bcaa51c323250552860ed81e300de422aa4fc23915a552765b58b67162a2ae437680b12349526e1b6835502e1526628986290ee9525e7f99124a8b304a4a2c548980e604b23fbcaeb04725222110c3451fe61fdc1108800a92b01348a054938a6e0592624c7351e292f966268be5189152468039000a91f0c9ca33542584a25092a46c32706d9522e2868418a91332a456954878a6e04a40b25485868a0d3464f54838dde117408a8496a9031744391547f8f4a22d29f2d3e5254d51f62fd8690a7eb31345be93e527e918663288618a8f70d347fc93a4a8f314e480a544d8b825132a3bc62b25ad51d62e88750a8e7406c1b354718dde51be22e808b8a4e022aa36c77b02ed4a262949288a8af01ac037822ca81f1d6492e90f50a721724a07521f865e0b641b6819505b20cbc17f830106aa487a942c62b250a0db2136c32f04da515aa35c35306d9068619781a1285151a62b685730cbd519e1ab836ca8cb18ac34454638c724b9aa28c6eb2349508e19290089953508c593945106d251441aa830105fe0cbc654546188ca1c1435d93be9953065490f4bc5978a32dc0628ca8992b32743758c94a8bf0ee474d5431869e50c2a2ec32f28b70b641b6545984a20ad2a28d42328a22c9a9c5c06d2715507e192941ea8a30b64a2853fd864a14149fe5457840a0c4aa2ac0cd1af5514e44e8ff321b55146a118b27065e0db2776c6ef1dd9513e2f4857ca89b170c3c6544b8dda4692a24c7c11b794b1e28892c68193032476754478b861c8a05ec00f01792f065e08aeb068a511a5e0cbc11845511e5b28ab928662daaa22c46b09ed5016293834f21b60454a024bc199362f0464f9443869650caa20c34d255950fe1388312a87b139c0b2543b865e068407e8284a87301b4099543183d208b482380ad0c7250c49c354378346371290fc285243e405aa1ac1e303b601bc89b520f83c6076c037920ea86719049d294319fea4b9a960c1252581508e1b29422a85f1c3492e52458c4e4912a11d423285b07a40bb80a9202d50ae054820ca853028c10654278e26509609482b8a84708f457554218152505a9b1c51126c5506612893f7201a1d74a0c541fa01240049d9c0eb2765070e29c83630385507618c8766a8371c7c3c6477b8d8e4512110c2210ef55066128900d06b21d7c94346198c3248fa064c0c91d19505e0ca8210a82b197486954138d96067414554118c5a08426b6d0f50ca235b2a07d015021950360cd8284a79b0d8432e822f0ba24da20e1c1c3279a4da2a05c6290f255026316820ea52714a49495407a68a22daa02cff502ad499e892926702ad500e24f940189ba13b421053ff83124ee284bd2e7212e4e1a9fec769207236f29fdc2ff05094fe63af81ed06254fde19781a30d960a1a9d2c52d27492f965f2929d16f94ede05493b6a7eb2f949538b7ca7e710fc1cb842e85e317ec0ca81da84430bc4110829ca7e30d2c0ac53ef8282094c80553ed8a0a0c949f28146a78302ec9e053eb81fa4c4a9f4c0b106964cfa9f3c07501814f9681c9000a7c71a943b353e1a76a1f2a9efc6d70511206640c8614a7bb03dc07e8028a7b71b5c14553d98c1a10629ebcb67058e2c529eac6a50e714f4e1c4841c8e530cc439453d18c0a083a456c32f060e09c410641c3838622b403a8d68a79f08f41248c48a367157c8d953cda15222b403c8164a79709245b253c9860e0be41869204a78f06d404281dea78b2d6c08a8ab8a7870c1c17c8286a78302e40144bff97fe02cc5d553bf84aa1a8a35bc6b7232d4ef612a86bb09c94eee21083df083d4ee612980289a670c8c2828d33254d4ede28a814ea76b1f0495353b38d4a0a329aec71d26b94ec60da80bb04614ebe1fa83f703e54eb627184f52712107a902d02f240a0c4a9d5c5f90d1d4ea66ad857d004603029d3c25506254e96058815882a704540a953a18ac6157c3935265a4ca0a329b7c313205e07b42be4c3d865e4dba5e5cbcb187a02cc5d84bcb816202d45e550eb8bfa43aa9cec01f02654e664318192a72b1a742be538b80d635a29c2c0b30a5605629c1c2490486303a9bed25d272243d29b7c20f26d709b418953698a720d8c3c653638202053a9afc65d0af94d7638b857ca6a707b491f534d829a10829a5c33d20394d164088366a68319642fe868aa67f149c0ac533b9ff20d040ac5333866a02a410953218cb648fa98cc335015240b298ac35b06254c0e08a92ef8a4e055a964c4ed08314b1e19781010152053a962c19d03c54aa60f78df6a54f1414190529d90a6141481c8320a50f15f493181c1056d49ce0ce857ca4cb0c1c10a52638e0e1c442be5251833a076a906c2512419491619781a3248707a410752398ca6195c2be48898eaa2222709c3531c251eae1de87aaa46f16cc9c2522f86324cca914c51d2631485e2c99228a3db16c491c51278d9a449a8f1c34d258934862c18d209a3b164468e51d98a264c828d2c52d25393ffe01f92168eaf01847ff46958eae1a52892c52d2249436e1a490da9bdf0ccc6f74dbd864a36f28d0c03f2485466e0349262a33314049645197807a47b26b2c05123c504d61bd813490fb019c43e4d4f8b423592139c2731a9d45a619692eea28b145c98150f980fa43e2029c0532289)))) (q (q (ReplayFast.packedGroup 6 0x54eaaa7d02f0626083c7f7869f033215f2aa6c1990c660842aa5c7c72a9322a4a885547814e0832a88d51116d155161ab94f0aa3340dc406550b8d42119c12e411982322daaa32c3530652542a65cc6ed292d32762fd9464990b3214631951918b9321664295191939321665c82c51909550e12c82b6aa8306cc1ac9430a99b0834a6681dcaa7f06cc1ac9046a9a30d0ca68553d88d21a8aa96d4f701ae036472f55139e26033475754afa95e0762a7bcedd01a63aba08cc11902ed425e3ae825b06253fbe2bb802704b9046608c817089af3fe47f9909682332a7407781192a5a1fdc7f78c7f09ae531c63e44d7865253dc7f98c730a524a0426b8c5c9fdf0ca4a89953b013240b4306862d168a2d94a4f8b152a760c74294863f29ea11140658fef16d154ee6de8b68aa270ca41a987bf1fe653c45a2852909ae2c541a4877d0dda2d9a26bc35303660b4c26b9513208d531e19494f284430c54a90411d8a4a531a08cc22102e1001608e8005023154e6a819039a0724662a9bc325115e22dca9ac79b268954ce0c1818503b532de9e78241196d08861108176aa630b541b653518a1e4d42110c2212a5f03bca96c3291b351fce07987f2aa57065c0538210aa5303bca93c329293d08863fb8221160154960608164aa47095c15c4221953a03bc194949f06aa0db416f82c102720c745b58b67162a2bac1278221113a407c5b442218eaa1bb411055218686547e1648366aa3b18a43b6551b90163fcc95652bb8dda4aea077c0ef15a5546616182c718f932761648c9caa2f11142165515a98635c28ecc37906fa537c8ec54c38a26530aa83c5fd0d2103be0778176a5770d24162824f027614b489291a5226622c405681e50ff24aec11654f98d2e1c8a077c0ef065a502ca5f54f386a653c616f836ca98718bc361876ca8370d74a0d52078a261e4c3b8861d0c5e481aa4fc351290f0b4c1b6548581e61abc13554278b8a15f29f9c64308651b16362876ca5ef00340604d3386b6521a627d48518460d246274d138bfe0782654c35903660b4c65487d1116a449497386e30c724bda654c2d3069e14b46748157015a043c5f2cdf7060e439a077c0ef02e1041602481048f370c94a7940ef81de05da049c227012503be5b480ef153a2b4c3fb9507160103be0778d130f362f9454e479b86aa1e6a5f2c0ef15a650bc689835517ca17ec1b682f7284e08e46278c450a4a4a9c3df8ff31a664f9430686a52a2a1a225f2cad304722f9226bc1b323aa135c97d479b86da0bdc17c90e709af05746fb40efa93e2b4ca7894c3153a53e46898ca906aa0db417c92a70f7e17ec5b58b15168a0d2426b93e481db03b4077879a89af14a441d906b1fe61a94359875116a21b8c25e84b10f022cdc5ad8639072e08cc24980ad09ae4fcaa8ac7512a2718e43718778a7eb2d9c1628b149a271fdca898d132a260b7c569823927e941f62ce907caa270b7c1698ad329f353e4a61ce23298553e63fb9513170e320463e8c5d254e53e43df5513953a541ea8392a6aa23407c5b3550f8d4a1d42155c2ab045954362cb848caa1707a481b88af0f96425a819d01f20664ab2a84c60d08394f4e22993d2aa0f2d9c3e388a9203d4fd662586ad27e954161c785a8a5b74b6c80f5009a0123d7c1339000aa070c7428180f3028d4b5628280f325a9540640694ff867a0d9a81bc3250a0a1f047fe9036a12f0d3c84b5463a8c62f7a981c347260553f635693e4a9f7157c36c54f99fe64a0463954f7864a14143df889d206f36f481b8768a9eb0d2495754f38f823ff4804826520014ade08a8527053e4adc0ab54f18fee2c02689cc1b04722faa683c5970db11fce3f9826a9a0b14149474c959a0a325464f4d059a0a344c3778d069a0b1bb437c8d04a92f525c40554ef86864aba9afc65b26bd53b62c38192a9d744b403b806b07d953a60068106a9cf0a240278286a9cb010c0ec54e382c640549e054e18e4a3e52a6fc023002a02aaa6ec52d069e055a9c3c3330da6143c3ba4ce9869e4e1a669c50d084213b42464cc999a633a42258cc899a7111466953d7a7ae2c9aa6dc1ef013e025a952c6a5254932a6a618ad28fef1fdc65454d9868614a41b38feb24e11fde16c87f6a5a318e40568230824b04949684cd3887e334a9c1d383164d535e2ce8636a9ab174439354758bca51d2a69c0b323491fde3fb8ca999522b4c1218b26a9a3501c3bf54cf830e0614117529ba5ce0d3c296929a9b6708cc6d9822ea65f02fc99754cd80d644b2a65c5a10c6d53260db8230a98f1be43c0528784a21b2c35d9286a30b1d7c8c254c586a65232a61ca9d253a2d923fbc32728d61fdaa31d4c119d10a667f994630eaa0d1c09d8ff91fe64e1c14c80ad10020794119411f824a047c01454c1868e4e1214cc3490a5a449414c8156a8ff51fc95352db913a14a496d54bf848e2d929d3c75d274d493619992d2a1671434859409381264932a07d02f0a2e04f4a0792d6a97b144c3c9940f8c3a503aa5dc167164d52e69c58088a7d7145419893eaa93f527c57554b78f820c82a5ac697207e1b5aa59c843092552c623384f6a81b0cc407e940ca95f17fc044542786b6509aa56c6cd0e515276a4e8aeaa4cf14b41a78ff91fe6499a96ec35d25b952ae14285a5051152a61ad82b6a5830d6c96054a784a2) (ReplayFast.packedGroup 6 0x150a63cc15d01d1313629e8176989740bc9dc8312984715ac2af86d69837370418c901c982314841a08c0f8a8a1f240ac4c099ff605625ffc34b26212fbe0a7802909ba03a25f5c2890d2e52ac9ef4bdf9012151a448c8911076124a5e5c23d1763090c5614bab8a36124a502c01727391fce2bb856d0e4d1e0ea81918726051b1628786c48e8704fca09816489130c943e08ffd1b7a4dcc23cc09924d909ce35787f281df4e0ca438a0501de04f423c875b06560d5c1b6954f05820b643a187610a2e451496b859d09121e243c38fef0a6a181409893c516ca091c120878304e62ffc5f78c091dda30423c1cc23188a2ec43778c4a891303bc3a1914525ae167428b847906ae0cac1b682d905821d6c09e902f290e2814371869716ca33dc12382410f0614d42448bb1175608c25d8cc1b1762308c9db8c448e8711e41ab80ef06560db416c954f290e281409e875b0e861e243c3853502624f145e58b65048e2d9c5b48f5d17be1ab47ad8beb15a63bbc0f480cd045a072c73d4beba186089c9294bdf98ba1bbc63c4bcb940a521c23c83570e861e2429a93c50262030c5e58eee8e8711e41ab80ef06560db416c82c12a9e521c502813d16ce31345b2824716d21d0c5d58beb03d22f7a5f5cbff1e362faa5efc32b06da08b40e2942b15a52eae37183570eb6430caa98313044e07a486e8bef17d62eac29a824f256e30223a1cc4d01de0cac23c835706da0b64aa79487140a04f43ad86db0e861a5c63f86d90b3a2f7c288845f0a6a490c27b955f21b92f7e16c832b2a9e1b6c3a186971a0e31fc36c859d248612bc22c8cc91ed6303c64d8c7b049e2f7a607c24717fe3c325efcbdf1a1e518c64d8c7b181e04ec1a38753063e1f2c0fb8794989b281423c80ef2a9e521c195835706da0b645b380c3179655745b282411836313478dc6ad1e35521e23c835d01de4e0c997c32b290d3fbe3ad80c306c24cbc3c382271fde0c4a9e2d3c516293fbe7f79546aabf024c84f83130032554aaaec743227e14d438d85610cc643728adc595209533de3ad901522b531fe2d286d88e871a5c36c855f0e8531de63b8cf718fd31de3568c768faf020c3eb8190aab70b4c16c825c817b01ac05e8088a3ab0b5c0d991d51bed55662d081a4aa9f0cacaa25413855e0c4a9c1ca0502e930b616e9412940b03bc3fb847902ce497487a85c906c604f43ad9383066a40bcaac8a0505c230b40f4865b0626553c157869f1fde35a487190a9033216540ed4a0581de059c23c875b06c604f49c18335185a07a46fb831304ae2d941248a052853065ca14555988f21d6c1b180ef027a4e0c19a902f0fee059c87a925d285e1c0c61681e906263fbc9af80a9279d4e0e07781672705503e1b1813d0eb60ce4a0752f786c650bc11a813294133ccc7e98f7b0ffa3f2a157c2af141103260648ef6801f003c97b5557801e003405f5395a02a4e5427b46c38c621b0c3b754bd827e1d6c81794bcaaab14d49795463a8c6326a504c0e32aa528165048a052781554e34f825ca76f093c95bc347256d49ae18e850324d544f619a93b68147144419a80a3227955461948bc4823b0d2408e53a5869a4e9263bc6ab18ed552e1968bc4aa93093c3f95531865a4d429e5c04f04191a6e12b869a88f34f2c23c549d8e0a5272a66c46509ed52763879334a223129c3954bc18b9e444223ccbc1164e03bc195940b01de1fdca4e8b010656527c23c816706a62ae45b58b69162a2d9c18f92baa97f0d1c1a78c9ea93b527407754bb83ce0c6c3ca549d8656527c23c8167293911e6195940b08f1483e1f483dc88f311e419594f1226f0c04627c62d26651e0618f876a88f32dac16f832b02ce527ca798c4f0bf61fdc55c852d297e1f4445a84790ea21b8c3c086390d1229cca1a81a5001a011489b81e094e7157c2d094a088f31fdca5d832b293e53cc16f85fb14e6145423c86df0ad652846a79301029d11e628a85fb05be0caca79949f08f21a3c243814f1a9e483a23cc32b29e20c140b38478a97f313c9d28aeaa97717ec34886890656527ca7982df02ce53c41828a730fee11e436f90138ad645aa23cc515027a12c424384790a76404c0a74a738abe1694a50469b85ae439a139c59d027a0d4c0f4902f14e60c4c34d82730afa053c0db8d4f208e08b42e094cc99770c6c95d47f18f961fc41354bc586a254c25e0c0ef29762f045e28cba978303bca5f832b17820d4c1b68b6b03d22ae4a1881c528552f06195949f178152fea5f8ad29b370cdc6cd55478d364d7aa9dc1c5041954be0cb9546a6cf0cdc9b3532f8042006c99753cf83320832539ca731fde32de19b8312985b4f3c65b8c2caa530664108550587ea4e4208cc50d0842046420f46dd8b461b72a27c5f3289d1b2636495048fe70c743f99502aa23461c9f453f5803e0064060424d87ea13da077c0ef02ed04661c4845881df046407787f7049a07a41ab83290eb605c4a93813f205e0c4c7f781e9279a43d492e865b0d3e410c2be424daa5e04640779529049a2a72200c50d09ee10042464cf78d5e33da126c24d02e149b63068210a0930d14936424d8fee2c0419495452a7609345b448078d361b62126caeb0eb60ca41ab813f27ea09340f28753063a04e458a8345049e201caa4424d863a2d9c356951120920932a9dc0992a96)) (q (ReplayFast.packedGroup 6 0x44a48078d769a5b018c0e381d12236441c182830b231a36fc1d1848f2b6e457c15b8d2ca2bf1d7c18783050eb617248af8668ab6f46f48628d589a5b071c6968d8103a2085c4378817214a0f8c6dd803d273542960229104983b129473b43d786160c140e381d1057a0adc1bd875f0eba060c83b857d1b7616946e791971b021294696406387ae0af41eb81c72236199c3af875b00c601a4adb8c1d214a08748688e14a14b06ac148900e983b0c3c3ae83050eb6086411781ab0b920a448884063838e07441eb8001042e21bc40b830f060a018c11785c920ee4e6c6dd40639b7e018c8528d5887af071c0e8911b0cce0f5c60e95b71b7e018c6ac55b7a36e01a46b34c1d86160c1460e53759bae01a46db43d7a2020f5a90ac22f201d44061858305038e074460ec2b70fbd0f5e60e81c703a2446c333804507ae46dc6bb82951ab90f5e6ac80d11b860f5c8824c1d86160c140e381d1056e000488d86670ebe0c3c3ad9101045a307490a91b7043a48ac6b952158ebe1d6c6ac821f2456373260ec1ab183a35641eb80d11b8544061858305038e074415b911b042e21bc40b8667061e48540d5900f045e49649ba83d71b7644046e1522b8b9619a290ac21906160c140e381d1056e403a8c6c3db2455457e862822ca23707540e381d110da085c71e50d18b9219a283bc75f0eba060c1bc85a70af9349610c8668842f1d7c279875d062213a42708183042e0dec69285a7178215f42d585cb2b6e421c8f78dc90e66458c7264dc98aaa434433e8e3f080e38aa692c75f0eb637246db8dd50b6647248c68ddf0cd634926e4c37b0ebe13cc3ae831109d213840c18dc9178215f42d585cb20ee37e46ff873321a141de2c291c90bbe1ccc7244f659c7e47246fa4dc98b4216947b285b31b92373c33c915e9ecb421c8f78e40842f1d7c3ad92151eca56fcadd82191bce41dc6dd95b9231a172410b50779c42466c3f388232242123c70380690eb616148c695a720ee19ac396911b1ca956eeadf875b2b7a3754add918cab7f16c42d98dbeab7b1d7c3ad95bd0b921984335918d1c0d56f672a875b0e661554addc66b0cc956e66df8dbb1ba21cccad34f658ebe1d740c183790b4e15f42d585c91eca36dc6e890870e6637242aa84070cfa370aadacfe1080e38ba7b2d5b500d23d94adbcde322c634846f04f65a10e47bc8b18e411c9a101c7b2867d1c5956d66eb91ef2b6948561878305045e48546eb8dbf1c2a16e48e491ef1bda56d68b18e16a42b392c2d890d10cea47242ee85831c0e1cb433a95b500d2485410e91670fce208c890848f07c6458c61a8e2d08aa131a6eecddd080e3762adad1631b9d307e10e8c1ea37b441c33391b71b9a46f46df55b39c1e37cc1dd8d2aab6316142c18dfa9a3716fc3ab88631a3556be1968770860701a418155ad83f60642ad5c06104360c0aad4c2db28d5569e2c283b9228d49861389260ab4b16cc2ef473f8e7e44fa181c5b306050aae18382aaaaff0d0c27e957eab4713ec81155a18c822222acfc44d01625662acec62d0d19566e19186132ac9566629084fd181d565e1949036982302cc2218c10a5a70ccc28492d2ab2b0b1ca7f559386ae1e223ebc1fb0fad5646148917e8fdb09841318f36849701a410e91670fda092a890c5bf2241563e0fd8d1aab1b14342105407a80e4b2aac5c51f25424b2a6fec51f1bf95626a9c8b32ab0f3dac7e982631f1953a600c94e8ab0b0ca4a335055a0aa0e1a3b7c32d0edd560e285814ea4cb0cbc0ca9264ab03508c8c38156aaff0c648118e0910ae21847fe8811283a1cc41b3510da21a5072a8ac6c524ba1874a8a557d865a502aabdc3610f0d55e61b28c4caaef17141d555758a8e4384a9055738c3a48fa3bac62f0d9e1dd2ab8c34f255955be18a951ea53f02dc94f556d863a051aab5c34d1c11520e293948285e30b7417846c3866e1b0a0a9c34702a54c860f89320a5270d3494951278662449a68ec03b1a3954f612d953caad30c3402c860d05f6084aab3c0311ed51f8603487e0a31701cc8c548ab8a4a22aa93bc34924ed44ce1a49132a2bb17ac8ae47bd80d21ef2ab2c4fd272d51ce18b9472a12f050484b54378b2e50daa09c51f2826150aaa3c4a52a8d558e143848b050955861918766aabf13f427f893caabb0bd415c5473a8e605229cec59927392f7628f85210a362f725ffc0b117fd44ee03c913a9fe3443c6de83071fe14fc605893f0aa9f033406580d11cb9395e06c80d71cad551e03d83b0a957005c00680aaa90f174c2be5463869e2222a22c3330ee94a8695088b49bfb37f42a25413a56621529efc54320c612529e2c51f25954ee617f82f5050d4dce0c19372a6c7145c3ba446386624d8a07dc46301f53bb612a8eeca62b04fc98a539d809a0e4a9c1c37f0aee15b439184aaa6e7061c1074bef86624f749ff8beea6df183402c4edb83f607e476d536b8b2e166c14353258b320e4a987c4fd09f632d293ad05f0ecd49b619993250ee9382628f8e08a4a7094c1858255288947fe19893ff05120a1c0c193dc9fdf145420c4f1b821e332267bc18319ed2596121823d12c903ee12980fa9e1b1b541434eed8d8244ba23fc47f24e9343e197936e973713f427f84fb173533de0c281d899931484987815684eb09d49b54c9b8eb609448ff4c7b8a36) (q (ReplayFast.packedGroup 6 0x154c264406780ba27840d581d300ce0ed41e483c7078204dc66c819d05ba065416c887b1bda459c63f487b80ba34d48db916710f534d61bc805d1a9608640c184070812459c60989f701a634f2609c75f09e60c4427484e11c8e38543448bc118261cbc7244cd9a36e459c43d89ef1bda31fe4fb8df893df207c029487b9c56382c92c8d6a903f0c3c17e89ee826f1d743ac827d0e9a31fa033c9e1035604dc0338e070066207a033c9e1026e336443d805d13c204dc069886d22ce46dc6a582191bf2358469d808d1a6a45846cb807300ce467c6f64d359bf21d7c3ad90d11bfd3366ad885b30bba09046a5481f8b0a1d743ac827d0b4a1b7c63f846d0e5a0e1482895a4826f01748b3881f026e03647154137903e278483b81ab0eba1d642e480d319b204dc64c8d2118b635dc6a78d411a6a351a6bbc75d0eb2389c7208d358cfa484463f4c5b84fa390460bc4151a8d04de4f081ab0b6601748e591b7103e41dc2e48c5b1a96086466c916101a60a443ad886d220e448424786ef0df2199409b82dd032a0b6460b8237198504de0d581d31b0204dc6bb8d349b0334dc6bbcd4f0d21336606c8e2e98b741dc2e580d91c15207e02e916713c246dc83b8d4b0432034c6bb85cb0b92316c6b38e191a7a4584046881f1b31316e83b89e10b6601748b38c5b10da034c6bb85c9220e472c6a5821903560c3c17e875b2242199434083df0812352410986ef0df2014c16e8cd89aef10246a24c5b80ba459c83b89e10356074c64c8c5b0b9235da62dcc9900ba459c83b8d770b96316a6bbc4071c7d326633c923698b741dc6a582190eb61754332866b0d0248dc72249f78ebe0c3c182875b0b964964116866893df1024203821293c306ac0e98e3c8357018c0d581e08bff1d743ad87210e46123c1488d58842f430c8e241ab9aa6379c03182fd060a0c2c2ff85eb0b8617b42e082b703560db410b488b8dd6395210bcb3b161a0b1c58f41ab86160c1415b81830b3632640d5849f13c236fc70c8217091e222c62d49e1877e0c3c17e830b1c6645f4241840708120a2410980528bff060c2cd8c991aa6379c3af875d20ee15f471083050616381c1dd8d77056e39544f785ff13c20a546e949ef86160c1415b875b1ba60a544fb89ef0dd635626bbc7451c0e0eec3ae875b0e421c8c24782911ba635668b291209aa7018c6984d2d894e1c8264cc75f0eba0deca134c5b8906385a613c7590e5a1cbc6f084831845221661c863f186921ee02e86ff90e61ebc254c3c7239d0f5e251872a87470f041e38dec84cb1cac6ff4217861e0c14117875b1b7e385414a821d184e30843758c28835738840d4ce07077634c2031c1c703a2018c0d483d709520ed402282fd06160af444285a720ee127c8b18485051206940d58dd71b7e354c6cc41ab857a221424291632b7e0c2c18282b5061e0bf43ad83bd042e06ac3968725091e09946ee8dd90c1a0e8a132c7351b9e362c8a68da28357172437f95bf04ca199c43681aa84cb0bf41858289193221ec6c08dcf04ca2c1237fc30b0b9256fc18282b50e1e1bfc436866718b632666db8ddf26ea459a62dcdd310f701a443d91671b41221671083b91c0d1ef624386d68dff1d743ad87250e561cb42e481ab8356176a254c3d70352018c1da81d1038e13a42778d2d2b7e12ac3de84a9110a38841da83b91b2e36ec6ea91ad0526124439985530fca453426088511b0a1bfc24386931bf5221670c83b91bfd1ef627484ef0956127c8b1846d090a1ef46f18dd11b4a36343fe8e4c8f7b0bf418582892b7e0c1415a88851b6e364c6eb8d831bc2037439787bc910b56fc4428d911b7e36046e782970922099462d48858e660a5464c8da31afa36642c182650d2622148bf4c998e6646b43f28851193212446a9ce170ffa361a64cc2950eb2453464c8c5b0dfe1aa46c54d2d80e2018c1da921a9a4b379c65ec7331ca9304e0d58c1318a208dc65e43d787ae018a254c4a9077a0f0c6f644a99c160ee46f843d7876a42921d1c4090425085e2c085832b6238b42038e40835719d472541a983aa38f2033c75f0eb648aa031c1d500c6019c0d48e0e80cf018c0ea911b0cce07446ed81c71b8e019c6cf91070eb601a42df919b22fe44848b3875704320a446bb848f22da38da0d4c06303aa446c33381d11bb6071c6e380671b3e1d743ad81ab1ade086c0308757035244a42d58291095238e20d5c1d5038e0744031911b0cce376c6e380671b3e0ecc88040678ebe1d6c032922d0526459c2d581a91a4a38da031d11b220e199c0e881c7060a0c2c03182b500ce46dc2d982171b26354c1d18da5052a45fc0d58d99043a0f6c92c8da087471d6c15e8d9900d2466c89091670432123c8b68da0842f16cc3af875b00ca48b48b081ad22ce377c6f1821921a1019e0e3830b060a074403182b52236441c022875d0eb6364410b95bf1b7e019c43e83a307423744247872b0b9246f46e68d59084a01ac6e183e90111085e022807107b60222031c1c703a2085c437881700c616ac2d983d72b7d018e88d86670eba1d6c0318d2d236e06b48e58219052235dc85885cf095312a439550b1a20e199c8b391cb052206b410c91b709e61d7427484e10eb613bc8af872b0b92403c858515f891e0e8c8078d669aef0a440e88d77201e35726bbd11b0cce) (ReplayFast.packedGroup 6 0x4a4c21084db2752009c00e8917118e248c1b192f702c900e601c80af120d03b62a9854b0a9e38c47199014815f207c476409b816633a201ccc130a0a26942a68c1311da0dbc1bc885510ae41ac3e08ffd13de508c6de900126fe03ac04c80390d4a183440a881d19a6107445d8453149e28cc94e860f013614744be8551015e1aa493289ca815f163c35b878f01da18f4057839f08691546527929d0aa209245004bc1982630922a6cc1306f215347d549a5978215122a8c547064a215c7fe928312fa293cacb8241134915361bc8c130a9a241c47683e90a8e3a6442b87c101a636f22a6cc250aa21532612c3791f55207e228881e9827309421c8ffd26fe0de43e08c131b79309642b8c250a0a241c5e08542984f0d0c1b34c258872207e283881e982f215c3e08ffd1b7a4dfc609c0992a112f0628e88f496ff110c4a749f78886286a4f7c7c11ffa508c237900093c31a9407593ec935f1d6c298901490f70de41bf87c11ffa508c80080eb0d4a123240fc37d06f24ca420d87d78c1a02649fe454d86f2380c703854d20291d2e3a586d88f6311bc1c346ff8b1a1f5a2d3c05b0b4d1a9e2c385dc8b4f00c404145a58646184c27e87688073162c01c42cb8e6a0b2a1c2c03f0709168628495ae8aab0c9480e937e8953109c2128d728847392c2128e2087af10a46b343a3a11a27da1c1c75f0b821d6c32f4311869a13f4704403980720e0a141c75d0eb61744153872284fb38f43978e508417082c321864d19ad082e6678641199506ae1d18d230772347a033d1191a4e0f0470540638c0619b430a402f8eba1d6c2e783d6805b019c0d583b5211a06ac01680670392018c6918e0f07920f1c705802f1bd906ae0168e2104fa06ac6a98067038a072418584ef03060dec2e9807d04ca16842d28199033e0674188820b01a603346a184a91add082e1bd828301a603342aa8423041637622aac30b09de351c6ba84a9a28202340a6920288471cd42aa886f10e6205c3d79197074235f48558d368743016c254431187420c44141c66b0ebe1d6c14143a181a603346a191a31add0c4606980cd07420c4469c91a31ab90e866a391a31ae90c46019873527461552105c20b23924d3c6ef42838cf219d432f8e3e84fb09f46a9802d00ce060c6f6807d04ca06640cf837b061613bc06980cd1a7635848a0808d029a00a48d380e884fb06ac6a9802d00ce060c2d382651c16034c2048d3c84cb1d7c3ae837b290d06ae06c8d52805b018c0168d30805f019c0e282fd06160f7c24f8483090a0a244f7402d805a019c0e48e3c805b019c3af875d0b620f040d583790b4e41dc88e85d104ca00b465e916f1b9100b603381ab20ee17440de81bb036e0f042d8886d220e4d6424788730f5e036402f8083005a00bc14180cd04f90a0e1418d4910fa34da141c28310fa102471742838812367213eca050266030406f8d5084cb019c0d590770ba21d7c3ae85a706f244741e085b100be07146ef8de30cea309c2aa886d220e0e842128dd90812034c69c41ab80ce07140d58de6841700cc9d141ab84ca06ac72885850066017c3ae87590b4a12a486787ad0e5a205c36b846d0b0106ae1328dfb078216c402f820b03564d62105c82510461ec4439808301a6421c0178d3b1bea36141418d4e8357123c1328dfb00ce0f042d8805f0356365c13e8dff0e66034c69d820b10e61ebc041802f1b0a0a0c211420b8ebe1d6484385551bea19ac105427d8eba1d6c2e882b30e5506ae247875d0eb621f46ff8741035509961e085b100ce07143ae875b04fa37548f7886d220e4d6424780d31a7603346b08075225a02340ae80c11b2e06cc0db887d04c909f603381c50782017c37f85b123de379a0d5c5d10e41019e0338dd2826f1d743ad8747026d019e03180671a6104de2e784a30e41019e4f081ab00ce1f8c40b813704fa2784033866710da0c441e081371932034c2d9875f0eb256c42ee866b0d4e34846a3820b1c811a9e4f080670cce21b418883c10b66177433591470e5a01740d58137211e32643f380d310464484247875b0d4e207c39285c9059e3d946a78d44903f1d7c3ac8fe11a92082e10594ca8d4f1d7c3ad865f0bfe392209bc1ab13c2019c3f3866710da0c441e081371046448424780d319322784353881f0e5a27840d5875b059e316c39285830e5e47b4ada481f93de207c8f685831a8e353c720481f9c4e353c6a046a793c206ac8a385550b0619f462d89ef1c5909f63ae875904fa169436f846d1c0e16062c283c723250c46033866710da1f8c4f085b30356074c16082fd09c2060c09b887b06f2169c83b858118fe27bc1ef881f080e102416782dd04f60b640a783110cf2176c35389f70b92385c3978e188d4f19e42d9817d061e0c143ac875b045e1a24609821d0c0626bc62a8b7f18a6309440d86ed0d4e4b82188c75f061e13cc18884e9060a13847208e1113ee2f041178e3f0d123f8433a821d0e5e31422c0c5810b0639040698c1698ff31fc1e4925e98ff1d7c279831109d213847058e2d1782172c7178e2b0e5e19d42ed487b835604dc033866710da1f8c40b89e12b6221ec63f83c9078e37c263fc5b30bba31fc33e8df090f706ac09b80670cce21b43f1881713c216cc43d83b507a637b463fc033273521eead88e07078e464c2ef846d0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x241a60bc249182d371e49c80391b3629e26e1c37b06f23eac7dd83b91f953366986930a89030df41bc837f090211fc66c4dbf876a1aa40d5c1ab2b650a96152893c927f2a1c01c893e9b77231ca31892294db00b418782fd041d26de53693e9136d36de1be83790a2a02a420d4da58ae615941be837929be106c20e8da38a2618da6d0c1f31b42243c12386b711993686473824903e6243a62ac32718a9367e0f98c99889a32624ecc93d2a0627626cec3471b330454a374d8b807224e2495c92b007226da49bc4ff09f624da6a8c44d0892288a4a0c37b06f2250475383b914730f0474849e58e8a49724a0c37b06f23e5c43d8fb28fe70df41bc86830cfe3fba0f9c94103e60d943f9494f86ca05ca4a0cd8b1a92362c09e81f30a2a35444a084fd12be29141a092289283362c09e85151aa21d6c6ba853518fe253c0f98c1103e6090c4a0494f83e6362c5228a41129e28e41a089e518f528ce1da84c893cb0c6442b88611ffa20446e0941d102656541b38a330d4a27144f282c1294d34f61b08d3c9b2f43841b34d939b3647626c8c13f1aa1363649d803914fd362eabc81f29b0f24cc01c8a449b0b0d8c11a4925864e0b6ca3344d189a2249242dc7a310b615026c1d28b10ad27be1a588d283e707cc47347f38a7a05d4013801d004614e4711836325ee54920f9c53d0aca007400a802303e60ca41958327034a1fcc4f780c11b0a360ca1781709b0b17f40b8925d228635a26c1c53d0fe643c42634d7d87763c0a4f7c2d30cb206cc70947f383e60c9c00a85650652069417c83570ada1fcc16f85fb2942322432c89ef04651fce00e856d0fe6196484581f3064e15941948015034a0dac00e801503b607642fe808883e70d5c3ad853d004e15dcaa29467293e556c9b283130fe6196429e8573003a008c06081f318fe35f23f9c35721ba1e1c29a87f29b031474290894e9afb05c492e8d69094e1fca6bbc443148135d609e8515202935ce22189329adf143424649fd888627f2268c03912bd0bce166948e83cb059c1a9813d004e15dc1b682d92ab60c4c0f2890f089a146446382f311be530447a42f382763fe43e888550a8a233446f88d909a20d1c127831b05e53586469957d1b36241c0b3890f13aa14646b089410696113405893169ac355f411d890e9abb556c1894d53a7f60db24d1c159270a02c44d14d518eb651e26a4c62925ad351e28186af2021314e2898c529a8b540c958847498ff0df41bc862d18fd350e16486ad0632204c94788a905d24d126a0c50f0c564ba269ec659046534ee31592429a73401c99e4a678686299a69bc339029d34d6166920a93970c9c4e54d278a264932691c3330511347e1bc837f0da63366287848c99af4d240ef4a67862a546ca9049dd849e0b1437792b693ab1d6409e85172029274680d81469397094416682888bf317e434849c3888629120d8c1b1202a0bec3b88815827a192646082a580722472133ca59007224da0d8c3791c0e00b417e87590eb60c2c2b68027002a15dc0d8846d08de363c083810b050e099c16e87210986395415286ab150e1bac53642a58eb615dc2b687211caa0dec7108027003a299c2488da702d204ba133c1b108da009c00a83791c0e11bc6c7810b19ae123c17e802d061606c42368027002a0de4703846f1b1e042c143837b1c42099c1da82a51caa16ec324882122424d646e981cb1a6119261bc8e07005a36d440b91a0854b1d6c2b68577059e1c8a133c75919b228ac3558a2683630de4703858f0362099c152836f876a3362152c3791c0e00b46da803f06dd06c64e583791c0e00b46da803f0b1e0bf4185837f091a06c412f828702020a941da836fa4460e12152c759184a0dec71083791c0e0ee40d481d71c7906c60d882a5095e33644e142a58eb627744ea856d0aee1c8444589d0836300b46da817b06f2381c2c7837b1c421d6c2b9856d06de009c00e857704c6379c68f83b5095e0e143908815215a395433391070b761a4c43e884f1b4e04cc15282911ba601a40d89123043219243348e4a9a3f1d6466c8a2b0d5a289a4e5c9cb097a23b466cc37b1c420de400e8015011206a266bc02d05fa0c2c66b49cb805a0bf418582671396335e16e828684cf00b46da8027002a097c133810b1b1d32f61be837f1c9e394427b4c99888628f263fc5150152108262dc8571ffa466262ac2db06d9314e1be837925fd2806284875906fa0dfc5004c51827a142c4d74c25945600e44984a01827e280260bc0391425304e1a991168b1b1634ad64bc183f6346a500c53309ed27be00e8023233926965ef88a692fb474423948fb8a6a13da45dc5a51251207e28393289033180c40c4039807202bc40ec81d06f60df41bf80ed0a96153c1db8e1d1c4213da40ec3790a96153c7038e03202902be01c837b103a02bc1e283b71d4a0ed435440af815e207c483487b878e517a40fc379182e151a40ec0af17811e561db8ea48c7b0f141df8f9e815f241c21c80af0c791ade19495448d53007400a80888c7b23ec286887b10ae151a307c17f03021e522a8c34b2b3d02be47a8439120e151c42b8ffd064a4a0ca9c8145015e236448b854d82ee0e7e19395a8815f234c21c89070a8e215c3e08ffd10aa4dfc3068dbd01320c949418ff31ff215ec2b9856d0aca0df42bb837921de) (ReplayFast.packedGroup 6 0x748d7448186fa0de420d84810839134642b8ffd09a224722c5c51f0fe513463b4937f064624a2254c4a907ae241c22486a906f60de44a444a987ae241c0f9957d06fa0de44b98a2f1456147c27e8323007224c47f7860d0ed2229c40484fd13ee1512133c34d0c9a02d494441ab84ce12a434284a904ce1d642b9856506f600741bc802309a218dc22980bf0d52059c0d58c2489a3099c1bd83790b6e36fc01680af06f213446fc8dab1be619b40fd898708a625ca268c02d015e0dec2c5893d1c2a36b433685ad09a1162e2c5802d1c6e36bc33891a103f6206249ec01d0b62162c33c84d1246200b4019803d1a32483c6bf45b7805a02bc1bd83791c2238fc6d88df51c6a19d42db803f0b260ee49184685861e0bf427483050eb60f5c057837b07ce0db43a784c7293e073490a938289530dec3428d67095238441bd802d1b5a359c0578e15061e0c1411981fb043e259a342cd7b09d2099c21c84e10eb21d6c1eb89070d0a292452289770a3e13f429f88571ffa558435281b08d0b02bc2158e4a89530dec0578267061e0c143ac85730aca0de431b868508a608cc35481ab143602d44d0426789c21d643ad83d7120e02bc1bd837d06f2106430682671c56382c2548d6b0856292452289770a3e13f4191939689530de4270837d0836007401184a884cf13841bc837d08360074011893d04ce12a64b894de84cf02bc2548266927b1d64270837906fa1064306875b07ae241c5248a4512ee147c496c4fd064620563cf876887af153c2a583d68ecb0ef41e48e8e87af0f5c8b4860d0eb224b21ebc553015e05ac0b6801d0046152c05f8815202a361c13384a91c5610ac6b54267815e0dec70a83d71c1502be0578907127a05b41338765015e241c49e850b027a280480a89f30ec215941bd857706f206c47038e211c660edc4a589f884cf1d940578907127a142c09e8a01202a099c22b89fd13f11d960578907127a05a43b28a0113e61d840578907127a142c62885650aee207451781b1129712e425f86d68ecb0d0c4f98a01015e241c49e850b0c72154c40e81b10d4a1d9444e8ff312aa4b9c259894a8ecb0c643b2860d103d2806057854b120d27f6133837b003a00541bc8683011206aa4f9c91d015e241c49e89df8a9627524ecc81d120d06c60d88cbc938700b41064955a5ce1dfc2928954936f28040b749af8a9640524c9c22704dd263616f949a8f7b1ef4142497182ce02fa4a4cfab1f760eec757490183e6248a3f9c51d14911a061938d348af70dec1bf88df120214dc09484aa884307ec762436f8a3e1de2181c34911110a9619694f2815f02bc13381f30cd615cc2b6837b06f224f43f982a51f563eec7e58dc30b6216142688f6b246200cc75781c70cd23dec10c8302854b24f428a826718fe02bc1be837908a61a0421082670d024b5c2b6857303e619a431c82a502ce36ec27e891c854b099c34092d703e618e44b882a51326090c50b42a5854a13f409e853d0af6009c00a837906fe147c444854506860d3c1a4885510ae25244fc89df1fe63ff43bc876706de0534a7186e30d4a34cc24691d5098525c64c68243142524f61338d930c9124ce74c89331d4913462c2803f246102be133837d06f210e462980af1fde134245dd03924d513464e180391ae502be05782670c5a183421c8c5303e622ec4e184d1115e3ff427e87690646110c4bb44d18c724b9c5bf40af8872099c629860d0c5a02bc6b9816709a2270c27e82a50ed1134613380af1ae6059c0f9889d1fe6134445dc4431491134631c851f0efe0d0c4fe42a586320c8c4b840af84ce18b421c8c530a7a02bc13381f3150e263428f906084cf0a9448394691b3e099a152c267087251a4283881f26de26ba133c93d09a251a400a802304ce314415280ab136d0a9628489d905f64192133c267054a05d2399c73311763f743988f9091771cbc39a8f948e673e4c7f187331fb50a9626894690eb614e44f989071aea151c42b8ffd1b22144c1528d8b007222ea4f9d4690a0e364249ed46909a212046c88267127a31440ba493d89a215cc2b286370c1a51a449e890700b2276249ed46909a212046c88267240124ce1dc8eb0925b016480a44818ae615946d14267925a13444f9893328d21344496848104ce24de19683572979099ea6f89b7120e368449b82670a8e363442b87c11ffa24f401c86ab2ac224a24dbc54f0ae6159431b837d267124f64c6904d127924ee49c803914f1120649d94690eb626dc240850f26de4ba24f9c5531b4926de49684d10ae6159431b94df06fa0de4ac6493ba8d214e4298893382e224b6a34835709a21d6c2b9856d18a20cac4838d750cc64cbc0f244d189a224b419a946906ae15cc2b686630eb604f40f48313004e15dcaad836c89e313c43ea958e925b24b4268492f936e257a496d46918a205d4a34875b0a7235d22a0c5210a8113466cd84d1126615cc2b686631b9224f4a3483611b8e368427e851d127614fc42b8ffd102624b4124945d125d276628489ae89a3371c6cd85730ada198c0f4946906c21d6c60b83291b9a241c27f8039148a3fa442b87c109a2138c2868a5913b227cc61ecc3d06d927ce20b901689a300e427f8a451fd221547fc801d0046364405f84d1298237dc4f94dcd86fa0de428389af00b2154c9ec4dc981da)) (q (ReplayFast.packedGroup 6 0x15dc36f857b005a1d7417e87590eb60c2c39186490abe308c40cd13f090e0a1236fc02d1b6a1d6412f826304c239446c7874124d115ee71e8577057a38840168db50b0e15ec32491631c0e00fc1dc93770325192671e8577057a38842d88de7005a0bf41858e51050e1cd42c58c6f077a38ca2bdc0151c7a15dc15e8e210b6200b46f382fd06161cb43a0858b050e38cc33e83bd18da270485a86908aef38f40168db51bce0c141858e551a4a15ec3a891631c0e15dc32482b90dbe485c71085d32a8d1b7e0168db504be09846c78043090e44e2324d1631c0e00b46da830f0eba0bf43ac88191b1e010c243864904be1b7c085859d01be39141078da703f60a5c5634649805a19246da4819805a36d41308649a42e4234710457b805a076c00a8e3d1caa16bc69282fd060a0db46f3875d211a38842c58e330af619f41de8c3719aa329411b86910d1e2fe431393568b1700b46da85870b16429c43785db2b4e19e470384071c89162e0168db521f60f746c7457b802a38f40168de705fa0c141b6875d061638cc33e83bd19aa3294348868f036631646ab82868aef00b40ed4565805a1d743ad94350e8a511a215c043220906be2af8720818f00b46da85870eba1d6c15e8e2100d21eac72585c90bfe1cb40d780c7052244446d3442399a231ac638437d88863f9a1bdc0150426083c046908286f30c1c17c828483633d847b541ab80224542076c44d199502fe0758fe4815f4a4c7fa90ee80730c5caca40238dd64b2a00ac0af06f602fc4838015027a142c40e80ed0046286c2a584232029008e05f8907002a04f428589df097212fc2b285770dae26bc27481b0803b1aac28088aa802b02fc48380ed017e241c00e8039136e10e400a837d06f2008c6c3844520de207c055862d127500e605f8907035610ac498803914564a8c8ec442b817e27620d5c1ab144610fc51e41ab888a112c50d40bf803a239c32488c1017e2404124890e817f06acabf80bf0856568c2a38a59087211346298a4e8857147c42a8ff91fe64b2c937857b118e026c47a40bf835655fc48e81ab0e5a10ac05f88190a8e10e4221858a90330d0c057885510c23fcc408926f06ce090c11e831512d6265ca9f89bc8b17271418a957518a632620d5c01d11ce162c40c8a830356256c1a09229148120666d089228b17162c12188cc8b17245c124823d103223b42c588d3015e54fc1a1885710c23ff4408891d11be13f418c941d0ed20d9c352860d0586372c46c48ed8c92230240cc649015e206464e8938903351dc487458b8b16151a354c4ff204643840f946498a7a00748424573889a151a215c1011a3d0f5e2158fd086ff14c43c241f3862e309a0d5c0af21e902fe00e88e7122e0b2446c402786ba1e2a00ec3d7120e02fc01381ab003a36846cd8a7f09fa15ca00ec0bf035602bc00e80230d5102fe0578819004e06ac0b381f31b3636341bf80be83e707cc6e381aa817f0f5c483844d2abe24fc2db892a804f009c324816707ae241c27e84f9027a07cc0d580af003a008c64c80bf226a23b43ad90150a6a151c42a8ff91ac224ba476c0af0356008c00e802702ce1aa605f913511d9192601381670ae5162e21c8db68ae707cc0d583d7120e02bc00e8023193202fc6c091350ae6255c12089448ae7151442a8ff913de268a013c6a9004e23d432483d7120e15cc1eb89070b1607cc64c854510aa3fcc81889228d5302bc35488198a724372013c0af0dc612a4013881911db07cc47641e586a20792476c90f1246231ca2188d290331b8c057936912461bb42bd47f3859a42ea3ccc51f23c515ee05786e326d2248c375857a8c9307cc48740278d5204fc0d581e9015e0d4c194953f0c92009c3ac83128d530f5c0b84685889a16de1a695a0804f009c2bb825d0c6a37aa2b6c35720b512061a9904686ff531c0d541f3aafa192463f81ab87ae241c0d588cd11824c7447a41e5859a1ffa0d5c1ab0a2e4ba4240840f035600540f280270656145c0a7810b07ae45146b0827f28d506ae0f981e50656120401380150a2a06ac207814f021656a42db41ab835602bc34481ab0bf607ce1eb89070356079424084391466151c42b8ffd08a625cc5158a272946287a0d5c48107ae241c0d58d750a3210e434241e586fe07cc0f2437f83e604f40d58511202a1464240843907ae1a1448341f382ce120421c83d7120e07ccabe88cd0a8e215c7fe837f150e257c2b68a4486ff14441be837906fe13f419195610ed21a94306934d09191a16466890f2b3624722dbc8cd0472234a0f2c9d5065a06ac1eb890703ca35822b9c4ff118114eea5b885689a341d440944a986ae1e1a240c8cd07ae241c1be83790952106c20e848109f21454289860d03e6162c26885428953091c254890f0a7602bc9d5453b848e243cabe837d06f2005401180ab1fde18341eb89070a7629fc6bb84fd06461e642a3453b8952091c48783d7120e07ccabe837d06f2005401180ab1fde18340d58d750a7614642b2801d0aee008c29b80bf095e15cc36b8a5d150e29244b186ab088602cc78845738ae624b452245738886151c42a88571ff23ff404d895f09fa0c8c3b4456d869e48a229dc1670a750796a4f81e4895323b42db84a907ae241c2b9856d0aca0df41bc8da51aa214541958fef26aa25022dbc4a90902) (q (ReplayFast.packedGroup 6 0x199c8838d4b26b246e424780b5231635ea041c0371c420f040168db5006216c42c3875b010604dc37780c726b244240c841379ab21bac64640c783ea175c13e872d078200b46da80310b62161c1b9817b0eb21bbc37493591042208c853881b10e6064c30886a704be3914335907c81071d643ad8cdb0dda322a03ec02d1b6a1d7c3ae87590b3a535c36b81f508da120c7ff8e0680c700dc7108015078216c40168db50b0e175c3ae8063228e1a9c13e86750cf2392c6ab8e4480c700b46da80d31a9a00c443790a710d607ec06c8e45081e38ca02dce55005e016c0e580371c42374c036802f005a36d4031807d03be381a03ec06d005a36d42c385d722c6394413e8d210fc221bc06f90a70256363a031c0371c420ee40638e0680b7395401b8e21005a36d418782fd09d20c1418584ef1b4e12ac248805b1ba60afc43f829b07720ef47038e33080e083c72281fb17d9016e0e5802e806f005403e8e55005e1d7c3ae8305061600dc02d8e3d0b8a45542cc8da7039a15f46e982bf0536236a02dc03700fa3954017802d1b6a175c2c385af00b6020c6c7812b214e21bc0318e33079234c48b1827d0cfa176a031c02f006e00b46da85870106363c09587d910ea0e8c72584091a9a00b46da8587080e39140ff8062810700dc6b2855f0106353414780cb1af5020e01b805b081238cc1e48d3100e246ba02dc02d1b6a161c01b807d1caa00bc27984e100b6020c6d381370256363c6b284850b3e107c8bb91af029a34c4084803124a904de3ea90a70cce21bc8b08d211ba639440c285a304c904ae0168db500761d743ac81931a3a097c728874d0545020e01b807d1caa00bc0168db52a8e12942af91c71aca39446c78d21215e347202dc43900fa39542d7802d1b6a06f469883ad1b4e016c2a980310eb21d6c0418b3d167e2cdc3d687af0a3e429c439886b2b361a9a01bc07d1caa381c01b812b1a62086c09b8e3d04460eb46d34223874216bc0168db50b2600fc3ac87ad0f5e205c8538873070a064c69085df08da097c728872d0db5086e0958d3101b238ca095c037025606f471e41dfa6f246bc6a641bd80e200b46da91df235e392c9128d4c806f381c03e8e55005a36d41878305037a38f41e38d3100e2477c8d78d4d23ca174c6e9822f006e1f5406586671af64584061815d1b4d06f6703812b1a620f14719813787aa5152095c1d7005d031e023910480fb04dc017c02f018e00b40f1402f805e01f472a87450aed01f600a8de7005a36d40638d3100621d7c18584ef00fa1d2472892410faa199c8ca8dd3030a457203ec0151bce162c017807d018e00b43af875d05fa0c2c324828718de317c4e98295052e374c6d385c72a8e15f47108599035101f66f3872d00fa15dc72a87310c92394203ec72d1bce00b43ae82fd0eb21d6c1858e3d0e6a34947288723296a157c40c402f818e34c40178e3d00fa06140958e2104ca00b46da8de700620a441658e510b46381c1e3859d1c8a174caa38da700b61bfa017c07d025638842e9802f060a0c2c8649547057104ae00a807d030a031c6f3802d1b6a1d7c187875d05fa0c2c0958e3d0b8e15f42cb85990b2a4dac72881a91c8a083c13181fb17d104ae6f3802d1b6a031c6988031060a0c2c1e085870256369c15c85a70f5a429c36f8192825700b46da80c71a6201f41598d251aa901f61488de7005a36d40638d3100620c143ad830b1ba60adc15a88771c4245fc3f190a72482394436f84a7032617842c38e3c805f379c0168db5018e34c401883050eb60c2c017829100fa06f46e982b5025601ec710917f0fc6429c9208e510bc21b7ca768e3c837b06e4017407d860a0c2c15b8079057100be6f380c71a621d7c3ae84e909de00bc03e80791c42369c0ef8e5509560a5c2488c87037a06a41e08d5b0b3238f20efc07d1c4234c40168db50ebe1d743ad85d11ab61c8c2fa872d1aaa38f2017c1df1caa086c0178e208437077c72a8dd31bce1d7c3ad85bf04361f9c8cd922d0432369c0398d7b04464344725421b9ba616fc0ef8e551bce00b46da80c71a6200c43ae875b215a086c72892410faa199c8cd922d1b4e01cc2538d7b0e56088c2e48e4a84371d643ad8741296a45e42bb846d1c0e160471e41df9ba6015c6f3802d1b6a031c69880310ebe1d6c89487e30fce429c41192411ca20af4039807b1af6388410d879d23d2392c71981df0d064d8215ecde7005a36d40638d310062374c02b91290fc6429c9208e510fce1ebc6d385a70436388403b9454843745e40d440c79bce0c3c2748305061613bc063806b00de01c40368d7b045a374c7108da7056a086c14985651caa12ac2488c20818f379c182830b018e162c15e87bd0e8a073c15b47bd9bce031c2c582bd039e1d74182875b06160adc15a85c31a591926016875d05fa1d6418586488b1700b46da875d0eb2097c1318e510e92341a15ec0c7005a0bf43ae875906160af42c586498b2e1ef4683458b8aee39546f3802d05fa0c2c7288287039e374c2bdc731052a317a2bbc75d0eb6511a15ec0c7005a379c17e830b0e920a1c00a87451caa1d7c18584ef039e45744dc8dd2818f00540168de70eba0bf43ad830b1c7a15dc15e8e210b621b7c2bd86490e5a1d042c582871c6619f41de80c718da27046e994750d22527439546499bce) (ReplayFast.packedGroup 6 0x3ac3f644218842256a010c313027a00849b844218656258c010818303fa1082010c013004202aa4adc1870312256c189496792ce29f44eb86af14a9259e4b389c70d56274a4b5c3c32461259e35686b314a1258e02c902f12c606140c1836b03b1258e4af836b2a65257e009801b07d602224adc0130036008409e80ab26e1255e0c3818906524dcc9b7831292ab18d419b937292970d54196902e9283250446a4137826e22648b0494181e622f249fc3290c5a4dca49dc185003600940c4812f295204ca478c243049226121d8c93b0582252c1d88319128224fc99e893f068223c24a0c3b1129624ec18c82c10306090c46482d71282236a1d8c3b11231252e49d82df11c5251616189418912540249ecffd0f820c7c49e493f918605a445e48f190163fe49c288f0927b1e6c804493b830a004c00d8183295e54ca49cc01b0042388c06049318a4a4b2c24488ae925f093c96a492d830a06241ad81290e260afa1d8c4bf0026006c044892d0ade12d41d884bb0ace0e4c012810b0aa62354474892f01e622f425f8013003602242b7818503060ce48a2940b0e9a335a497c92f12623ca41e28f2292630eec1df8f24925f39bc73683b71ce124b625d88f692570ce40b6940b11c624a6124890a9247004c010891d9b3602aa48bc013004a06240c18287050a1b34083490f827a1d6419c902e856b15bc0c2857903120ad415d835d0e41241e27e8c7a9203262447ac9690d5a262a476c91311aa1ab448c48e78a623222305c5210a5a14ac67544e785ea0ad226fc61709be1e2c26d84e720ca0be430544df85ea0c0483284df0c15237e27090cc8f5f1c6c3d748d985865522469c6590f1923360d990ba918f553c72b8e6901a63af2460c44d08862d1a1d1c233074608b2455d59710ad222e42a837c910b08cca67857690fb045416286ef068e400a43bcffb02ad21ce31a933290df1d4c280880290db148c21f8397086921ae0f89572905b11242a348258136208e3e4837c821b04343c448218a361a9a40fc01f003217fa40ec71b0e2a06f240cd2ad1fd607ca40ad439002244123f3c52127e103fe19c851701fe4c4a3f0c51f09f61e7c8cc47d98a62564a3dec31713a207ca3d7c5350f091eb619987708f573fe4877479d8a6214243c4810d0f151dce94f90ee84131ab4164910c80bb140c0798d44806300c402e938d2395081610282090625138e3b884db09c61e2481783d48e6b0ef4227882d23711c3619b93670d86419430f81bc821b1724832860502191bfe38690a28dd301dc84d46e78c0a172c0de46dfab320b8cab246a789f6150a005c1592846002c6de46838bf61a3a330c45d0a36125231bc72719361c8200ac0152a2917fe00a91fe8bc3005468745df802a49b22e8c01527fd16c600a8bee8b4f005462545a3802a4f7208fc015023d162e00a92068b0f00549434581802a4d7a2bec01524e515de00a93c08acb0054902455d802a4f22278c0151ad913a600a941889c300549ae4407802a3d8a1eac0151ae10eb600a90b4874700549ab43a1802a355a1c2c015259d0b2e00a9238857b005493142a3802a4cb2141c015264d09f600a933484cb00548404263802a4572111c01521c5086e00a912a8417005488e41df802a43920e5c0150ee5043600a810c837b00542be4029802a00a20d4c3271aa5063e29a870b0f0904de2d7858322f504ae24290b8818f13f428f8e090a860b8c93a408389fa147c40a407d9022019e16194fe80c7019c7128d2b077e383a02fc6792b55016e2e682290cd100de1058885186500be01780371c42016c71e81cd1ba616fc01b8e2100d2017c02d8e3d005e00b46da875b03ae34c40d48031077e16648be8e330812363c6a681f900c61f5433381ad22ce086472586830cc9018e0168db50eba1d6468e818d1ca2097c3a5405f80b638f40178063002a00bc01b8e2100b638f402f874f0ebe1d743ad807d1c961704041857d145a123c3ae875b0e42222c51240838b8200b46da875f0b3216542f98e0709e2391203ec0150c72069c02d8e3d006e38843af830f0eba0c143ad822f043a307c4cf8c390c7e513c61a405f80b638f401b8e21005e017c725807d104a1fa40e692211ba501f68908063839a374a02fc05b1c7a00dc710802f0b821d7c3ad81cd03ae374c69885bf00d2448441287e9035a086406c86610d0638ca02dc0371c4216c40168db50b0e175c017830f0eba0bf43ac875b00b61d1c1418dd300be34c403183b9077a381c7199163080e3944722820f0cf207ec03e9035052245fc3f18667214e21b4095818f0bb6363c35686af090a301203ec02d1b6a39140fd830f05fa083c6e983051c9608bc344821d17cd018e017805b0e8e0a0c6e9802d1b6a161c01b8e210bfe17249ad8e4a80bf00bc02d87470506374c01b8e210b6200b46da858700620f042ff855f0b92392c3d58e3300be48cc9ac405f805a36d43af87591042208c853887310d61a9c0fa866b0cda18dc722405b806e38842d8802d1b6a395402d8d3100620f0402f8da710fa208441190a710e621ac12386a680bf00dc710805b1a620f040168db5006239542d885870bae0dcc0bd87590eb6018c6e9805f228e1a9c396827d010619ac148807d22fe356472287e30fd21bac37390a70aba336c308886a80bf0f0402f85b110da)))) (q (q (ReplayFast.packedGroup 6 0x4c2c66c8fcb078e3aba46dc6392565235627e837c91a71134acd48cfa4fa55c2466c19924852326196858a8c0b1a3c302869091874ccc30695648d3702ec05c8029023e1a6a45ec5fb008b078402281da9173095c975487b81ba1eda12cc70704b20ae243bc33926c5101620283f908ee13da40fc011001a04ca2aec2d10ab9081601682048fe70d1c4b940238a3e008a3d8c0f31a8d00f601e87b08e97165c3a547ab878621ea155c2ff05551dd633f915a8e7f0ca4a35472b86c2234a324c011103d17861a887f28b0f1d2432445798a261dd22bac5970e7d0da618083688adf18849a94567805a36d2203d245080d15761ac85868aab149493b43098612494a274c59514e509b6016826c88f30b4427443b18b2a50da13ac02d04e90dae1a8932e86d30c3c2ae42b58a6a434c435881c830714d40c142358a6a062619683570219061e12c86a2821b043486e4183903a1e22083c357046900960f48c4e8043365c2a140138f562152005c8c900160084194818703060834054832926e618340c38183041a026415a400b804a23240c38183020e4dcc1088fed066e0cd447188d5013208f400588bd030626cc4d481890a0a36f44cc87c7002622a440989b0820f0094464810711c50ad645e93fd1231041e3168106830b1d6465b4107919e08fc4854025919215d42b78185020e1204012875b127e197a083c8e311920d940c182b5066e34ec08342b5856a05141b2800b02ed0ad60c38183117a0cd4a15427f86c20c4a0c4c317128900961a98956804300843ac88f7066e0094817895726d9009615a88f7066e060c19d827f004a0da41a99285031109fe13f835f07620dac505823d13590ec647b83370c564dca15ac8f7066e249c01083b106ae0ad21d8c8f7066e249c13f436b849209044cd42b5921e05c213fc175004324ac01041899216247c46794331185044e13f82e08043008495188f68043248c010410792aa0daa010c187030600841b58337041900860c38183065a08340104025827e1d644a540138026002c4a7401391aa22f41ad892d285e004c01286e3123e0d0ca9b93c4804b06140c482b7058207cc48f4013901e202471488fc8017004c012800b095a041c08988e9096a12b44b385670af21b5c79b4113917a2464282800b095a12d415a82c10ace15e436b80250026041c2f083b11226306c35583410686443437181128763090c4bc42b58ace004c01285790306041c9ed417986b65162089c8c324ba247a00dd511254d002e1d888bd12321cac00589271226006c16488d5065e2324478929d1215006e48c83b1122622f4395800b062e24a4473801b119e1ab419f89748037239c4b289270a0a060c1978995067e51cc23c85548017009400d812f062e05e448988b911fa230c1a08527056a233499e8c1b10ee097c405880d0222044c7fc87c100150ad648982c1058e0ad446d48cd8a0a0c5c46688a911da1d9a466c31710224cf446145e18312060c8e043b186ca05bc39583b10a624b7400d8025127204cc6b443b18e560d8c2bc836507621d6c2b3856f031204fc2f0836a8fdb0b3c466472b8fda0ec439582c1122e0cbc47b4819850e2784142472b8fda0ec42b7857910321cac168893b0762245c197898e92770ec448b832f117a060c49d8243131524ee1a183170a0a24ea40cc7ed076222f440c832f12320ec448f834312fd20663f683b1103222f447e898f06860c5c1b3880b1fe6436c121896c931f090c4c7497f862e06240c1850512ea4ecc3de493b92ea4a943de4819830a0b4449d47ed917a1fb448985790ade1c840c28819058224ee49d82ba92633fd4a6e4819923e0d0c498881914d124c648f8343062e06240c18505126225d43de86a50d5a03ac4e6828d065e090c4bf4931868620623f6c8bd062e06240c187ed150a27d454089a1067a00e44ba880d0d4a1ab43e089db284603ac146832f254e263a3f6c3430fda07cc4058ff3133e4ab44f4928114691fb648982c103060b1c4f889e90dd624c43f649a193ea0b1c540499f94c6436c4f649978586262618c934b0ecd261e28086ab2219261618c82c91a72204a4c1d05f18f525de27e941c92eb52441b34927827e249a4b9c11528e125c667492d125cd25be371925c92d3144ca8e49639ffa4bb24afc4fd0a85256e22a869092830cc4ac148f791ee090c46449278eb60d8c81748f78042238a474c94111ed1fb63f69533004223a42fe836a9203426499548f58a2e34da3f6c7ed19ed23c64738237119d1fb6009801b076a02221b5c8f11416091c4b7402180420b6467b802112be0daa010c02106aa230c3f6802106ae247a3f6c021120200841a888f511b60cec46a875502761fb247ac185004214b4457833b0f960564056833b11ea1dfa0adc64d016e056a480c353119d23d610f821d1de51fb612794bb11911086334868c804300843f684210eb223b421085670af200843ac87ed0db239423f6c2df00420bf41b6442180420bf4a2d436b85b254ca010c18703120084196831300b218343c940218842061c00d818906d60082210c95b084224044c2898b0656249c282832712d2060c3f689890762260c49e88571fd225d23f6c98b064e159c2bc872d11ea1b643f64901aa660c9c4c585670af217ec36c89010fdb0c9c4b4832b124e060c9f68f931ede) (ReplayFast.packedGroup 6 0x62241fc37306ee146c9ef474da0ba21642a145098e9a1dc226cc37706ea48221e7c30506e20ddc1b983752412380470d83cd09810f2e1bb83731756418c410430593a605b445f8509060a140c09c883f13a60f2c1b8837706ea1d5426c88470f8e20c4a81847308e203ac35288ff11ae272c1e745098a12248241fc509079620fc296852714dd20fe28489d302d60f2c4a9852512c114264e9816d0a11209e41382ed13790f3e3aa8139107e1be446e4305860a23941e7816d124214260b58509118920fe1bb837313a114260e5891b079623fc3a9813b0fb21b8c1bb83730a4e22fc28289d0879f0c144728509079d20de0b389528a13274c41b891511f254c4284816b107e1414514895d069e27b241fc139118a1d541bb83750a5a200c4ea483793a620dc0b588c506e604e44218826906f0f2c47f48278eaa0ddc1b983750a4a1bac41f43cf82da22fa1e5c4ad0a120f2c50e83cf087e28c21e7c4ad0a120f2c50e84b514a6209c1e78a4c904f12b41e589d32afa05ac0b68951126a04ec4d9884914610f2e25a899f135e12d448a899f13ae246c41b882713a61424abe837106e623ac486844b0795275e28189d306e20ddc23886a50b42246a4cfc99f117d21be1b8837710dd267e0b689d2879717641e5484986ee0dcc1ba899f016614ac177884893a70c1447249a987ea06f2420d44d0c010c1628488eb11e621043968305087e275a182c8f3087e26a4256855313a614cc284837313b611dc7dd813f183a0eac84d85cb0b8a01dc3438165060a357a4edc3711f5526a64e9816910820ddc28389db1352502c314833313d21db24d4c72d1351276e479843f10821cb44ebc90d079f17641e749d393b623121e7c553079d26c60a2816e9353275c47c43cf86e20dcc7dd8fab079e3f2a4c7d0d9092921064c784551362245425d89ef1236142425d816911d612d409f88f911fe22fc280813910822484a9c82431352235c46588dd08f208f44684841896a23fc25d88f90a6614241b983750dfe497464489d311e6070c46e874711a210fc7bb80b510820a4c7c249ef82d20ddc31492d323f227a635288f911ae017445f49b191e626c421f89e893ab1f2c4ea49ed93be10fc52149db93b610fc47949db93b623ca4f4c9db11892666294837306ea26624e6c3ab252e27324eac9d51189277e4ae899f1485276e1a0899e93b30dc41bb91990d6644524ebc91512fe246a4eac09b11e5267e059899e92870cfc1a0894293a704d492e49d1925a493a4e6c65506fd27164e28914938f011c03880889373273c9268a649363142447549a98eaa0ddc1ba852524f6436a284c9b9136212fc25984b91352245428489c5868626f447f45098a120ddc48d892111f223141b1879d0666235c4e0c6af00b926f61bb83730a4a1baca5992ac937312e425f89b111f225fc48a49a9935205a445f49b7858e306a4d9c5050a06295a4d8c8e502d626a24d7c9150a0a0dc41bb927f135b1aac88a49a98a1223124d1c52906e60dd431f951693430ce43ce499f86e60dd4295909502b1266ea05833902dd2666a77863f2529265618c933c931f092448648499e7621224bfc37106ee1aac28091151b8124a647980c51219212e1bb83730fa7045424a88450fa64c0a045c6ef068e045404548439252210cab84509827612fc25984b911fe245447c85270fe62374284891b0f5b14043d645098a4e04ec1bb837312fe124c41e905d0a1222c428188bf0672212cab889209317502c486497f8dc61bac851892090df1aac280847090970d743ce47ad86e20ddc1ba87530d5649e4425450986ea0ddc437891b0a1220cc1b884710d4a1abc3d688d692f30c9c88f497392e602d40588bcc92e730fc0598bb280630a6c018496d829a4f2c0854967833217cc0f14965840609d24abc57702c925560a29058929f110c5a5408f88c604041288331059e5034142802d262a023c4a5811f01f5252e12882cf281a4b04014494583d20bdc12b820f205a012c014493f927e3ebc1dd8fbe927f0f1c1e08f9e927709446914267921e133c133438583d24ad469e8d89225a1c243818385042524e619494f0925b0dd41bb880292570d6497c4929899a132c3758492924f0c94ab24923858e0b1457b491f960a0b0c595491998ee31f467a86b31a210ec62f581951fda0ec46e281ed0d7606f248bc229011a4f9a489c4fd251a49ba2c9c03f0b25243e1a684430c9a2222485c62d20a504361ab832d0a26043247ec361208d23de226931a91932be454a80f31665002e00588c88d37002c34d410d801604320c4c00b031108d600582348307002c0c142b580160ad246fc00b11bd1b9e00586e6903b002c40e470d80161c323cec00b0f390dee005837a802b002c00a45df8016177a2d8c00b0b6123c600593948b47002c2d1411f8016047a2c5c00b0b151576005855c8b03002c2c0457d801615f22bbc00b0aed13c600584f088f3002c23c44e180161382203c00b080d0f5600583d4875b002c1d6438580160e12165c00b05950af600582bc8547002c151428380160a0a13ec00b04f90996005826484c7002c13142238016088a0efc00b03bd072e00581ca837b002c0de4029801600a22c9cd3f0b26488a476c06523010ac6158877090f700ec43d400b91ee07d400548e989fa147421d84d091c7)) (q (ReplayFast.packedGroup 6 0x218440888d704420a42245c54701d6215c41988f908e70dc41bb84fb08e510de028848b107221da172c0070dce10dc1728a0d089a151c42a906b134627ea172c437117e23d428b87590dce001c09e830502ea14dc172845f09ee100c96b42e5a27a23d428b87590a3e1d5409e837106ee0dd417285432412215c41984d910ee1a942388849149913661b88373082a100c24c8de8886f352445f42e589f644f4121897a843f0dc41bb84fb12fa1a9a0dcc1bb0379063e22f85110da64e1c0808463082a123207fc41510ed001e1828905000e24540dc84fb11f20b9422f88bf037213e40038117031e246c10f83390eb204f407f8579124214d427b83f707ea207437d842f8a6a117c1b182a326d20594216c4ab095e496210fc23502ce2584abe88eb043e291a0dcc117117e001c0c7891b05ca22fc28b81b9046a059c4b0854105de48a452341b991ca0b9445f842d124206e401085210a3a503c4a641b985820b1c46e871f06ba06e43f687ff118a250c78d442d8802008428e8a4700421474290894d281e22fa200c2c911ad0b9608b88fe843f02cc26c842e831f23fc49086e7043e1b9c0c7842d118a13f41728813114e20240b388d513f50b9621b81670ea613f429a875b027a0ddc1ba89bf13fe117c080846313f614741be920910ae0b947fe93e3080110de437883511464a0c17287ad0a3a059c4fd442d941e059c4ac418f831e24520dcc3630e3e50920c7c6e7031e06e416082c711ba1c7c1ae842d0ffe235a216c129118906e64bf89990a3a06e440788090a8e11241e7ca31095e28620dcc3190a6a56541b3833b0f121c7c4f1418f89fa156c2ac85570d5a0824164881313121c0412488a3114e21443d0880910e21cf42a384490bb9001e45f8117060a001c49083cf085a063c52f8107140d063e3a984fd031e280c2a08836831f13f43a9837706e60dd429a870b020e06e45068c89031e49744fd899d0c72251c28e80b70276495c21b41b9820e13f43a9837706ea06e428489468373041c38584fd26d218e40dc89fa885b29ac0838a10879f0c142f18a7114d61c2c3988a77089a15cc42a906b079e25749b48639085a290a1e7c30514e205441e747318e1614d41828a7106e60dd4644818f24ba290c4da89430c72257428e80b7086e424c0ac46e7860a24120dcc51d088206e22f1c6e7043e1cc44a982490bc629823a6c51d146d1cc6385925d06ca1bee18281748dcf0c1452f853501de322411e89aa8bc7388c11e89a6885b0dcc1ba851d085915061bb83750a1304ec2909208852b119c09080f70bc5001e19c830506e20ddc96b914526a21a940038a7514b613ec6cd862908e2264453d883310ae091450a844d02ce15044b0400786720a540038d9b281626041228a60800f451496b833926a2145c9268759027a001c29a84151abe23d423390b8852b0ce49a883050df61d3414a84fb14be1b9c503429586724d4437d91450d4a0c141b8837708e220c48358295031e041c2848639140e14743984295a28a1a941bb837106724d4437d84711066215ca07830514be113414a474d8e9a3524530474d8672041ca058a0c8df7292c4ff86e78a6a0432284c10713f50a562a08952800f1ae42ce872d0ab60dc4003855906e61c2c0c786e707423e747b886fb0a12223c7c087e9052a472a398c37306ea110421646618946387a10fc521043d13664148546885f0dcc1ba851d085d0f3e1a082979486110c4ef421f82760dd41bb875309fa200c42b895e822f0c1448288bf022e13ec27e88f91236087c148d3091229087e1828905022e13ec47c84fd12360ce42bc837106e64b5c8a288690c3a1af446b81bd043e2314421892105221bbc46e88df0b96120c7cf4291860a24141bb8373175621143fd887d11ba1c7446f85cb1f8d087e1828905022e13f448d872d091e503c49089c502ce239208bc305120a0dcc1bb81170dc6087a08bc305120a0dcc1bb8117043f2eac82e885918f5045e08b891b0522087c4904291860a241428d848f0eaa209c48a8339060a24149a883ce843f0c14482851b06ee0dcca0788c5043e0d743e988dc843f0ce418289050f0e18e447981b9060a2414220898a83730dcc1ba885b0859045e08b88dd060a241428d837706e6136424a8115052e23140b3899911c9045e0dc8753060a241428d837706ea0a4410f899f0ea60c14482855b0012001c1bb855906ea054408b81670f76150c90488e5111a215c17289990dfa3ff4398876689b30c143a68904843f0c1441f890483731d4c18289050a360dc41bb8373104e1be448a88dd037223e44ec88d706620b4410f810f0cc220f4419847308e203ac35292c2843f0944182890505720d6c42388c483730c144828827122a1d4c28d837706e6449c46b831f135e23941a185431332020ca0988550c1a20ec24a810f058218e418289050a36211c462835b06e6136497c88d105720aec25e821f046e423417b830704ae06e4465837b1ac5136618289050a361362423c37706ea211a4d7c305120a1d4c28d837706ea059c4cfc8c5108f04ec904402186ee0dd42a1802110aa0b9c1728846933313f418c8020930711044cc495189fa260c4094935901215ca176c37106ee0dd47028e01241100861bb837500420bb4177920891d711342218a3a909309144bd41898a1e) (q (ReplayFast.packedGroup 6 0x22ac568440196c20a6420084df15d22d7c244841116be2d74192844d09fa2d0c28e8fe9016a190c493830510aa215c3068b4f20d61f042198dbd07de026408c44898a721d6c27e813f21ba19440b3925d168618e432a8a9b0a3a110c98e80b5064a15141828ad110aa215c5a7906b1ffa1224286843310260fbc57f81a311e114261c484c689f34e9c31b44df89be2ba2271c24116b9137e11c86b715a1135e1aa8c5489174fe43a193f504b911ce1f494b8880310045b04471888611ca200cae908022d8a208c1671535100627e841084cf110c1334299853205d21bbc00306460d3c27e85451112215442b8ff91fe63ff404d91252ac21da434985b50b12184443242e7a06e215a004c2cd00110a665ad829902e20b9c1bb8b61156e2d8c29084fd065655145ae8b5f089a151442b8ffd1026008457f43cb8c7212021bbc2e716c22adc574855116b90b9e14c817106560ddc5b08ab716c6519c32c8b430a4213f4195954506d60b645af8b1315fe0d1c173881286ef2d841bb8ab68767215446a437789fa2ba43f38ff911162d0a1bac62d21d90a660b8829906ea2f541bb8d03018a338a1bbc377004a31121bbc40117a90dd614c817106ea0ecc0f4835307960ddc26b885509150dde0f4851f17ae122c22688551fe6230c171831f0efa2ee4a6282db059a0dda1d9c3b309fa11c424588551ff24e9404d8c3a891713f428f88d50a8a11ce2268ce488e32ebc3428bd686eb0a640b8802506e910464878b4285330a645ad4401815e338a1e5cbdb1a16031467343b397b6311ca218d0a86eb2d8455b8ae928f60eca14cc37506a62d8455b8ad106460ecc7fc8ff3053225c40d98b128767215446a8b4286ef2f643768bbe86eb2b4411c8ae886e7543c3b54371802211aa099c32f032a094440c40e381c604ca182d28320be1a9a099c07902650bbe220959a85db1f5c92140b78696110405b959885cf22744538ff9101205642a280ad0852109c11893371f8500261938251221e00220f2c31924e23facaca418983d221ca0a3c53d216d03d60a8817080430b64a6240158602499a004c7cb115e4494a6e86e3021e0792003c5cf0765000e00a80030dce28fc28e82ec8007008400386e709fe04e41bb8375000600249044003804203d40018147000e1b9c27f851d060a290c4fd832512fe28c420889e32b2a0b1c19e880d101e48bc4c494730f82202430686a50132508c2a380eb0872334c85e838f07220fd41fb80bf903a10ba010c6e7031211cc17380070dce13fc2a1802110ae0b0416384010f82237405f893a85db03d400180070dce13fc09c837706e60dd490490f524ba387c2e4866107650b9e0a388e50d4a001c37384ff06ee0dc4176854310ae20cc238837502724824173886110220bbc07a800306e600e4a8f83cb21ea497470f90f10b920eca208c0f500061c7c094821f14610f2e4f386d31375005607a80031b0a00540a386e709be13e4371848b082227fc1e58a0289171b9c4f383cb13d51046003831709c613e4371801508221b9ca7f82c30a120f2c4e48a570a1e122c526450f89c6005437384f90dc6001c18b841129fe0b0c28483cb14ae366c424450989c61cb45358513137113e692e800289bf50bc0014305860a1b9a00ac4df1236005400144df89be138e00387530dce13fc09c837706ea23fc28d920889bf36140014473828e2392208c003101e20246c286e7000e38a447f43058a361d32001c0031189051e0a3891b000e1b9c27f81390ea623cc28e892d10ae2352176c6e7031314744794147800e1b9c27f813906ee0dd407a814709c6062428c9208828f03d40a380f5000e1b9c27f8139060a0ddc1b9837524120bb470f83cd0992041c26041478a320432001c0070dce13fc001854100131d4c48d400380060d940a886fa8007000c004850f01ea08d447240f589be2482004c0030dce14840a884df000e13fc0a2830506e615041768e1f079a05cc26481071241000e00184f902a224540038145060a54c40b94003800e1b9c27f854105ce14842a188570f82051c4198855107613e43b084df0ab60ddc2ac83730822212c5d586fd110e1ed444080032a0623e2001c0070dce13fc2ad83710012000c1bb855701ea1ad42384411800e1b9c27f847314ca49346f7841105d913e639684f9060a130a27cc151000e1b9c27f8145060a15040b984e38a1e0dc4ad784831c09137e00386e709fe0ddc1ba87550272147c90444d98be21a420efc50f03be1db21d9d079076601dc6b44473949611cc4e7448b8eb249346f783330d8e137426d86230c2e138c1ea82ff0d461e1432a828288e71b9c003950301e61f0c41a8472888f1c3c38281bc886f07bc08f442d859a53121e7c50f0ee21db417b862f0c3a138446f912f0b010b9623293be84e7093c1628272852f194426f421fa6d2117c29c842d1ad1045e1a08c1a81ff14dc1518164814b0ce421b907101fe23d204fc09f014a00a2003c8bf000e1b9c08b84fd0eaa1504462816711ca08f4121824911a2232c012890c822f045c10f88fe852355f40ba421f800e22fc10f829102ce2314abe8928852322fc10f80070dce059c4ae834f052d087e48d80070dce147c45f82e501d62394148821f11f20ce42439499095e122c1e784471475122e4c1843b14410a46245818f0a8e) (ReplayFast.packedGroup 6 0x31a466192ed19890f9e1f381dc904746645ac43cd83d20cd409e83cc8e270d7c4ab4467889a110c678433b86fa2d32064cf831d1a0eec7c340c7927e24ca01bd13d015214f40ba8335027a366c06380c9006e0cec0b0873303d20ea407083cd93860c4a1d4c1e90e250cee36d80a90a6e14f40b282ff06020cec1af83a91c121b8c41884c9282618e42b7871308ce12ac1e983a7079a208c20e4713a27a0cd44b64037819244f4063853d1b3602a428a81750a6e0cd409e84b7005e20dc01b81610e6607a418980e10e2500de25b85370a7a059419d835f07523824a0986e3006e12aa41bc4ed08ce42e4a00841b0c5a116201bc47107ba4264850855f1aca36e422c88e3006d1cce23893f5106d0326063853d1b3644f40548175025204840ae810b0086129c42486db05c21324064883f08720f9c2a3873310ae247c7fe8c5f19264664650483f907e44f2424c53d02ea031c0ae913d0242042c02784b71092212e26f8458909344f4085883f808602a446348238c6606f21d4c4fd09f6208a132c3fb118d031e29e8d9b227a02a428a81750a6e04f422f80a301f2211425884af090e00bc27b83f704ca0ea437184a3107e0cec1a1834d02ca15dc6178c3118321ab4063483f8a3e20fc3be84fd116a20242a38449088633321d4c13d0a6e145442384ab075201dc0b282ff060220c40de86332665211e303856e908b049c0ae82a3012f086c04b4843a042121c89e483f88be14dc25586e31c111c4e0f48335027a25b4816820d029e081426e883f0e26554a41fc83f0955209e0f48826907f12dc41ed08d24b2411a41bd1db021520c623286a2904f0cd4a144067862a019a411ccdf04ce310a0c2c2570309206e57782671691206611e8af28ff708f456e47d3847a2b9a3cbc6b30d562eea3c7c2d929351c16150907e8adb366c0d044e38a7a05c4152c1a1054a55f412944718032003408542a584a605b423881a104a60cb4a4f816d01de0a9438288f50fa615b405484e30f2d15b63e98705034223d4152825302da03bc28b92e9081e1e3c6a78f6b0ada0b048a2859d0ff6151c44b86a50986131c241846d0d7a0ed47d585811ffe12a412386e30e7234223fdd37b01863c4a3c7c32d01de21a416c856d28d61fea271c4e30ee32f7c45a470584a60684152816d21964512271c77109c61c1489244e38ee2091c3c79124854b094c27182a50341200e28b8353027a0cb43ac81e90e7e061415880e110051fee5ee87fb10323fe442a854509f62d3a40cc7e715d1200e09e955b03091fee5eb8241175d1f4e0b3825288e311c43e98d028f5b0b2c346425383421fec3d692a304a5038e071822c8d871b0c1ea47ff87aa55ea3fdc7fb04a7094c59247fb82ee1eb4a3b81a08fd30ce48a294c30b161ae43f4470d8d861c349b387e98b021c24abd47d3888a338a3e4c7030b0118c66b494db023d187e318861f03791ed6167819504a21ed498a47bb827e0b3c0ca825119361ed61bc92c1287607ac07b80288f5b2d741248b248f53525c01c407d862a01f23cbcbd7048e2ea23c7cd0d2522325a3c2c0eb1a851dc6686824718190ab6156869f29a91db62c486368e9b0c740a447438ac647aa327c80906f918de31b91aa800b1b8400246238a42193a2fcc5f90c451cf66c1837c8e630df43e494c08e171f047f8470598161bb45f64701a8921f2a37ec8230fcd193e28e8bc88ab714843d487e683432d840d0855b0632193c5b18343047a2ba437e8ab70e021efc405836704922d74129862d004a550454d8b131b7a0b0c04c922715fd1c067fc809b16851bf6129834302d22a6c1248b5d09122d0c57f85292a7254dc3bf8b4f0c7212eca9f8b5f25022c4a327c64f11ce09245ae464f847a2ba2001c64f10f2000a37dc52929a11b9e3ae90be8d6b04f419a80a9227a0c4c93082148cc306547f646158c2a18de43a800286e30dc41c9400380062132311c003109d185e001881a8c23000c3c745f980061e5a2eec1eb023d156e0d08b250bba156c0b688e702d62a6c5b18ab71686026c3e587c11b7a4a9c04c890b15a1156e5ae816d1536156c94e8ad08ab72d740b68a9b0bf20ca40f4816b156e519481b8b630f961d6c86f87d90cba1cfc2ad8b4308a21114a608e3105422c4a2fcd4c7048e2b422eecb2503422ba4271816b156e17745b180af16851776574816b156e02c41a5816d153611545a180c3270a1f2c3e092a70bba2b42271c4e315d117c68f0812e86e71a4430683ad06e5178e194862d0e7e07a434881d3041d177678983290c5a519c34881d701b239aa2bcd4ab235d15ce169949f05ee439a2adc35306521cfc0f482d3005e4e8439386010d3e0c4c2acc0590aaf19e471d45418a021acc3c0451988ae17e2244c35f027e18b419781e9248a489c9d38a6d014e0b2c9f788848803035c75f41a183422d6a14cc62d01524f4a0d0c401053212245b084fd164a0c641248b5d047a2ba45a1851d0886235442a88611fe620440d0825384862b420d0c35f0342388c57f8b63068622241b3877d0c720b0416186e325f22c4a0d0c1e9066a0d7c09f9245274e06841658233110a03dc9f7825309de31e2092d3eb0662094416892c3024a19242d1850f8aee536a26fc0a9282112260bb840188022d6a208c51d168510062008b61053210445a1931d11aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a4183821b00ae01ac03b80751036025c103820507ce53da04bc30f03ea025c125820307fa10340ee84f70bda21c2125c54710b21e841da83df280212ac371873b0e72160c12580d31dbe423c764424b9d4a3ad49ad8e88812f3f447e78f7b1f7619c412540558a6e04fc0b28127012e54bca9580a7032e021c1c6830f04ca0154859810885471e242b0878a843b0a8c10e80c3006e14f40b88329189e02a426f830106da074423842a3843a14f40b8853d08b2030c0548270843b00dc194949f017a14f409f853706aa059c1b6878f054608743168a6d0d121a342f985e903a621c49248210843b00dc29e80bd05460ca40b38355002214dc09f949f08b203b423e892f0fbe003c194836d293e366c29e802f0a8e3f44859886510ae0fdc99587c1005236a40358f7b1d5e087406988b8925f00dc29e845906aa004429b8165024e025c053827085470ca40b3878f06aa004429b813f293e24bc3328921202618b412e8a6d2a564fe4189866903d6172c151932a925f0ca41aa80110a6e04fca4f87890e2a1c6c0e195530ac20f349fc952b124652e42f984b6925b021c1c683ec8b530e2c31981990bee16a2432c32900ee0a3c10d856b1ab9187e4328c4101662ed2158c2b10c3d24a62f981bc874b16fc1d2492794da0ca461e492386ae060a490d0350b9245aa41bc1ed27a11006a8980d901a239aa138c271080220da48fc03b10c6163248dc27316a524560f4952f03d2410c0da8581212e025a487c35303d20ca412e903d121b12046d9953a920b031459848ff982606d404b41bf837e304a41cc54710ae1f0441c8303163123ee3578bd291f318fc57248f38eb623ea475c4db22e1239677a80cb1d95238e29a941a91bb033478848d788ca357a468c563207d232e77a80cd1d151ece80784ef1195036e2a387b301b5232eaa984aa918b2b04461c267156522fe554912515e522e65468dbd15e1061e232818690b7059c42d88f491672aa40598ae49037151c42b87c1103620e2091c1231171061e38c81869157086c1bd44b783320772205c20d081600b427b401f86522632008c01f00224fd407f40bd806e0ca405e853d096e526a44bc443089a33bc6488b9518ea24bc66e488f8eba0f34536488d80ea01ac0f0488b82ba05c2443c141116522160ca93c3202d2206035923a90f31a3c302866890ef02c405a8ab2817b00dc05e8329096e44dc1b644b785be00da238c4711cd6034c75f4471819a032c72f40bd806e14f4238839f02ce02a425b845901da02f243ad0a7031911c601b832929e644f4054803702ce14f406184b108e221d205ed52d04e202f47894875896e0f7422c88c690e71b9c1e644ef89de542c189487188ca542c437d3f90379219605a80b1179d1e0618f831d172509a6134878090b711c4844485196420314557401380263fa2427c5351911213626e92c88c3307b430c44d389a61a9a2efc5130bbd211e2c082b49073320c67f9503174d1b1624f821081db110c22480ec8c5718ac362466d9f9619b47e74741828252c2399c2c3125d00de01b8c4c812f025c0508028842b127c41c821484ff1d6c0f4827e8ac31c543ad856104ba4fe440e45618abe158c2b0825d21fd10be2908c0e806f14f40ba842f1b0a00da35ac23d04922bb22eac23d15d910be29e842f02e9111e3998446885f00dc2ea80370e821ad4963813d0eb614d422f851109ee028c054884707ee4f4c21794b90e3e20741708966888f111c58547978f2e2f42425d3910f151cce22387328d6b14f435a81748e672c641648af48e471ab43558afc8d6b1c8c35a803724ba44f40128733094e35a235ac0370bab497438d871521e20d8c3ad85d503d21ad2424c249162d1eee19a87ba8d6b0f3435a4845908a319466086b3196521168a48c670d5631823a0c3630c36189c0c14723852a00dc29a80a927d6211438985d50c5a505a2eac3630eb643d492e90f10e2a1c6c9c883cd03da1ad2223c923123d0f3631986210379025e04b8028834700940614037806e02a40d1844684e303441e641a3806e4fac29e8175052a14dc19a813d02c2068c03b827104364e9a0d1c53d02ea00dc14a93eb02c202a489e8335027a212401b81950a7a01ac0ba85370152145409e81a30eba119427b821107f654b20d1c53d02ea14dc01b92c727d602a414a8845034601ac03a847d002e1c4c28a894b0e4612ac27693bb0c5a18cc31086651ab617b42ea447d8a7a13220d1c0370152068c223c53d02ea14dc14a93eb108a05941808335032a08320d1c03728c214f40ba82950a6e05840d18271a7d644f40548515066a04f403b85a304360fdc42182150c5a18cc31081bd074e00bc22c847c834714f40ba8037052a4fac0b08537015221143a092c7227a02a419a813d034609c410293f9088e12ac25b94028e8312dc01b833510961d043a3884d050d212e017853d02ea14dc0548037052a4fac422913d0a2a04f425584ed109611f620d847d083d213689e80a911591c8e0ca87230b86077223ac6ab08e9212610d820d108700b4a1f48379e260f360658edc87533a9c3d58a391f2d00de0a2853d02ea054401b883720b244f4054881906be0ea407083cc906f44f405480370a7a05d429b80a3108603e442284b1095e1c4c41f854710ae3ff440c8836907f11242218cce906f) (ReplayFast.packedGroup 6 0x366c5d84023847a0a045778bb107a2146c011875b2af22bc418c895f10c22044aca83b115bd008e01188bd15e60d0c375957f1c1213ec9638c4280470cbc714885510ae21847f98811004600e462b8c29032a1eca45ecb812afe2e0a435c44318e9211e57d8267161120a627e84ff17111ffe226844317291fee02091408f63300c98f8b988f4f1be46fe46f786fa20a44364281850219ac1b2889685030a042ea87fb06ca14f4a3645d5847a2bc2178c62d28410a06178942f047a2b7457985d510ae3ff44bb86a505022f2a2eac4fd20450bc62ea82f1047a2b7a178c7fb0dee0bc45e546f7847a2bcc37b88551fe6436c3c3c3d117951bde27e837d15c91b4628f833d063213f491794ff131253442c4880b101e180c7f98809278a0df434986f700050cee27e833a840318b4a3e414b8296098410046cf8e3a1c5c13e86be8d8746442af904a8d7f107485e838f13511af648c8f928aab0c6c0f38554852f18a414b940b03be0bd432a87870b861a1a2efc8bd2131139e17b84e68ad3117c47943cf8ad20f3c30e862f0d7a160446f458b8f621e9c3614569a6420f3c0ef86cf0cba237a28bc3f700510ad615a861d0c5e211c40e86bf05c90ad628994452642177c368865d056913961b094c30a2e162c17b84e50b0221ac0de44e58d72139228bc5690cba1ffa025c3390a2e4b64025498da90643640a948b385fe0c1c12a83a28aab19342aa4015860e0052386c5f50332078a361c31d2909136e1b0870d09b64bcc3c4865b0d8520061648c08830311744e0417f82fe0604400487790ee22ca467c6ad063e233a4c5ca89022a2a424c1c6f9163126061928323151525fe2928529168525f618f8325151d11d622e8474900b1174402928292f702b494449798dda2c4a4bac52325f9181e3c58789237617249c887270936181a3cec3330f3924ae16b892a92e3189ca94496b961e1be45a14967a30e4fc24b1cae529822b7a4b0c56f15e1257657786eb15d1256655086eb1535255e1ac81b305ae0af4aa14953aa3226523dac7b526051f5e3eb8660929b17bc313869080bb1acc02e4885832a405c44289e106f1251e4a38a9089c31384851445788ae541a4a5d5570fb5251e29481e482f306cc0bc46e98dd20eaa4a1cd99159d24fe5958ad7046e2bba156c84f055924ee196949e91f332e411046418c8223e2499cb29125f090c56a490f8baa2ca2485c0b3168d1ea637687a88dd31ba445e48ff84922c8a0c2c1e906b20612455c8ab11f22bca47eca93164603cc57b48bd8b96423411848b9961e2c841638b489157190c3208b4c912f090435ac6b515c1223e0b58aba910705ac560487184822a32432c24715b1210e1608994907b1ab416482a2907304f419a827e903705a454f4803818a2d2a3f6d4c1168d1f161248b2c8f6f2ddca028b1a8bf3019c58142f19c46070c178439d85a651aa1cdc39b073a17e22eec31f2ac9168e2d1814e850f0be41b64281865e04fc1ad82d104a24b0ca73828727f24fdc14082bd0bb91ed63e888b502391ece12887b28bc34e4433185cd0bc10e1634f827e855b07a419483570eb6196447e93810f0e0e14156827e8f673ff43e0941e8f0319746d947798b9213e23a8c30705f20a222eec5dd24191d063d093d48e770944167940d023e439a21bc2d7036622f434d8df7086e2f9238fc8270d360e320f5c8870215065e1098211060e07ac0cb811f05711c3e86d8bad28822f0a385c96310ad14ee29d85468dbf066c0f146d9848a2a9a027c04f03b91b1e32b94c88ce3431c5e245e7820e05d2206c6570819178e0e6868e8b53147c95087788b4b04e43e2832085071b1ca308def05b60a0c2fd870f0ea115be11c8ad88adb145c11a4561889a26942d244ef82ce2afa23ec23b16dd11c647c8aec825b01e4096440d8bce1a3a205cadb263a2d321f3c80311e90ec619a87b4870b388c1c2426585ba0ec210ec44d04c9086e10d821c85030a0442142ef8a3a0bba1ecc35112f10f4e18a878087a300dc2b643a787a2271a1c6c1e91bed0c3e1ac87ec807b163c01e42b18b0a25aa151c31712e9099629086de807700ec3db4055865e0152125c23915b5088e56b926f158d087e11c8ac8843b2ca4123824117c5086e124823d04862f9a0d2cbcb159208e4570404b834a013c02588f4840b076c90d81e0817b04a438f821e80ab3ff4955870a806316f40184037817a00dc02a873f06a607a4194853d1c860094485952f040e223c0b885e30aee14dc1fe840d0e8102f601b80550e7e0d4c0f480bd065214f4821949f2a5e0b649b28207043605c489e80a92666220c310802d040a248c443890e84370ca40f4835309de366c39f82c10a6e059c0ae8577212e1b6410d925d095620f41d383d9095e0f4c0de8b9b112e15bc31c8fd31faa3f2c39788388437088c24095552901081e19481e92a5e410c1a99135182623fc2e681c5212e20dc0de42038eb24b5c28b82b0812f19444914055843a01d429e805502e2087403a8055018602a423883e904e101d631690ea80ab366c01b832906aa0db4160949f027e14dc008853d02ce1e3c10e8055001e12bc44b87df017a0d9403a84ef012e081c719820306260f6c3d9420787f6103c20542039c6653dc20191f2812f29b4455831300ee1eca03acd9b054612bc44b86650db6)) (q (ReplayFast.packedGroup 6 0x388c23e848f0e4a231477689590203114c206827d06221eb207dc3070a120da202fc25f02e6008402f847d091e14f4080817727d615dc07d84c28203057402fc25f02e611f4247813f0a7a257c39d89630a22040402f875b0a7243d492e865b0cba4e8439388f10d82136202fc95f12c6118c12f817308fa123c1af805f01f6190c4ac809f01cb06d4042807e80bf097c4b1846d08fa123c29e84c7076a0e24072817306be257c39d80e30e4a3bb4321805e81cb159c2c98e0680bf097c0b9813f06be0cc48c2847d091e14f426385ed07120ed40af810108c61444236828d07da50e407284f7091a100c36a81bd0b5606dc33c88c11f9e3eac7e5805f1ef50a36247853d098e0e241da810f0202118c288846d0662146c21c83e9081e0ff42a384f708fe215422d8729051a20ec0e28497092a16ec4b986799e023c5478b8ee30cf2475a4b9c0cd1d623acc74c8e8900bf161402f473ba5521cea4b1c8c508f9257e12f8173004231324acc48f120f14f426345ed8bda17dc0de48f384922c2a462c48f09c5190e839864304611ec60cd94e506f1169e0db85ed03c1038e18380e2817f117c09f850d11e60fd405f447d8b4e11f2112c0bb01720d7c09f81e3044a07822d3c25f004205ca112c2250336169a321c22d207a40ec2e5836888fb097c0b9853d04a603fc0bb4295889a2e8c60a931d19e103fe1af829527d615dca6d80fe860b11f456c41738f6203b400a80230c86249429e8171060a0c9c5e28173104221547fc8ff30fce2ab486d8ac08e1f23042a246a79576256455346438f621a04011801501da190c38788550d4d05ce0b98ab48d4f146c35388c512be1eda462c907157d1c3e7fc8ff30fce1c3c56046a7891e21a4271464387b21ec2271c53d09850c1616d8327295a0bfc1b642f196461fcc585418f96522b244698b2c82e72c44a028b5881db008c27188c50f62005401180ed004600540b9957d17fe13f448c4173aafa14f429a90dd0c72025c4b1852127e21f3c3d18bff099e10cc0b940ed831e030c01b853d05e212bc076845901623c4a178c9730d4d063e29e8171031e0bc42908bff099e13ec18289890c8611043b94989a8863382178c53d02e20bc428a93650a6a041c1ab860692e713f41a5855112e64c42353c34b0a4202c40ac8ff910aa1a9c67d823b180925de91f81bc918b1ec400a802307b223124b1c50d0daa0e3c836810102e10f6619383d892b32acc1778abe91c7238c66f4919969602bc5bb48e3815e340246fc4fd09fe2a8a45fc651037a17bc34848bd89fa13ec67d430599ba02bc67e4283889a156a0b9c4fd09f6337a00acadd02e60054011830515522494579828315d250143408ade85072494579828310d72bc427e8847904a2b92182cd2715e213f45768aa9124a0c14579483395860bbc5724173804614f40b98023002a2b843bd8af109fa2aa46088ae4802b008c00a87b0860b435457240158a7a05c400a8aef155214f41828ac3006e4b1c2614305aafa2bc42908323060a2b9c08084fd0a42150c42a88571ff23ff4ab086a51396258a1ecc2d928cd00568fd801515de0f641e892c7227a146c11a80eb0a86215c4198af108ea2b9a1eccaa90a422bb456188d315e10bc609e875b05e2238a11ac4fd09f6310a00acaef0a7a05c4434813d1552148428987590a7a2b9c35388551fe608d445f8af30dda005456f4235846a130a00ac2cd002a0f623d8c0231b290cce199940a843f136427b4023843e008c56e81670a7a487c5468ac3263a2b92011c21f00462b82350c56b29f51856350825c843f211c10f80230c2a1ec41e8853915ee21ac1208b0290d72a3c27f90dd0c722bec05a837d10aa41ac436807515f1122e3ad813f26fa07b424548478046087c3d88ac5151e1eee98e8afa8f63059c57b478f889a21aa3b6c1db008a556230ac21f108d182642b88208bc32a2c11d8a9e8b1314343e08ffd284636f4800937f01d60264352860d083e136627684d88a13067478644d98a1a1424246421f89b2087a219c443016a10ca27cc23915ad136619381670a7a1e3a188c45309b10bc62f0860907b1099654f906115a9087e188802304ca14f40bb8331043e0bc401b8363027e43d492e93910b9207b427c42f18436087e29e817705e2087a132c3110a7a05dc2c487bb0386065416e81db21ea463c13245898b12086a307ccab195e234c5f84589a85e070c27885ef05ba494229fc6eb171d00e6949803886231624011831089af057407d431189ae0c440b3957d04822a7a26bc311165e147c4348b23164213ec949844325410c461888b2f04ce2c82188c4d720ae0c4401b816704722a2a188c16715462564188443b8a3a10ec29f45b7a1b62c2a2c4c0230b12099c11c853d15b6487c597458989fe008c2c48b4d0a3e16dcabe8d27195a4184ab58bf10dd60f422dbcb4d069a19ac27f94132ad6191c325860f07a2147c27f854310ae3ff43e0814520c21ec419287670d2616da307c4ff069a504c32586472ad61bac378851f0cd641842db8caf09ae33ca2dbc51f09fe150c42b8ffd28261d5409c832501061d9c307876c8b1313fc5a688c10b6e2d1a1c8c5890c2902fe1c8838f017d1ece86d8ade8f331cb41b288b88823170433443b18a361042140c6250d2100e63cc8b46804708f456e823d0046) (q (ReplayFast.packedGroup 6 0x68400a802303862dbc4a886b716d9005600981c323f600dc0d0851b016e00545768af1063e1134ab286430ace183405482ad15cd02de00991fb006e068428d8173038608ec27e80b70aa2113455584d10ace0c7c55e8ab52aca02a430682ad8a7a030c43b81190f020fe478940b789fa02da11dc1c304822dba05bcbff1575004e0098167038602dc11d8aed151a4a74561423b8026008c05b824100be25f40e18ad5153e04e40f3875303864f9498f86ad0f7e2db48248648816f070c4328b6e80270ab4083805f03861a9c3278305016e079c11d84fd064615742b784f915f6004c581423b83861784353864f060a08ec05bcad5016e2b3211dc6cd04762d1a327caed10662bc22aecb4300262d7227cc3050ea60d2c2ae86d5162d134e5518b7309a62d5a156c64f038614f40b884f90c9e0ab4152464f80be1bda156c8c10c861bf42ad84fd0609070e1ab81c3065653c415643b38df204547fc8b0f07662c6a2b7c32b17890ab6abe81c300be059c2b782ad006e0a9432786f68dfb2af44a88abe8adf15bc37e81c30656213c152805f02ce2c14555808b293e2bd237ec1c3065615bca3582c1109e0a946c486e302ce1bf44a88abd276e527c58c46fd83860cac2b7884f054a059c365949f163515be0e1805f02ce15bc37bc015160e2aac57d84fd0df915be0e181670dee13e687884f915522bc45728adf09fa1cc227cc56f0e7a4bb427c473d913a229c7fc88090fce235455946f7854a193e061887707123c4c22989068713110c4a789511691070e1c481c323f50e26abe91fb1c46008c1c4858991be2a8c550873d152d138e551895115410e26711802321ea18e41c483d109c613e457744e389fe008c4b086ad25da4f94453864f15990e2627f853d091e190c412838916e62d24271837d016a1bdc42b8b3b08a616221c4c4ff09a6254463d8b571696215405a86f720d62cf4219838907de18b4229948a904b13e44a8856e9043171c15d48018642540c6034781897a3e8236acadf04762b1a2d2c1e70b49157609d855c84071e0410144e9816602c46204473a1e20f3c26141c39c4650bc0e184f10bde14e487490f524ba172416f84e903c2011423986d48fe308e455347ad95c208e4564879f8332137a317c1c904210a062f982808c3b18bc30e881c8ee72db40c08b528bc31784546476385ee557239dcaa515122a44546815b152d1ca613e86d48df34c0c58790ef15bd1b5645f868c80bb117402e4007800e4972220c48f08811b369f090ee8d972afc0458b728d772c644a88b1a8d1725445b64679969225445a546619612197e5bb895116e9197659186538ace2cb2324d42f162d190e5748af112a22bba30dc94d09e114fe5748ae115e6142456f43d390aa215c4308ff31022190c1e98b2f154a186c5bb43d387a64a4c54b8b210a7e2d2a321c8611022215c1e98ae1151a2bcc29f8af08c472ba45708af314ce2bba220caf315ca2574220461b867e185618e88572a6a21822ffc5210682200228ed56f200e4bb2219c51d086511d628084748bdb19ac44b45d18a561dca101c33504050c4631283108b77158c4ab4185828206120b9c25f02e503b612f80ec8a5b039c30a43778a5a0dda2dbc229122916c64b68108840704f410145a997ea20945fd45a7858a093c3f894c08b273b6c7b5457d8afa32c22c5c52111a6156c1bb457d997e159e62d88208acb0f147514497996a125c5f9455d849e5294981454d849e0b1495c453f8f36309a287c1390aa9134ea8187c110ae134c4e04509a1b63fac0334441888218fc2d444dd849e0b142c544d78df214fa260c60d00b2357a24bccb105de329a24ac44d19d9022e1a3811501161334664442f888602cc217448d9fde23ac8e9447d89fa13fc5d2446396be25e45b14407957a1bbc5564307965a0b461218ad8851b14f4148419d869e0672112c96b0ef9082e1a08347161506d628d8622833b0d1c58e41038a92197a02fc25f02e6017c29e802102e9023e55782491575017e02f82dd011d036e6af8690811f097c0b9805f01b61b3408181b500be097c0b9819d073e036c1af813f0a7a05dc19894ad011e0c1c9d341b589ae15da0cec05f0a7a097c0b980db041612f422c82dd27d61b341af8649295a06742bb830728ae1002092c1e90cc2186c20340f795aa2d1c98e8a9e81b7097c0b9853d01b6082c07f84c081b7097c0b980f700be0b742fd8d270a7a114c0928081010a021c10580ff054a067435286cb0d760b2c345860d04fa1b1c05680b9218a16c404c851b036a253c06d41b589fa1e7c3b1419d8c92143c2ff412585ba17ec1af813f1a264b142d381e3036a00b40cd854d06620894a6d85d10bfe1aec2b240fd89ba4af207bc05f024a097c0b9835f277a43d42c085f51b0a14e429e82dd00420674616817701fa03dc2608713278e4bda105c05f04be05cc1af853d18aa05da092c05f0a7a097c0b9835f051a082c128835f027e0cc409291850ab9082e168820a88b71d24145428d84be05cc29e8021285a257c12f817301fe017c6938021051a4c3c12488bc851b0a9428d854310aa3fcc0c78243036d082ea468176836f2b1c86d8ada82bf16dc59740fba262260c5ba408f8d8e0cc407d822d0466194c10586d50af9017e4af847d091e14f402f808f0985017e02f825f02e6) (ReplayFast.packedGroup 6 0x92a076c1c32a05031e00a823d028a054400590588073002c5524015802a2aa400a88c3018e00568fd80f7007221ac01c801480070c7c3aa85210276215442b8ff302fe3ff43bf877d01061d9c37a86f10c061ac4001403981ee05cc290800b007203b41e887e71ff2215410184bd046a02bc5a584fd0ab6112411c85a8846b002c41f854509fa2dda101c7e70f963ff407b81a3015e002c5a48afb25da24620d1c00b16ee2c249768b74807305cc01c81a3097a1f9c7fc8855105a08e456541a380be03dc3f387d1116a068cab88b05034602bc33c41a380be002c330419f8016197a01cc48f01ee00e46ca819f2aa204c405881a307663bba0cfc48f02e600e429e8299098d05ce07b819f02e608d4423417381ee067c0b98203047613f45ff423b8016238a101c7e70f963ff4133820323322bea101c00b1231067e0058af300160d2c3f38ff910aa067c68088d519c1067e00584fb085e2d320ccc00b09fe13ec5ce40f7851a00e601c80f711862aa207bc039018f002c560403980722bb406380c500722b92063c0150073031c3f387d1116a00e2063c00b16e21f9c3e787a301621484141844d099e4fcc0058b4c802b2bcc005c0f70016005471180228017017c0054037865e06548ab83cd2485002e00a8b030492002c57b8015806e002c00a80f7033236141298203281e13c471185d50ace17bc00387d3097a18941c786c9033e52e4063821d847a2b8a0ccc199021a080a0ccc0f7002a08ec10e84f10bde189c0cc86c8843b08ec1e8851b002a080c18a853d043a13f489e80a91182151442b8ffd0ed21834242878084770f4407b8203055a159c11d8e230fa508ee07b83d1055a159c101825f16a608fc11d8ae6855b03dca078203043a388c2ea421d81ee503c101824916dd080e00a80f71b0a03dc29c800b040608746448b28843b005407b800b043a002c59482038406002c129851b01ee0abc17782ad11a62b22156c0f7281e0ab2177c3630a7244f441c80a301f215dc389863101c50abe00580f7281e094c28d866b055e183c22182ad2b362b22157c00b002a03dca0782530a3619ac101853d0152113415684fd063e1514ab288550c1a41ac08c83ef07ea1e041c783d526d218e4590843315c10ab60058b2c8407002c12980f7002a503c101857d1c4608763d684f0840703dca07800b04be19ac101821d04770d8c3ad8335227a07a410fc8870b61087632984968407002c1018567048230aa101c00b048230c20e1c7c10c11005600a8036821b0924497401581ee503c00a408b959241845494015802a00dc045825f07a225442b38b5501ee14e4051800b165644f407c823d15de497441c82af0e25022e00a808b15e207a45b9800b165a0c541248b6f1a7a02b42ff8e23157d022e00a800b165a2dcc19f956f101e20241e883890a8d005604580f7021a2b5c00a8aef16920bbc7118b6c802b002c00a410d811613f401b89510d5a0a94086899721e206d61218ac6821b022c97688a71012002c46a8b2081ef002c6ca408b80160c1a01bc00b1899005611b8b2a8017002c045803701ee043400a839f0369043626d81b4802b03dc0b3800b002a022c01b81a10a36070c3c78329105215140868856836b0ca409f827f03d24f343ad925d0e0a1cfa086cb07206e2a3a07bc00b011607a41ab805f01ee06d48fd40f783860054045800b03d203dc5838b0315562bec059821d0c1a4cca07bc00b002a022c0e1878f006e068428d88290a8a215442b8ff9160e0ca481b8b7926060e745c2408b8386005402f8ac5048e2c0a00ac08b0a72043407b86b7001603dc083808b0762070c460816711be151442b8ffd0f8243d429c90e90b02068429e801510ca26042b3876911a62b3c3068a8b071e36f404c878081ef022c0b3820307a2022c01b851b00160ca40e1821f08fa03dc2a2885716e640dc550421f801607a49e6813f065209fc29c825f03860d5c3ad853d12a22dbc226854710ae1f0446f84e309a655b43a6850d01d602649e78013100e14b410f42038116070c0b388df0b12080c11d8b49263a2b5a11dd01f0d5a229c9f2880915aa3fa4566420395b24c745a540f788861252045c00b06ae47ec07b808b03d206d610183e68117002c07b81c3118247ec8a286a50ada0a943f4832b036a0daca3582c101162af420388930a8d022e11d808b048e2b1a11dc24715ad06d600581c30ada0a943f4853d15762db40458473162d03de8fd800b03860d5c07b803707a202a40da90531182183435b915700261aec2ee86ca81ef47ec195800b29e6070c07b823b089a0ab429086a6855b13f4acd85450e162b5a11dc1c310ca03de5b78abb16da13f429092ed114e202438740b78d162dba00ac1c301ed004e0f4832920a655a4439400b816e08ec0118013002a1dec00540b78476008c05b423b802608eca078015802a070c4388a9e8477097c05b800b802654c419681c30a7a002c289879323f615ac38495af0186230443b84a91e3a3c4caa583a10b961164207885b1de63c241da887f1ddd02de05b8013021a47ec29a82a4816f123c009832d038614f4289879323f656bc06188c110ee3c4c20790cb11e90056009893723f9004e0098037002a008c12f85390652070c1ab80b7047650bcac990e90a72122a11dc0230482190a05bc013006e)))) (q (q (ReplayFast.packedGroup 6 0x6fc01440a380062e6c28f854310ae1f043f08234809701f401c804b01461f1c454800b10462dda05bd0db152101f603e851f01da02dc1e884ff0a86215c3e0950320c22b3a076c07d0a3e02dc07690611b362b3a05bc1471b3655f403e851f000609941238a8a8097002c025407d8006002c03e83d1016e1f0442b8547028e55f414a41478006313205bc07d0072028e1e880030332002c4004039800600e203ec00300162a94025c0ed16b1008e81583868007005402f80a30006008c57b802504862b12011c04b00be000c58384fd0346059c555834f085e2bea001c0a30cd6068c00a8023000602dc27e802500fa110c00a8219161e23bc16186d080fb147c2a2824310c201f456340b78096253c001802300962c6c0338bdf101d000e00a80230006110c05b81a316420d4c195814729e22d220a3c913161d000e05b84fd0096068c28f80150a8a215c7fe92ed2332000c1e881a103ee0d4c195816729e2092a001c8551fe602dc27e8023014619ac0d180150432002c86d815f02ce2ab41a7842f000502de0258b2d0096008c0b38abf002a0cac1a98b1b034602dc56c831b257653c45b940238146068c00a80b70046063c27e957f04ce110c5a48147086e2aca0a3c365028d099e1a180151bfa222412186e30c7224ac56b418f80960b42011c0b70346063c011832b178a059c12584431566008c1958bc5034602dc0c781670496110c5a481a325da22747fc80d119d1092e27e851f0a8a215c7fe92ed15ae244412540238046110c59040238096008c0d0818f09fa068c28f854510ae3ff4976919903ef2cac2588b228047063c025895103ee110c224802306562f1433c40238096008c59584bd163d07de0c7895109fa02dc0d181f706562f1456b891102ce092e2c58abc83ef02dc0c789510346028c3358015043223845648b2b06ee10dc557418f8096068c00a8b2d02ce32a455f40b7802a0094051c1a3014602dc08c88490a120f4408640b7849623040258b6f016e2b5448481a30a3e07dc0c7424b816e028c0d1851f089a092c27e88d3158e0c0c31f8acc8497068c025851f016e063c0b380f8816f028c02581a300be0f44125844d016e2c1c57a84fd06921e9a125c3d10146068c5948b17280a092a05bc3d10346147c00a800b089a02a405b84fd063e55942a2860d10aa414c7f9815e816f0f44025800b165a1edc27740a38146046405b810c8233017c1248b02816f14f4051836502ea0f44025801504921c7c05b40a39182068c28f804b0146063c08c8b6f12122b540fbc4fd0b16092a08cc1a30a3e012c051818f02ce1a9c0628acd11a62d2a07cc803157d028e02f836b15ee44f405483d1002a0d6402581a30a3e14f40118b2d165205d405180f9063e11342bb956529b6183408f943d0231012e6a4804b002a0624086404b9a920ce400a804b165207dca798b1703462db493788b50fa21fb412541f78496005465481a28097068c226828d0532012c0b38b0b069207dc15284b1164613ec133888883ef002c3b8815e80970a6414680150312068c02f81670096147c57b8b0b15922cac22382e1063637947af81f722650a661468339002a0a64a798d948533068c02f82ad05322aaa156c0151b2a0d4c0c481a3048e2a9c0628b0f159a32ec5a44299818a2bea146c28d02ce00540c481a3002a091c6548aa6851b00540c48283848e2b22133c63f1641092e0b38aba8477091c55341a3802a002c0d1823b16e20094101423b8492068a101c24315b5068e00589550a7a05440ba8203034600541a9832b29e1068e005805f16ee068c45388090675080e0a8853d02ea002c00a818915b6070eabe80c7848e2dc2011c05f0cba2bda00ac0c7002a008c0e18ae515d2080c0b38a8d047655f4578953915ce12bc57188e909622bba11dc0c703860054101816700162bcc28f83d10475080e06381c30f0e2b820e1c0c7002a008c005848f0a36070c125820315e62a3457284ff263a110c2a28ac32afa21543218ff32aa21eca101c24b0386005428d80c70046002c29e866515e62a341018aed08e2230427f823b060611042a28adf1b360b5442b8af10f363e2425e8458849700540b381c3802a123c06380230016092c1418267151a2b9431184ff06fa070c31583d28507080c125c015091e031c011800b04962bcc5728ae10c4614fc221831506b64c2457884fd11aa562c42b8bcb0dc63ff419a82d70ed2183405481968497031c133824b15cd099e06386b48497005401180c715c2159c5789477179508ee5618aed11ee2a32101c0c7002a008c54680ed15cd070e561824315c105ce2a1854709fe1ffa063c0c7002a008c0e1817304ce2a5c27f8685168e55f411d8239159a0f441338685168e55f45a588ef0a3e07d41ba8203105a2cc211dcb4b0cf22d241e886ad27ca2b3211acaa32a062d5a101c31f069a215442b8ff31ffa1dfc3be87670ed2192c32386f10d6218da0e1c01502ce05ce063826701ef08f459040c78016031c55280f707a2102a07bc00b018e2a9428d80f70277418456d40f7801603dc0638aa5027605cc00a8b2f06aa24e20b9c00b002a008ca9c8b5909fa1d8412f865f03462d8c45384af10122d3421d8b3e8277002c00a802301ee031c552953916b20cfc28e861516ea12c47148b6281ef002c5bb800b1b36) (ReplayFast.packedGroup 6 0x69e1628273049e1bb41a48355027e14dc0d183390a521df445788b11ffa1fe4257901f053e00bc13284ff021e42cc225863f29260fbc4bd400b8e5a017c00583070696092c1198223074223e412782c5224a469412b88b101621fe40db829d06a64aec0d3831b28622a2a005c37d00be0e84005833b067e06fc9c287cb1ffa407c06284fe8017002ca25805f05ce0e8430581590f963ff480f819e8017002c0cfc4ff0cd60282005c0b300be067c059889d1fe64afc005419fa03e067a03bc07723e914265828b550d662dca271cb0309c634543598cf889ff0a6418ec28d062b0c546a48294862b55f484242ef862a0bbc18b8232862b0c5418e825684470d2c11186ed0495136607584d889b70b7c26d817089fb0d6416984fd05ee0db227ec88b05a6439a27dd2a7052913e627c8efd076e3c1227cc3c3077a3be2245c48b07860ef47a044ef8bc608ba0d7c563035d138e35686af19f504be418953d025d136e195946a89af16e48e6442388463cda21dc43b12921e5474c447388e619b433786731fad134e0ee81e3054e36a2268d1af2431133e2f4892889533ef47dc83c31f35125e5b88aed168e02bc55d44958c660e2c8a5447d87b6435a1d4c47d07521eac3b2448b9e9e3d2c1db8f4488fb0ea423e83c5076e3a7223ece93077e3e62239cfdf1fb219dc7e844718a620c040f481ed1096496a233c3ab252e172c1bf44598dd6113e1a19406889b540c46c82730f7e3fe42268b5d0f06223a226c0a116522db40838b7106922d1c0b593851575112661a823d1945110e08f95230051110634f917484d3141413440ed90d22c0a051c0ed014510ee04085530c7a2522219cf791e7a12447bf4103a122040a0a0cd1706a64e7c0a0813d028600a4a5580590c1a0c3417d820f01320db402c860d027a04fc0b8916905a6074c4ad8557085f2dbc5a38b1715762a7c38094c0881f0c3417d80590c1a083c9c4440b86de08e41bb4407865250221f3c23706dd0f96182826705920f5602f830287a716642cf869087a33a5475483b71d3d0f2e1e283bb1eed0ece28288ce87630f9402383928007000c39a43a1800652fa1cec00319090e2600193d686fb000c55c437780062b4a1b7c00315d50d2e0018b8c867f000c62e433b8006327a19cc00316a10c1e0018b7a860b000c593430380062c02177c00318c50b9e0018c8085a3000c48142c380062d6a157c00316290ab60018b6a8533000c5b2429580062a72146c00316d1099e0018b6684cb000c59b425780062e42125c003174108ce0018b868447000c5cf41f78006113a0dfc003191d06de0018b7c8347000c5a2419f800631ca091c5c91136048c2c08720831f3c9479783b91e5105ce38d941482bf0b2c1b48232828f1d743af81bc8233046409dc36124b504663e492f481df18b4a9540ed81da2edc3558bbc81db1ab447d40b780061b6c35e40a79196034406c8e6281471e5c5f040a1800603ba045c0b30a99020e280880480fb514c3b3405f80061fda00ac0031929002e675800380be000c00580150f762b12005c147000607dc00a8147001655f4583404b94da0282005c0030096002c28f801500fa07dc8308ac480fb005408c8af68097000c005851f002a2c0c58388f71b362b12001c01500062a3a005c00b002a2c2201ccb0b165253d459040158096028c00a80390a3e01f427f854310aa215c7f987c11ffa020c04581f71026029c0d084b1037d029e005931f036d022e28f84ff0a8621547f98b1b20c2436c1e88ad88107147c27f854310ae21547f980030016020c3cd86a90116057c1e84083965a2c6c16186a880fb00e402580a300fa0684258851f01da13f40b9407d8146005401c80ed09fa147c2a188551fe6000c05b40398096028c0a38039031e029c0cf40158146012c0a3813b09fe0c740d182d50446147c2a188570f823ff43a6956d013203ac00a81f70106400430686a519a6014c49e401589fe147c2a188570f821d3404c82d5002a0d64001853d20c22b6403e81e9002618cc2b5871103820e8c44582ba8447012c05181470276068c0c780a783ee029c25881a083ef00541e8832905ce38a20d1c31d09fe00540d1819f0a3e020c2a1860d10ae1f047fe874d1026026482981bfa0c22b5a0cfc19f07a2002c5ba94fd15b5068e27f801506b2063c28f854310aa215c7f987c10e9a2dcc04c809d15b20f44009886703820f2a0c7c00b16ed04ee0a3813b031e554400180150a7a2a2c2b08a9f033310dc338418f827613f401c851f02e7150c42b8ffd1026000c550413b814603b60018aa280fb29b403e40a38096028c28f80ed028e54c409d84ff0a86215442b8ff30f821d3404c90610446005431a9052827754c409d851f00062a44550926f2afa22d449a8264827754c428f800307a2350426b817310aa3fcc86d836f162e18fc5c540ed9276051a051c04b0072028c0a3953101da002c1e88e2901f62c745ba885920420b143a040a38072051c05180ed89fe002c56d957d08ce14ea051c003002a14f405140a78016146c09d40a38eb218d403ec0a102e1012e001807d17360054025851f0a86215c43087c11022028c18e874d2ada540c04c823501061e6c953860d03e62b3c82988fc8147000c03e804b01462a62050c13f06b207a419490530626029c05082570aee)) (q (ReplayFast.packedGroup 6 0x17c1704015802a0d7c09f80a711ce05ac2238125066605a406488b901b62a8c55289471525036e06d82c70369036e5968ac9165e2c2ca3f928081932cac1218ad6814f09641f24015808202ec1da8015214242341024015802a029c02080bb076a022402381b6816f3b3406b8f8a814f005402080a71d1a3e341df8f86814f02ec1da809fa4b24284347406380c63a2c06b8e5880c703640698eca8017059c00540158cd6115427f8761008202ec1da8e2300c6005429b802f027e057402f80b7235e0f7485983fb07f2334c35094f91201018e1da813f005e3a34069805f1d9e02dc0b183fd081242cc84d80c880830104031816b076a131a031c041076a0d7c09f806307ca111c092809e80c701041da835f027e018c170812500be027e299845502d20594502881f01564414463406380820ed41af80630a6611540b28815014d018e02086c7027e379c12b85390cb235a469e872b04624ec40bb82f903e24e8445082e70a2a23c41fe814e80830d7ca498121024e0104031816902ce027c1f28ef701963b3a031c35f0a6e524c06d84550d8e049c1da85df027e066c46380630be6069c0a38465082610ea0cdc35f2926036c0b58127076a177c020845505ce111c2158089235e066c0238379045a073c13942e7876a029c8d782dd91ca034406b8eba80830104170829f82d609660b380db9c46002e005826680830d7ca498127076a177c09f812500be1154199804080c7115410e8063093a036a020c35f2926049c1da82590082022212cc35f01fe017c2839493027e231c12c80ab07ee07bc11681cd00c6128212cc19b04b10106020804703ae09ce13980cb01a23b4c76c83b91da109ce27c8efb1e060ee47854259918e013410e81cd04621dd412c80cd01b235f477d425987a209647338e69076e399212cc0d11ed63a4474d8bc11d0d057e12c815e84cb0f4c1c9407b80f647d212bc389002b0054a704255827e13dc04a8164843b0fb41d4800883cb0c5405041958662168a083c477109901f6355807c8013065458f826502d60024558810704ca079454a8af9043a2cfc0e58b3d254e2b2c12a86b7167509561328ab100122be40f28a95020e087459f81cb167a4a9c5658329203e22747fc949f04e508760f28a95020e540c5998265120a2ce4abe8b3d095a06841d982e680130874083800903ca2a545998d9b209a2b2a004c21d15622cf4004825505b6079454a81071b7a0264599904d159653145719443167236e462a4255956208740048925167d00260f28a95020e2cf4a1180eb064e099412a8b0d04a20b340048beb0fb22cfa12acb3b03ca2a5459e8b331662530497887ca843b1a040f28a95020e0874075942310d22cf210ecab1161a0d1c132821d04ae21a40d093030fa222d425d8b3f255a2cea10ec265124a12b43ec832722ea1b0412a82d90511041e132816b15621efc7fc829f0f7e3fe40838af9043a2cd48788273961a5304598421da6061a0458641078f7e3fe4083821d04e605441328b3526062c3437f829e84e709940b58ab0843b09940838b3b043a2cf40e58b3f0f7e3fcc0b58ab12ae22cd210ec7c71152079480f8a94820f09940f28a95043a2c340838b3b04e612b45994107820e09943df8ff902d60a7e16e8ab0843b099425a826502d62ac412f825721e208743df8b3f167207940848265053e2cec17686db08450bb67f992e722d21684991859d0c0219d479a4257895a099210ec26504ae12b410e876104ca1efc7fc81a102d62ac49f48ae311ce0b7659f809b1661095e10e825703ca2a54599805d1669095e13284b503ca2a5410e87c71152407c59d421daafa2cf20f2c26502da2c7c0cac195043906fe3eb9016832b065413288e70635065659f819504862b2a0cac19504ae2cf20cac30704ca0cec58681e51676080419d8b0d03ca2cec0df824906ca2c0c197819505ba1124176888483cb0c641a1826506ca0b1c0f28c1b29b2149412984ad198d0cee19d8265067e080459d434b8c5a256a19fc133067e40140f9433f868609941b2880b101a3fcc7fe92ad2002094c2568c6a867706fc1248b0302670b3c099420188aa08020dfc1bf060f2a541248b39004a08720dfc3651362095c59e8265060e56240df430784ca0d0c0b48a95107a0b9e25d8b3a84af0b9c1838a9506762cec12b8249178e1ea411e8b0d186a0924121954117ed0cee124824b16710c1e1248d491b36409a173c26502d2092413282e725462ce2173c265060e0c6c25682e68637092459c4307849209941838455204d0c1e12483070c52409a183c3072052092c26243078492099425a830706be409c59d8a9506860ccca0588c90212401417c8f2103e61ef440584cb11b613ba183c265096a1ddc183833312d24c8c9258420860f092461a823717ed0b9e1258b3b166a0ccc5338af8853f05b4464424b8ec219ac27f8455049618a414f868684af55f44cd418f84ae063a14fc5e50bde092c4b4940b0d720be44bb424b8ec219ac27f824b0cfe1d248fc425784ae3cac1db8f2684af0ef412b429d89163d3c7a183b91e91095e1e18f228497092c314869084971d84335845509fd08ce96b876f23f205da111c49f2ac506fe0b48a94836f3e1c7c183b71f19069e1af86c702bd002e157817707aa0ab41a4800b052a069c1619033033d) (q (ReplayFast.packedGroup 6 0x2dd45b185030a46060422e8b0906662ddc3a982e30486020c1c08adb07de18b420c41a7969a0a7c0d380b515e6062c560835f033a2dc40098b2f055a090c56d8201071a07a4316834b005618bc11641a7855a06745b884551e2506760098249165d062e0ac8adb00262cbc0a8824916e2062c01288188317004c0b741598026090c59740c780262cbc125833316ea0b24584401380262b6c06381c316ed031e5a680c7066e2b042958af300262b6c156816d154a14144b38320818f004c56d80c7055a05b4552801315b62d340b5957d15822ddc2958505064202cc3df8ff902b205540ce810f0ae5004e0c5801305ad062e5a68337158214ac5798013055a366c5bb832902da2a949f887cb0f8236f404c821303da062c22a959d0822256a009c62d0026062e5b8824115e5004e306833715820ab46cd8b7702da2a949bf889d1ff207a41928329169a14ac059815927fa0554174819d0132043c21681a7002607041068b090902062c2e4826905820aea1bdc1b71f950cde0b582ac85af0ab46cd8b7702da2a941949053206e02643e58dbd0f8e22a480081a7110606749c28b4c834f366c5bb9551085a2dd43568b08808b0b5c1c681a703661a6ca9580450bd60f320c2c38d03d218d419b818506f50cb617a91b0857b092c196816b039653cc332887701860af44558f18857b092c69395312a9616843528b0302da2c5c5a9844d153d063e10981ed05ae0af40c7436b86d605c2141c933021a0a0a0afc0a902dd02b61ac933f25de02b4087815e876b3a8c0fc8eac8763036446e402789c2194401343a983aa3daa1a6c34d20650e86271824910890e66476829b23690e5e0a694e8872700341c941538a56117408a8003131e054a1c4c0031dcd0de63bb8641092d0da63e58ff900aa202c421433f81f6118a19dc11513162c6c56f801b158d0c6e0d594ab0be10c1eabe828c829304c45508b1908aa0d1c08a81490fb2239c27480c316921b8c774829f28de12e45aa4149aafa2dcc282832516324c0c3e587c10292045422a872501f6035c7a9422385b6315417f9585073e0ca402f84bf0976153c2a9822305db0d2c31685490bca1082173c003053e3c0a172c0031e110b8e4d68dc0858f1de43c542bf844e07f47d342ab8a4a1162004c3c700110a7e21f8008853b10f4004427988960022139c3c5001109be1e1800884b30f040044257877e0022113c3bd001108161dd800883fb0ee400441f9876e00220fbc399001107c61e48008836f17640044001877a000203ec50100f906c61ad844280270d4c00940e385fe038a0d6c12108cd018603084d6834f15c42dd419b8b320ec20b9c53502e5065e3ce805e831f0d6c0cb418d86c216da071c2ab01c5058e0a388f0824f094c0e581a082470cc405484710425048625a8d850bcd03fe21a84d50861036e1f3837681a707a419483530625007600e84750d561404171883511461d9a05cc86d001102de1fe90b2813f19f47c64003872e0022000c1f7000620bc0008790809718b4025406586be10dc0d9953f071a02ec05c815d0c5a54ac4a282bf0e264bac0d781228017029c005816b088e00ac47382530e4a002422980fb016d00ae14f802b013e14cc29c8064814f388c14f8064813f00ac02084150806105c316862500160024229813f081a09f40a384f708c2130c1af81692956005483c81650ff617f410e402b8082100c20b86250016002409f853708a61034015810080cb029c12b4041801643ac004402b828e533200aca05103e02aa005c35f027e0ed402080bb002a002c473850708aa05ac17081250056426c39284c502d23bb4032827d0d7e46bc8a0804d043a152426740658cae17a4998402b8016005422a816b06be0b84199813f024a14cc473804101760ed425680ff013e01940eb81d30be617a40a380db292a053c01580d30242049c76181fb1da9049e0fc81fd1ecd048621f8acc81a73a6c0698ed2805704fc0058533002a11540b5835f00ca17a42f981470082239c1708333095a03fc1da80bb013e036c0a7839300560494a4a81d3039a075c12f821902423dac0938593031a1f54333919b01a63b1a0a7c8d704f9049e7438e5d233607e443a87e282430054005845502d601942f983b5095a0104473853305c20ccc07f80bb013e036c8be81d3039a075c09083bf04323a248cd87e3214e39cc7408d1d1d6d036e2f485f303a607340eb82e104be0d7c09f81250172086409080db024e058c0a783bf1cfa3a0c2c8919b0fc6429c0c99247005602ac72d414f9d223dacab38f730b22053a0b1c58f076e0eec7b58e87007e053e9cc919a824f075c06d814704be0d7c09f8f9f0b1e049c1e583c500663dac0c987d50fba199c8569343007a3edc4c98f28824f163c0a3825f06be04fc7428e7f007e064c3ea87dd0cce42b401e8e6f04de024c1b48ea105ca459c2538e74824352d436b86990fbe12aa06dc12101b63a5c1df8fa682433ee42b28f9a81b70edc1dd8eac80cb0d7c1da80410176002c22a809f002a05ac17080ff027e049410c80db0cae08a4113827503ba1fec04483dd008e063c20e81b104fa4e9c0ae8279053a01942548121076e0ee47e441219f4e0ef47d640659a3a1f543ee8667215a00f47ba8065035a466c2d98f9881b7002c22a868e8017388c00a800b014f) (ReplayFast.packedGroup 6 0x2c4065852715aa1c5c00d92a715da1efc3e185811ff241ac41d8835168e03dc2bf933f02aa0ba408880b909722d4c22e89750d5611d4249869507e20fcc078839a81ab03545a980f9053205b454f850301fe2aec0588ad506421efc7fc80f719d103fe0b5829881f30a6400590f102d6032e14c81cb02da2a7c05880cb15a90356256829881970274217403796de2ca414c877700ca2db406a8abb027e0d8c141810d02d22a7c5a38505006e2c0c80f86ad2a722274453899720d61e9458b8dbd2a7e032c06b863901fe03e45a980bd024d03e614c87730972000a01bc1e9065e4e9c01b40d596de035454f813d0eee01945b68b2906320a0c08680a9227a0cd441c836103d2455c81680eb115a0f3458186e70d5a2c5c2d38b4681ab2ca41a0877700ca2db441e824316062b54197810d12a604cc8c140b1807214c43ad850702de0d5c86f87d90652172405880d5097212cc09380f92a0a13dc091869d0799048e22885310eb6141c27b91f125ca1a741c580e710dd03e625984b908a21f64371832906ae1ddc03284f506da016430691f107c2156454f81ad0ee60b3458140d5816200e40b790df0fb217243bb919100fd02c601c816f21be1f642e483290eee02c403f860d079a01641c240b182de1cfc01c87d90eee01946cd8451096602c40a08c13054e55a404c840f0392156421740b183d20ca43ec875b04fe0a842204039807211440ce81e901aa05bc058832906a61cfc3ae802d14da05641068633082a0e0ca7583a281ab00e4054849501aa02c2069c1e906b240340f540b1807211440ce85070a9612e425980f902de02c402c8e31028235e433d80f6816305bc39f8353065207a406980b10612249c1368403041902c60b7873f02b240f409180b104b903e601c84b3097212fc0ce81e9027a44f419a816d01f20d64806821e81f3002c19f81ed0359035622884f31c66353483790f3222603546984039807200bc0ce81e9218603e419483530e7e05041898159207a556a07cc039129605bc05485532a5900e60ce800b038a00e40ce80f701f2083a01cc2111576026c94d829f2a823fe43e886391e262c5c40588b5226a40642fc803884233fdc107c08f040e1cfa0e2c19d0016366c5598b4b168e07140b6820384922c8207ccd9b0016067407c81c502da07b61248850838b05bca3280c5152d067600583790cca030c43b8f1882b30d4c0f48329121903de4858aba80ff002c032807f01ee048ea93816e81ef428c38b871d21e202a42a986bf098901fe07b807f02de44f405480c310ee048c20e84850d89048e005806508aa048c22382e11ded01fe005835706520db407b855300ca002c3ec832921be0d5c29885070eb60aa403f820f106e084418680c310ee181c09a834b03ae133c38a869d024e104c0ac82e7034d01fe00587d90a0e14c415480652a56437c1ab81d303a207141a580c30c0e04d49c8807f272503de0058d9b0eb60d84473813b03d24c640b7873f0652414c107809903a610bc2ac80d312ca554c058d0c3040d01960058065017602c407b81190c664c640ce40f781ee05b405888e70505070658d8abf16962d5c059815281ef02c409d86e311ce139437f8121097606b407b8365024e008402ec1c30382217455a8abf00ba2aaa0e0c347022a07020e1ca9116222c6c02e8af483834bbca3787cb159e2a649da8b5681ef03dc5928b0b155e367459141ad962e2aec5ae8d9d16a503de36c820b048a2b444a18ac68163048409386ff026212fc0618877035a02c40b681c11dce000c07b8ae4838307041728ab2838304545858b0f04920a7c0018b1708aa3c0a0d3cb0f022a2aca058c0b1033b1adc0b740b18242049c37f8131097e06940e5816d21be031c05880c310ee06b4361819d06763b9c7758003168e184c5a5419d95762afc559861300063c1a0accee71dca081473040b18242049c37f8ac7154e045456180b1026212fc0618acd035a0e22063c7d90e1214c487480c68177019405d837700260ddc26d8243060902ee00580650d6e05d2032c00b00ca05640ce86ff097e43d408c86330bea069c85480bb03821344a5c41c1896e01920d3c1590276046403284bf0dfe04846b4881f29721d1c386419d8016056471180a082b301940ac819d0d6e0194278879f02ed0676050815980ca056422a861a82b305ac086c5ed121d0196032810d06ed0196032810d821a05ac141410d86c6496c3848703018f115439440658142388c009c23906dd002e0328013165e002c5bb824b1b360432005c00b16120194156818b158212d425d816916c62d6402e8aa48017004c597800b03162b04032813f02b22b6c23c881880cb2dd40638b7700160ab40c58ac10a66004c5978249048608f45b88adb15e605a42448aa5161214143c28064818f002c041818b1582004c59780c715e602ec121818515b5031e009823d165d002e0c58ac100260ab40e08b4d033a2dc422a81a7154a070c5bb92a304960ccc0638adb00560b8404e800b1d9612cc14f41c3833a2dc40c58ac10382004c59781c31612122410141c3834e2a940098b2f163a0cf4156883d0e662dd425d8b588383004c40c8b2e834f062c56081690559060614f80031f75020e156818b1582004c597850702d22a9409c8317033a2dc422a8b4d034e12e425f84b316b2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac47380c310ee55f422a816d02621be419d87cb1dce3ba43e0800301ae36f454b405d8a0e115406a87d90dc6437c32a865111ce0d5c298957d02d605b41b283110972009c0de816300ba4ebc19393a680ff05ac3bb862d08ae01fa03ec8e70a621ddc4b0862d00fe0c4425c802716ae263458d401b811655f40d08099001601f4ab888b50fa2026c00d407d8132002c045957d009605ac55f816d15120c9455b86eb0e5a006c22a80a715561a043928aad1faa01f414f84b91569029e28283250dd61ab4819901f05d6227445188a5114e3fcc3d087eb0f4a219c31c868d0d1e567430685d7154e1cdc04e814a8133002c045957d009605ac22a816d034202645448abf157a0c942828201154e4a9c3df87c71fe622a42fd868f0c72047455682d506e50266045957d0096068400d800b02d605b405380991542052404d87cb0f824a9ca938ad68133012c04584550a0e02c404c862d0696531c17683752a564c9204cc04b02da02644be80b100160d3c045957d0342006c4bf845501720d4416a8bc505ee032c15c810f02ae02d43e587cf15323ff43d180b30a020dcc2fe80ac81970eb43a2895a81730264058800b069e022cabe804b0342006c4bf816b02da02e44c5811501364f8456340b982ae1f2c7fe80b5151e2a6454880b30a82054c3068518816b055c3e587c12b024a9c56780f315890266058800b069e022cabe804b034225fc0b5845502da0c9c62a8223073e0b6c34082ff13020cec37c873b2b021f2c28280eb0f823ff40d482891b7a12fc24f86a5013254243b540b1811655f402581a1003612f400580b301361f3c3d180ad88aa02e431c8682814f55f40b58b7301361f2c3e0816d097612fc11a81c10d022c1a00dc00b0116012c0b5845502da2d0c54b80a7159a55f45a58505064a2acc1a7801b06422b943df87c71ff23fcc45494dd2ae2069c5a482d506e617942f780ac814f55f45a5816b156605b454b84552b3a18e43da8b0f2aa21a045a483b315f5022e025816b011603e4566816d0161022e01b8247009605ac01b816d011602c40628aa68117012c065800b00ca049c0b5816d01622a9c01b8ad7014e00842b98ac501162b1a053c2411585012e02580a701f20dda053c0f7055e02d4146804b06ee068c16180a70176044486d836f115e136c3e0816709f5029e07b82af03460b0c091836f014e0df402f80fe824703dc15782c304ce1bbc02583770346017c1818123055a1c94729855482471d6c133804b06ee079c07b82af016a0a34191875303460b0c12f824f0d5a0b1496f837d027e059c29c925d21ea0a549d0913f0caa04e426e872720920ce434e87ef0a1a13dc26c826a822302ec0ad837d06aa059c62a82950a1e0c0a07fc26701160c0a07bc05f0096102c07b800b0142388c1b540f78606012c1bb80b5051a0b0c07b826704720dbc0cc80f9848e00da07bc1a301ee4a4cab8886706de0df431c816709fa4c1a07bc6ad034622bc45a8ffd0fa2400414a816701360df205ad57d0141012e0258d9b0519012e02f80f705860ab418180a1034603e40b382950652012c157834921b640cc457826706ea02d481b836e8097059c14a95510096099c1a6836e81f30df4059940528a20abcaa8826681ef02843bb806500ea131a05ac64d016a047441580b88197043c07f816b01ee0af40e5800b022203fc01b80cb01f104465a18b49156624c4ab840f781fe05ac0b680370342032c54b80f7169503fe16180cb034503e6093800b02d6031455b40f781624a7456640d5a6de4eb2065c0a101aa05b4065821701620c6c228827081ab000c73b8037053a48f47dd40cb82d60282022c6970db900de0658045001603b401b4045808a03dc5b7404581962ca44978b4701962ca411e8aed008a2c5c06a8909053205a40f48a9f01e2019c0df8b0281e314a41a1880b101a3fcc3e08ffd25961dfc37980558b6a1914078404581aa0a6440d804516da032c59480d5062e03e45ae8a67259a0aac58188af058209449608283021a061402a8b6e81f303e40228b6d168e14a40658b290686035409f8909053203fc405880d1fe63ff4965877f252616d4372864515da12b40788b5316de540c82687591606403456a40ff81962ca40f9822105822c0c0bc810c81f301145b68b470a5203540658b290f7e1f047f9880d25964b3494981f30dc62d7457682c102524bea022c0d501960112078d00126fe4a9c1c840458506011408640ed9b360a0a06ac0f9157603b4078877701962ca406a849681f32d1c07680f10eee03dc5b7849701962ca458b8abb0136090c7fc8ad5101607a40338b0306d2405c0548a9e81ef032c5948d9b125d03c60658b290532002c032803716da366c56a90f1162e08dc576836102e6555409d865b056a268430e81df1606246c54f40ed9576032c5ae80f10016019401b8b6d01ee2c5c3f989dd01da2d4a07bc299019600dc6cd8ad516520d744d08197153e2c0c11b8773079e2bb2078cb5d0eee2aec0658b29092e501458b80d58486550456a40cb819603545ae829902da2a7c07f8abb168e02c404d8ad50f961f3404e87c10ff236f48268b6f16a60af42d086d316da2c0c43e8239162e32a457640cb853205ac14c816d153e002c0e58b6f0a0a1d4c3ec86e321be18e40328b6d01aa2d7409c89091576) (ReplayFast.packedGroup 6 0x3acc7e782571f81003e050866b00260df400782af09fe0c54020805502ce0a540d1804b00be0c0c00f82ad25b6099a025c05f0606004c1be805502ce0a541bb809d03460284007831500820ab433584ff055e4b6c133804b11760ce2025c0550962012a02ac30500fe0284335801306fa003c27f831500820ab418282af05a2018402f82950606068c078806680270284034877701220154032829704ce0a3402f8303063e068c059801301ee0c12009c15100260ddc05080690c32012c0b88357015255340c1401380d2028412183050096213c0094069a16e0ab404582af00d2068a045c08b04ce512c05981a28117017c181804b01620a34045889d233212c419c408b9ff2022a058c1510522028204ac095011a41ba057c0ad10421802056c0232089023e05f808e815753a41ee40a7867a26da04cc0231081022e04d81a280d30264057836e80ab0154473815102ea213c025405588aa05440ba840b0c5a03d4195946709be074c3448639012210e41b78511027a01541f78569009501562e881a280233e447c181fd1f0d003e034805502ce003c27e81b3065a527a007c05501420b4c045801b0a1a0d6c22f81291a66004400784af1102029c185875d0ebe00b415c84cf09a5029e69981290a6e0d6c09f84f704aa0fd405680290e32133c446405580160c140f2805f06861d5405580a10cd60f94053829505de04e40f9880b101a05fc3e08ffd051a0a8c0d185290df6015422740ab811612c400d80a1086e0c1405580da815b4c140d840ab814205dc3168335015225c40c7408b8142017c0558295015a022c19c40ab82ce02aa056c3070155007655f8abd003a2ad2055c05f06060c140cf833902ea54e414a80a7848601841bb40558d260152048c0a70156024400d40ab863a01a41f283050672099c08b837c814f1ddc05d40918cd613fc02f85350242029c878806902420e741be83050672099c1058c1a80d30794020406182ce0c140508025015900fe17d82f905ea077413a81e08077073c117402381f200ec2cc85f30bee028401181cf211a023a011c03b004603e42f985f70bea166c7b585990b2e15fc7d58f7b2b0e00fc0c987d50cce01a407f8061236608648cd81351f75018697a90f51fa2030c0308f1280d3199c2cb8fd30b2a3f3c2cd8f6b02f6157c2bf91031fa216e430180610c223c4c349828f1faa3eecac888d0809306ac882403d8b7a0e6201dc5f30aa60282011c5f7004617cc91e403180d20e92011c1cd03ae03e42cd85990b2a17cc2fb8f6b017200c4024858d0faa199c05585f70be6166407c81d7039a166c7b580230062165c05b80b90b2a01242c687d50cce00ec3ee90ad040a00f4794403b9d223dcc7cb9343233602447d240318046166c07c8f6b039a075c2cc85950b2e17dc2fa857f22aa02c47d18e911ee63e9c7928f4303f60374018803b1f5211b425184c481630e54011859b01f23dac2ca85970bee157c0668fcd0162044479840cd81f2455407980230b36075c2cc80b91ed6165c2fb858d0fba42b42af857f019a0e1c1478ee108de0ec2079c0230b3603e40eb8f6b0b2e3ab473881111cf101260828fa2804704742cd80f903ae166405c8f6b039a16542f985f7009215fc2368023020e048c3f1934301e646cc10c919b1f6a3e5c82a858c8247205c85383870b1a3e8a011c57f1d22008c05541079ee608147bb40f381e63e92055ce911d363a1c083919b012308648d940498b32165420e85f50bee13248f88091009216542f980ab0152042416c8277119a0432055c13b015504768aa859b01f2075c2cc80b91ed607342ca85f70bea157c20e9577213204d408e8122827705b414141238afe1324236812303f63f3a091c1910fba42b41c38e911ee63d0c0188fa8823b12b41cb411188de21ea083c1071d363a1c9108eaa820f081407993431eed04167da82051d5103fe1bf813b236503e62f980370bee09e207bc2c9267a261440584cb267503ce10282731f6d032e3a7845a818f3f4475a8fd904ae55dc7e140bf817e07e412b8e98817f3a941398f9e816f02dc7dc8ead040a3e9a05ed1e7252e1e3205ccf6b2ace00fc74840b7816e3e6c12b8e96816f09cc1da40b5858e1e22058cfb52a8e3d4204ccca90315023e7d58eaf040a3eea020c0410141022ea9c830280831ddc032826700fa1d4c29c875b027e023c02f8303063e0264356845f216602f41fb83f5055e02fc12782c50082059c7118923052a0dbc2b186250a0a0d142d28d0506ee03acac28d6f0e9625c405b86908083023c3bb8065013202f4182808b008202b611e836e81330ce4047877700ca026429c80a7a1ba1324188809681331ddc032826700fa1aac28083e5060a25bc886408f83461ddc032826700fa006c16183e5060a017c181808f0d5a148c92e84530dc6000c1048739099a2242047c77700ca131c00d808b060a08f49a0836e81170c14316807f84860dda03ec28d00fa00dc0b588e70baa2cb203ec28d02d61f1202ec01b155e023c1be88e7047a2aa200dc04b011605ac00d88e700ba2aa403f87f080bb022c025801b02d6239c43b80c7024e55f402e807d16e50176025808b0036031c28381270fb214c422a816d00fe01742628099004e0bcc3678625071e04144ad81072a190266045801b0096049c03f805d139a)) (q (ReplayFast.packedGroup 6 0x2c07b80b701921cb404e80ed01e203e407984c5012e04d41e983d90046048c36d804f0221048e05b83d915f503de05b80db80be006a05bcb2101b6040c05b40db814e002a066ce6b1e263bdc784822703ae3c52053c0cd027e048c0648a97013e2c8418b80a700be034c5a1802f14ce0aac57d8799047a090c128835b15ca402c56640a7819a027c59080c90246029c07b80da819b048c0648a971566033402f8b4102de55f45a5927f2a72227457d8ff30d024afc58740cd819a048e0258b21047a2b9401280db84862b32066c01b02dd032600f8b48816f08f457240a796822a5c5a580a70d5654e458793e515f604cc5664095813e04c2030c301050d017600d802d0c4218cc491404f8d5e1ab466f4027810e013a003c0b7000e0c440134007816e43ac00f805d24ba43d433f86550176001c09f81030eb6114c393869d00fe13dc6af8095080608749c580c104e101762fe80bb01da43ac30680b701a6040c00f86250c5a18a401381230186017443b86f90f963ff4064893f18920bc488580608193032406d80cd04860bc2066c0cd15b103b605d801a81b71bbc0da8b0a819b2b244c38ace8197114c20640b99f8e3f5412b8eb8816309e401b40678b5e176c44c88ec809b01547e540398162059200fc055003e1d3c05c80cd01b600e40b3804d1f963abc00481551f55013603381550099019e139826f1d61013674c81f11f5d00e600f80b900aa1d3c0a4802f019a036c03481590072011c2b180890fb6006416f827108d64d1c20940398292444c0ac401f80aa05a40ad80b9019a55dc129801f03022c8200fc15b019a094c0328777017205a4abb8745009a036c1a180390ec20c64047801f03aa073c2fd813b057610cc01b8067116e204403180a10156032c1b382930385018e0168282807303340328777017205a4abb8749009a17ec01b8039011e073c11f8063014245144a5823115e1018e066816902b617ec0328343006e02e40269577011e007c3a281cf0576019c45787c103aa036c05580cb01da018a0b6cfb11f8a07e47e9416b849a06f200fc169009a02e4066806d220a20548d781ab06b6073c01185eb024e007c4d44169817203340268169043a43e40f04169819a11f405c804d02b1059e066847c81ff3d541378f56818f207c09880a121ed0136063804d00aa059c05c80db04ca011c0a440c7809a036c06391130b3e015403280370eee40ec23940c7809a01540b380b90291013603480550172036c24f80cd0bae1d240cd917d019601344f285fb02d205ac1af816501fe019401b80c70c7e2bec13c958681ff03fc0ec416b8cca175c06388ab006d05a62fd804d02ba033405c80db264a207c4f2819b0e8a175c02a8065006e47543328641018d02962e09188809b02e406d9325009a00340cd8055014a427c46340a580aa02e406d9325009a01fc20f917d0b3201a40ad80cd02de029489e909d06e217ec3a14167819a036c05c8154827704ec7a6415b819a006a0acc15902b607e41378fbe82b33eac0ac8fca816b02dc05a414982d205240b382571d6105a67e58fbb04b23aba0b3c2270291056e7d58f9f044e3eba0acc1fd1f75005e006801725ae24720abc8631a3900f6397803c82ab426c1d5855f0725052e16091af00de076c011806d080615e4025814b0516054c10d823100a200e20a9c2c100fe17a42fd827d088e061c15d91c30989052e02582c10c1a01643a4858702960cc4034828508fe22cc8ac86290435052e1608447015e0aec314857482933efc0f88ea4807b1a4c01e40ffa15208a407f866482871704020413b9e8e07e47aa4111822204ec13781f91f7904ee7cd82271f5904467e482bf1f71014605b811100a1025603f81432049003e04a800e8273419c0074027804e003a093c7f5001d048e093800e8243119c007411d892a003a08cc471001d045e4d0800e82230464007410786fe003a082c941001d040e473800e81ff1bfc00740f98fb2003a07bd2a3001d03d68ba800e81e7072c00740f1a1be003a070c52f001d036e25d800e81a712e400740cd896a003a05dc4b3001d02e625f800e816f14c400740b18a66003a050c169001d027e0b5800e813b1154007409188a2003a045c50b001d01fe283800e80d3152c007406792fe4abc1124063846a2c1a030c89f16e5017e256800e80a707740f0827500a501461b080988073003c28385c102050046012800f02d200b4007813d066a09fc29880110366063489e92e321a500b601c800e8023003c2a9913d001e00b4025805105c2111c00881692352018a028c011227a003c0f48051097e12d425d83350a1602a4999841b0b62188427686e901c2098c10e4051801e12fc25d833500a202a410a4011801e0624016804b002212fc1f484b907d6111c170804b004a017c04f803680bf1b6c1d08f8e8023209c0f487db011208c41168071227a003c1b082ff0032209c016804b021604ac25d84ad08f6121c22382e10e4a1a8c00880230596440a02ac553001d00b689e800f005a1bfc09e81e906b20cd4373816900be015401c405f801e012c0b491a8805b003c09e81e906b20cd437381692a7e209c1c680250152410c2c0902d041a34a401680d3097212b44a58553112a023a02ad0470596189c816404b82da003a020c0230c01007e38395428027) (q (ReplayFast.packedGroup 6 0x274012802900be027c00284a522a601240194057aafa0096012816f013a00140ae8271080201b48d74039803e18a44b4833300724c8c3344051813a21e2024c09d04c9011e04e82808057007c0154045812224b2021c10300a100f604e86048077007c07a4039813a1a1a01ac04f19b900ce882808e804b012c0508033155e090c11e8aa7004a2aa2019c0331a92012c01a800b01361f2c3e888b525ce18e401d8ffd007100ee02580a1013a137c012921303aa048a01cc01f00722cac5968ac929462c8a01cc01f04862b6456b8dc1159d00d6050809d020621dc061804f053e3c4a019c05f0053013c14f8155013a001473b8fba8033007c2624017a13e13da009c08b027a06bc0b1400d81160652004c087010a00a2002c055001200340ac8005001a01c486b91e523ba1ebc00f800b0d1e00dc0588fcb1fa206dc31f8b48801b00141d7800503ae0754004801f00d20034009809f00c2005c056894b080e15e413840178036027c07c84ab09da213409380a50af2567402e4013801a007c00281d7039e0754040816f00260aec00b803904e200642bc88b903ea00d414f80c8802f00340b7801324ba00140eb81cf057601a400f80090fb648744408161024e107427680a5095600ec19f87b1088e3e52009c00502de007c0eb81cf001202b42e1804f00261f6c90e888102c2010c20e867f04fa00ec34b87b102a60a7c7c640138b86007c056800502de075c0e781d5001200e46b4835b06be1c94a7c892100be4ee434680130156054c7c3400d803e01fc00281d70046075400480010142252c006805f002e46bc1cb80a90066152496b848d20d21b8c056881d02da0a2c027808302224694051403380be00148d78397001202040a58019819a03447c64017800a02844a58270801b02844a58271003e1314236802f027a02844a581d51de2012c0348017029a00cc23f83f5001a1b04267804900c5003600690408027013c09983d71e250026004800500aa011c1d380890fb601bc00981d7008a00f4023808900321f6c242812b271e0b6405091a904e10116002804722f2022201ec03d1ed23cb47bc8f091f8a01147df403d807a089c7898f331ef63f4c7b5804582ae46da01ecfdb1e2a3df47b68f351a3a16fc91a4013800a011c044806f0012004c02f819b03b5004e0098005008e1f6c004805500023bc400f9163098a11b4019c0331e6621ec7e94013800a011c004917d000a022403781da8013001424f81d1090a015424f805f000a0e9c004800d82aa013c14f8fba801300140ea81c700aa00048b180b114123e32002c055000200142eb8149001a0024757826f1d32175c0a4801f0026131424784a31d72423484c8e8922f200f475b4009800200240f88fab026a3f5402284eb1fa501160f88013003e1314247908d007a3dea009c05f0755003600285d7029200bc00085ab0b96174c2e78107002600240f88fab1c623f447bd8fd5001a05f47e988ed0016160c349872f0fc6019c31d86168027175c0a485cf0ba6172c0178eaf1a5e3ad47448eb904de19cc74c800d026e3ada006c55f0ad6007c24193230dae1314289813907fe1262002c0051d623abc00f8001011a01040098ea5001a42348509577026a013c1478e8900ae123c02f8eb91cd60a6c47684290fca3ad4370867f0236107406e83971ce5004e0028eb1003e000404680411a5e3abc017839502aa02fc070805f029e16640579325093e4e74009804501de3a0472f81ff20d22b5c56c8acf0d563ada046ceaf0b8e17042e285c31d123ad475280b9053610942488030800b00bc00080331c623f2c002917d1e6600347dd808d1faa02bc2e387b91ef502be006801f10be0554070805f029e03f4255408d805e38c40068fbb0b32007c2e180ad02aa038402f814f0936104c992849f1f9e011476e80ef1ed607fc8348ad715b22b3c035c6ab1fa50016000808f0b8a01ac8469577026a0a3c7bd848f1faa3c4c14d88ed0fca02cc002406b811e007c0278096806702dc0584001800201547aa400180023d1c019806b0b3202347a682571cf6007c8be9113039e458c78f805f1e7a3d6c0aa81d703aa02b479f80af1e720a2c7ae82610af50236035803300023d1c006d0a12aee003402f932480d700cc0008f471eae07c41138e7b138e3d32019c00102423d1a000c03300020e0421c827302760ebc73d40338066036473d403387d600060358033000101ae06b8ec0806719f47ab4001887203fc7ab83810176000473d821d0066033c77780771eb216b415840019eae161421c80ff07b63d340008425084e3d64777891700d602340608f3d043247b444c919a82430f8c73d83df01b23d52024c0a700be04841298055003e00bc262815b090a120c23b806902de052409e8049008e357c0af80b11f75057e0a4808900de1f6c0fb80b11eaa3f2c7e98f331e263dec7e787fd1f1a07443ab891f1ed5056e02a8158802f366c3ac91af002e15e4201813d08fe45120aac0f70006013a018d17f22e600c2099c1f9084a109c77f41238186057c46340fda73a03f2088c0b3014503de129957d0341007600594d3003903c604e868e819310548d78fab00d601bc0388f131ef63eec0fe8d1b07523f2a04dc09b009d02de14f804e808b08cc09c8044814f02b40a18106812f1714020404f814e) (ReplayFast.packedGroup 5 0xa7c0ad8e0d080a3eca004c0bb0009001e01280bb004a0274007800921d6183402c801d00260d7c09280a1000e00540ae8270800f0024009815d003a003400780250196001c00f830f059e04a46fb91bf0ea1004e034800f003a00840068025019617f401e90eb0012001c00f816f01760414098840300260c3a00ec0250012007401380bb0261009e00f801d013e0b842238009001e1f7c04e802b05b9007600e800f004a17f40788009004e05bc0ae81291bee01ec0f78045023d009e00781b3004a43ac2fe82d32a4e1db200ec00f004a43ac00480d30bfa007c0508d49002202ec36d81310356085c0d9955901c607748a1806d025e0402006c00f0012009406980df003a042400680a1036604b200ec009004a034c00e82cf0176031a00ec00901be009406985fd003a43dc9c786de803b00940698009229e17f405080bb23ee44ec01f81e2801f009400780750349003e01280bb00120254a9382d3004a17f487586810eda0acca4f809f01a6007c01c86db01e2173403c82f7025e09f2006c0250bfa009c085400980d20094875860d00b217f401e80f100fe00a404e8075008e03dc0248395008a0034027800f0196002400e80e50a2e058a004c0250bfa001c115809300b600241f18052801f01a401280d3001a00a400385fd01e2404c23590eb0066013c024839501ee0274000801d0922002472a84c0801300942fe809d043a003c004400d8092009401480f70bfa03c404e804f001a172432b93f5003b00042488fd5084e3c72006c069005203dc0278049072a00948758629008e183402c85fd007a01fc0698007003e051c0de805108d2096c27b80e9001a03ac371872521ce0b3c08480a1003901260248029004a17f4078807707b60274200403f804a17f40f0803f04f60b64860400d80d2009408090eb0c5201d42fe80f101a6007c04e84ed08060fdc1ff821d010a0024a9e825b0db603a4010830f001a044c980816f03b60d7c1148164809301a4023802521d6183402c85fd007a01fc04e8fbb0092032c02b805d02c5015e03480250092040404e8fbb21d6183402c807f00ae43f402ec40301ae3b5a02bcfc7004a01242fe8fbf21d618a401480f701a6001c00f8fc50e5e142418780fa809300942fe8fbf000243ac314802901ee03c40698007003e19ac0198fc700a217346118433026e3f12019c025000e007c0194039804a034c2fe8007003e25a4199924b007100ce8099298805302ec012c069003e0274012805700fe011c014805f0066549ca4f82d306a21a0406a82f705fa1b6c0c3804909ce1d8c0dd849b02d5012603f84a709420adc1fa81b88067)))) (q (q (ReplayFast.packedGroup 4 0xfe015800b018a005201ec01104f206dc026403584060052015c02b152e00540258202805700ac06d803a805700ac01e8035159a00fc8264035806a2ff494e8cde807f00443e388a916960c94941803510a62ff201ec03b01e600f4002810f007e1efc7fc94dd001500fe0158b41209a2b3201ec0ed007705140a8816e805700540a2815102de00ac07680338022007c02a803304f20dea015c15100550046008809f0072007c5954025865e0d8c09f925d004a02d4004c4a7001100e61248014802300541248010800f001c04b4037800e050a019c007014d00c60038040805b001c086402b800e00b2014c0070505009e00380ac804b001c08c4021800e46ea00ec0070cc9005e034904f002d005600380368023001c01b8011009600544288064802b00440258b2a802305bc008801f1579004600f8b490022004e062800a8023007c07980110026111405980551e26555c8a080ed129654b2009ccf3172e4a746004011800e01a407c90dd0b920d5c3ad801f0652046403f80110186187ca828663237646446bc84f727f2039c1b6832901f20d5c3ad82a1124e0972008c73f040e001c39f8119065203e43ad90c3028209fc150869f2912002401d400d827a0032007c6ed0061003680680108007001c034875b01a606dc04c80bd0006) (ReplayFast.packedGroup 3 0x1424e8002801b00f400a4009801a006c00480f8801b015400f809f002a006c05d800d002600dc01e401380020d4c04f801520f608ea006c0011566005400e8f0f1551000e03980168003000c01d8000800700cc00d40018056005400980390006000454980f90036129c0024003802a092400080ed1525000601f803300060a940258151000200641ae8117002a012c3ad8249012200a400680a9023a0082001c01f002200cc152803f005601041ae80030029010601982a500960544000c1310002045447980148067005401f80bb00650086008801f11fe2cb4355802b088a02cc0a880c315c23c4478780210dad)) (q (ReplayFast.packedGroup 2 0x366cd800b800600a2004c0010022000c00480050176094c375925d001500260048015088a3f52004c0030069001e00188ff002900160068003005a007c00880310b8e008c01b8027000e005413c804300163f447dd8fd51ef618fc375800e8003000c000801504922aba001c09f0012006c05d807f005e) (q (ReplayFast.packedGroup 1 0x1c03e80150016028400280d3004a042436d87231e6e092447e4007803e000c0088015001a001405d80d3001206bc834800704922c84596844500d5) (ReplayFast.packedGroup 0 0x550002007c0018011001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32522 : (runProg 6 (evenMask 217) (s32522,get4 s32522 0) p32522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1120,Z4528,Z1120,Z1120⟩,⟨(R u102 Z1957 102),(R Z5485 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2675,(R (R Z6565 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z141,Z3843,Z141,Z141⟩,⟨Z1350,Z4726,Z1350,Z1350⟩,⟨(R u108 Z2175 108),Z5646,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2869,(R (R Z6805 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z504,(R (R Z4100 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1490 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z5852,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3025,(R (R Z7136 u64 64) u128 128),Z3025,Z3025⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4347,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5113,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3237,Z7688,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z4575,Z1161,Z1161⟩,⟨(R u102 Z1975 102),Z5526,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2770 102),(R (R Z6600 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1390,(R (R Z4918 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u108 Z2222 108),Z5705,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2939 113),Z6852,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,(R (R Z4119 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1508 29),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z5994,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3046,(R (R Z7247 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z926,Z4384,Z926,Z926⟩,⟨Z1788,Z5186,Z1788,Z1788⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,Z7742,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z4640 u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2038,(R Z5563 u103 103),Z2038,Z2038⟩,⟨Z2796,Z6680,Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4052 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,(R (R Z4936 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5750,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2982,(R (R Z6931 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4196,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6072,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3081 108),Z7353,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z980,Z4430,Z980,Z980⟩,⟨Z1828,Z5253,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6418,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R (R Z7790 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,Z4679,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z5601,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,Z6732,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4077 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1462 u76 76),(R (R Z4968 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2316 109),(R Z5822 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,Z7045,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z758 80),Z4251,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6132,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3158,Z7522,Z3158,Z3158⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4476,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u108 Z1858 108),Z5310,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2653 u20 20),Z6524,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3498,(R (R Z7848 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1139,Z4536,Z1139,Z1139⟩,⟨(R u102 Z1963 102),Z5494,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2720 113),Z6570,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3854,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1356,(R (R Z4904 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2180,Z5669,Z2180,Z2180⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4105 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5857,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,(R (R Z7144 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4358,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1749 102),Z5125,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2527 49),Z6202,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3260 u128 128),Z7708,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z4583,Z1193,Z1193⟩,⟨Z1987,Z5531,Z1987,Z1987⟩,⟨(R u102 Z2774 102),Z6614,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3879,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1396,(R (R Z4923 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2235,(R Z5727 u103 103),Z2235,Z2235⟩,⟨Z2953,Z6858,Z2953,Z2953⟩⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,⟨(R u93 Z1528 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2396 45),Z6006,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3050,Z7257,Z3050,Z3050⟩⟩,⟨⟨(R Z957 u20 20),Z4402,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1811,Z5216,Z1811,Z1811⟩,⟨Z2574,Z6362,Z2574,Z2574⟩,⟨Z3341,Z7746,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z4648 u103 103),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2048 8),Z5577,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2803,Z6696,Z2803,Z2803⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4062 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1426,(R (R Z4955 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5763 u103 103),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2986,(R (R Z6970 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z695 u16 16),Z4212,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6096,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3092 108),Z7362,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u84 Z1019 84),Z4443,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,(R Z5286 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6432,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,Z7805,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,Z4686,Z1329,Z1329⟩,⟨(R u109 Z2128 109),Z5607,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2839 u103 103),Z6740,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z455,(R (R Z4082 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1473 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z5828 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3003,Z7060,Z3003,Z3003⟩⟩,⟨⟨(R u80 Z807 80),Z4318,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1638 80),(R (R Z5049 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),Z6138,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3182 u64 64),(R (R Z7538 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4490,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1862 108),Z5433,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2661 84),Z6533,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z4547,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1967 102),Z5500,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2743,Z6584,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R Z4909 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2209,(R Z5683 u103 103),Z2209,Z2209⟩,⟨(R (R Z2892 u88 88) u128 128),Z6840,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4109 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1498 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z5866,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3034,Z7149,Z3034,Z3034⟩⟩,⟨⟨(R Z906 u20 20),Z4367,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u102 Z1756 102),Z5143,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3319,(R (R Z7722 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u88 88),(R Z4623 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2000,Z5540,Z2000,Z2000⟩,⟨Z2778,(R (R Z6626 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z308 8),Z3883,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1404,(R (R Z4927 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u108 Z2271 108),Z5734,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2964,(R (R Z6873 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R Z561 u76 76),Z4152,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1532 93),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3056,Z7267,Z3056,Z3056⟩⟩,⟨⟨Z962,Z4410,Z962,Z962⟩,⟨Z1815,Z5230,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3359,(R (R Z7767 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),Z4662,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2067 102),Z5581,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2815,(R (R Z6708 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4067 u12 12) u76 76),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1443,(R (R Z4960 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u45 Z2300 45),Z5772,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,Z6993,Z2990,Z2990⟩⟩,⟨⟨Z724,Z4227,Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),Z6104,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3100 u128 128),Z7372,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4448,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1848,Z5295,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,(R (R Z7814 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z4703,Z1341,Z1341⟩,⟨(R Z2157 u44 44),Z5615,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u24 Z2844 24),Z6756,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z477,(R (R (R Z4090 u12 12) u76 76) u103 103),Z477,Z477⟩,⟨(R u29 Z1477 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z5834 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3011,(R (R Z7094 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4328,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5053 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3207 u128 128),Z7588,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4506,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1885 45),(R Z5456 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2666,Z6540,Z2666,Z2666⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R Z4559 u103 103),Z1148,Z1148⟩,⟨(R u102 Z1971 102),Z5510,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2763 102),Z6596,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1376,(R (R Z4914 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u108 Z2217 108),Z5696,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2927 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4114 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z5976,Z2382,Z2382⟩,⟨Z3041,(R (R Z7169 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z922 84),Z4374,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1773,(R Z5170 u103 103),Z1773,Z1773⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3326,Z7735,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4628 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2030,Z5550,Z2030,Z2030⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨Z340,(R (R Z3899 u12 12) u76 76),Z340,Z340⟩,⟨Z1409,(R (R Z4932 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u108 Z2279 108),Z5744,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2973,(R (R Z6883 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4176,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),Z6060,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7319 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4422,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,Z5241,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6410,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3427,Z7773,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z4668,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5588,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2822,Z6720,Z2822,Z2822⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4072 u12 12) u76 76),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u84 Z1450 84),(R (R Z4964 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2312 45),Z5787,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2994,Z7010,Z2994,Z2994⟩⟩,⟨⟨(R Z748 u16 16),Z4243,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z6120,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7394 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4464,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u108 Z1852 108),Z5300,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2645,Z6504,Z2645,Z2645⟩,⟨Z3491,(R (R Z7839 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1346,Z4716,Z1346,Z1346⟩,⟨(R u108 Z2165 108),Z5638,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u24 Z2853 24),Z6771,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z492,(R (R Z4095 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1486 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z5847,Z2329,Z2329⟩,⟨Z3018,Z7128,Z3018,Z3018⟩⟩,⟨⟨Z830,Z4342,Z830,Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5060,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3232 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z1107 24),Z4516,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1951 102),Z5470,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2671,Z6556,Z2671,Z2671⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,Z4531,Z1127,Z1127⟩,⟨(R u102 Z1960 102),(R Z5486 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2682 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3848,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1353,Z4728,Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z5651,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2872,Z6808,Z2872,Z2872⟩⟩,⟨⟨Z505,(R (R Z4101 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1491 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z5853,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3026,Z7137,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4350,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u38 38),Z5114,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2524 49),Z6192,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3254,(R (R Z7696 u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z4576,Z1167,Z1167⟩,⟨(R u102 Z1976 102),Z5527,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2771,Z6606,Z2771,Z2771⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨Z1393,(R (R Z4919 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u108 Z2223 108),Z5713,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2942,Z6853,Z2942,Z2942⟩⟩,⟨⟨Z554,(R (R Z4120 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z5996,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3047,Z7248,Z3047,Z3047⟩⟩,⟨⟨Z927,(R Z4392 u103 103),Z927,Z927⟩,⟨Z1789,Z5189,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6284,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,Z7743,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z4643 u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2039 8),Z5570,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2797,(R (R Z6686 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4054 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,(R (R Z4952 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5751,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2983,Z6950,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4199,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6080,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3082,Z7354,Z3082,Z3082⟩⟩,⟨⟨Z988,Z4432,Z988,Z988⟩,⟨Z1830,Z5255,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R (R Z7793 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1322,Z4682,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z6737,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4078 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z5823 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R (R Z7052 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z759 80),Z4252,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6133,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3179 u64 64),Z7525,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z4483 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u108 Z1859 108),Z5420,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2654 u20 20),Z6528,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3500,(R (R Z7852 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z4538,Z1140,Z1140⟩,⟨(R u102 Z1964 102),Z5496,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2731,Z6572,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,(R (R Z4906 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2182,Z5670,Z2182,Z2182⟩,⟨(R Z2889 u88 88),Z6831,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4106 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z5858,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3031,Z7146,Z3031,Z3031⟩⟩,⟨⟨Z883,Z4362,Z883,Z883⟩,⟨(R u102 Z1750 102),(R Z5130 u103 103),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2528 49),Z6224,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3261 u128 128),Z7710,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z1194,Z4584,Z1194,Z1194⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨Z2775,Z6616,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u72 72),Z3880,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1400,(R (R Z4924 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2241,(R Z5728 u103 103),Z2241,Z2241⟩,⟨Z2958,Z6859,Z2958,Z2958⟩⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,⟨(R u93 Z1529 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),Z6008,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3051,Z7259,Z3051,Z3051⟩⟩,⟨⟨(R Z958 u20 20),Z4403,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1812 u103 103),Z5217,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z6364,Z2575,Z2575⟩,⟨Z3351,(R (R Z7747 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4651,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u8 Z2049 8),Z5578,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2805,(R (R Z6700 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4063 u12 12) u76 76),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4956 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2297 45),(R Z5764 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z6984,Z2987,Z2987⟩⟩,⟨⟨Z696,Z4216,Z696,Z696⟩,⟨(R u29 Z1567 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6098 u64 64) u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3093,Z7364,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1023 84),Z4444,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1839 u44 44),(R Z5287 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3462,(R (R Z7807 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,Z4687,Z1330,Z1330⟩,⟨Z2133,Z5610,Z2133,Z2133⟩,⟨Z2840,(R (R Z6747 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z459,(R (R Z4083 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1474 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R Z5831 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3005,Z7063,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z813 80),Z4320,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1644 80),(R (R Z5050 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),Z6140,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3183,(R (R Z7545 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1076 93),Z4491,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1864 108),Z5438,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2663 84),Z6534,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),Z4548,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1968 102),Z5503,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2749,Z6586,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R (R Z4910 u12 12) u76 76),Z1368,Z1368⟩,⟨(R Z2210 u44 44),Z5690,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z530,(R (R Z4110 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1499 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5867,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3035,(R (R Z7151 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R Z907 u20 20),Z4368,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,Z5146,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3320,(R (R Z7731 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),(R Z4624 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2001,(R Z5543 u103 103),Z2001,Z2001⟩,⟨(R u102 Z2779 102),(R (R Z6628 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u8 Z309 8),Z3884,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1406,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1406,Z1406⟩,⟨(R u108 Z2273 108),Z5735,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2965,(R (R Z6877 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),(R Z4160 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z6030,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3061,(R (R Z7271 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u84 Z967 84),Z4414,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1817 u103 103),Z5231,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3399,Z7770,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z4663,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2068 102),Z5582,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2817,(R (R Z6709 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4068 u12 12) u76 76),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u84 Z1444 84),(R (R Z4961 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2302 45),Z5779,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2991,Z7001,Z2991,Z2991⟩⟩,⟨⟨(R Z745 u16 16),Z4231,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6108,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7375,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1030 84),Z4458,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u108 Z1849 108),Z5296,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2617 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3467,(R (R Z7816 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1343,Z4704,Z1343,Z1343⟩,⟨(R Z2158 u44 44),(R Z5627 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2846,(R (R Z6763 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z478,(R (R (R Z4091 u12 12) u76 76) u103 103),Z478,Z478⟩,⟨(R u29 Z1483 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),(R Z5835 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3012,(R (R Z7106 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4332,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5054 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3208 u128 128),Z7589,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1091,Z4508,Z1091,Z1091⟩,⟨(R u45 Z1886 45),Z5457,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u84 Z2667 84),Z6548,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1154 24),(R Z4560 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1972 102),Z5516,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2764,(R (R Z6597 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z249 8),Z3868,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1380,(R (R Z4915 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u108 Z2218 108),Z5698,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2928 113),Z6848,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4115 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z5978,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,(R (R Z7171 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z923 84),Z4378,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1782,Z5176,Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z6262,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,Z7738,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1205 24),(R Z4635 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2035,(R Z5560 u103 103),Z2035,Z2035⟩,⟨Z2789,(R (R Z6670 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z343,Z3946,Z343,Z343⟩,⟨Z1410,(R (R Z4933 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u108 Z2280 108),Z5746,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2976,Z6890,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4180,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R Z5018 u12 12) u76 76),Z1553,Z1553⟩,⟨(R Z2433 u103 103),Z6064,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7323,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4423,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,Z5244,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3428,(R (R Z7775 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),Z4671,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨Z2828,Z6721,Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4074 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1452,(R (R Z4965 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u109 Z2313 109),Z5788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2995,Z7011,Z2995,Z2995⟩⟩,⟨⟨Z750,Z4244,Z750,Z750⟩,⟨(R u93 Z1591 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6126,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7396 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4466,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u108 Z1853 108),Z5301,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2650 u20 20),Z6512,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3493,(R (R Z7841 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z4719,Z1347,Z1347⟩,⟨(R u108 Z2166 108),Z5643,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u24 Z2856 24),(R (R Z6778 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z495,(R (R Z4096 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1487 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z5848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3020,Z7129,Z3020,Z3020⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4343,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3233 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4523 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1953 102),Z5472,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u84 Z2672 84),Z6560,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,Z4534,Z1128,Z1128⟩,⟨(R u102 Z1961 102),Z5492,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2708 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3849,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1354,Z4730,Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z5658,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2878,Z6809,Z2878,Z2878⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4103 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5854,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3028,Z7139,Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5115,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3258 u128 128),Z7697,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z4578,Z1186,Z1186⟩,⟨Z1983,Z5528,Z1983,Z1983⟩,⟨(R u102 Z2772 102),Z6608,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3877,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1394,(R (R Z4920 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z5714,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2946,(R (R Z6855 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z555,Z4124,Z555,Z555⟩,⟨(R u29 Z1510 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),Z5998,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3048,Z7249,Z3048,Z3048⟩⟩,⟨⟨Z934,Z4396,Z934,Z934⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨(R u113 Z2557 113),Z6288,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z7744,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1216 24),(R Z4644 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2040 8),Z5572,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2801,(R (R Z6688 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4055 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1417,(R (R Z4953 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5752,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2984,(R (R Z6958 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z671,Z4200,Z671,Z671⟩,⟨(R u29 Z1564 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6088,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u108 Z3086 108),Z7356,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4440 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5263,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R (R Z7795 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1323,Z4683,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5605,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),Z6738,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4079 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z5824 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3000,Z7058,Z3000,Z3000⟩⟩,⟨⟨Z776,Z4314,Z776,Z776⟩,⟨Z1606,(R (R Z5047 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6134,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3180 u64 64),Z7533,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1042,(R Z4484 u103 103),Z1042,Z1042⟩,⟨Z1860,Z5426,Z1860,Z1860⟩,⟨Z2659,(R (R Z6529 u64 64) u128 128),Z2659,Z2659⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z4539,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1965 102),Z5498,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3856,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R (R Z4907 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2187,Z5671,Z2187,Z2187⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4107 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5859,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3032,Z7147,Z3032,Z3032⟩⟩,⟨⟨(R Z904 u20 20),Z4364,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u102 Z1751 102),Z5133,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2529 49),Z6228,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,(R (R Z7711 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),Z4586,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1998,Z5537,Z1998,Z1998⟩,⟨(R u102 Z2776 102),Z6620,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1401,(R (R Z4925 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u108 Z2269 108),(R Z5729 u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2959,Z6860,Z2959,Z2959⟩⟩,⟨⟨(R Z559 u76 76),Z4140,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1530 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z6014,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3052,(R (R Z7264 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z959 u20 20),Z4406,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1813 u103 103),Z5223,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z6368,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,Z7756,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,Z4659,Z1254,Z1254⟩,⟨(R u8 Z2050 8),Z5579,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2807,Z6704,Z2807,Z2807⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4064 u12 12) u76 76),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1440,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R Z5766 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2988,Z6990,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z708 80),(R Z4223 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R (R Z6100 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u108 Z3094 108),(R (R Z7369 u64 64) u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u84 Z1024 84),Z4446,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1846 108),(R Z5288 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,Z7809,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,Z4688,Z1335,Z1335⟩,⟨Z2136,Z5613,Z2136,Z2136⟩,⟨Z2841,Z6754,Z2841,Z2841⟩⟩,⟨⟨Z465,(R (R Z4084 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1475 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z5832 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,Z7066,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z819 80),Z4322,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5051 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3205 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4502,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z5448,Z1867,Z1867⟩,⟨(R u84 Z2664 84),Z6536,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,Z4551,Z1146,Z1146⟩,⟨(R u102 Z1969 102),Z5505,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2757 u38 38),Z6588,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R (R Z4911 u12 12) u76 76),Z1369,Z1369⟩,⟨(R Z2211 u44 44),Z5693,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2916,Z6843,Z2916,Z2916⟩⟩,⟨⟨Z531,(R (R Z4111 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1501 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5869,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3037,(R (R Z7162 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u84 Z920 84),Z4370,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,(R Z5168 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6254,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3323,(R (R Z7732 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),(R Z4626 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2002,Z5547,Z2002,Z2002⟩,⟨(R u102 Z2780 102),Z6656,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u8 Z310 8),Z3885,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1407,(R (R Z4930 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u108 Z2274 108),Z5736,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2968,(R (R Z6880 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z563 u76 76),Z4163,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6032,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3067,(R (R Z7282 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z968 84),Z4415,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1818,Z5232,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3413,Z7771,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨(R u93 Z1287 93),Z4666,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2070 102),Z5583,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2818,(R (R Z6712 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4070 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1446,(R (R Z4962 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u45 Z2303 45),Z5783,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2992,Z7004,Z2992,Z2992⟩⟩,⟨⟨(R Z746 u16 16),Z4232,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7376 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1031 84),Z4460,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,Z5298,Z1850,Z1850⟩,⟨Z2626,Z6496,Z2626,Z2626⟩,⟨Z3488,(R (R Z7817 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,Z4707,Z1344,Z1344⟩,⟨(R Z2159 u44 44),(R Z5628 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u24 Z2847 24),Z6766,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z5844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3016,Z7120,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4338 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5055 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6160,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3209,(R (R Z7596 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z1095,Z4510,Z1095,Z1095⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5465 u103 103),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u84 Z2669 84),Z6552,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1155 24),Z4563,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1973 102),Z5522,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2768 102),(R (R Z6598 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u8 Z261 8),Z3873,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1382,(R (R Z4916 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u108 Z2219 108),Z5699,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4116 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1506 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z5990,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3043,(R (R Z7172 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z924 84),Z4379,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1783,Z5177,Z1783,Z1783⟩,⟨(R u113 Z2553 113),Z6264,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z4636 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2036,(R Z5561 u103 103),Z2036,Z2036⟩,⟨Z2793,(R (R Z6672 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4050 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1411,(R (R Z4934 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u108 Z2282 108),Z5747,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2978,Z6893,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4184,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7331 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4424,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,Z5245,Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6414,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3430,Z7784,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,Z4672,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6723,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4075 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1454 84),(R (R Z4966 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2314 109),(R Z5819 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,(R (R Z7015 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z755 80),Z4247,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6128,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7397 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4468,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1854,Z5302,Z1854,Z1854⟩,⟨(R Z2651 u20 20),Z6516,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3495,(R (R Z7842 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z4722,Z1348,Z1348⟩,⟨Z2171,Z5644,Z2171,Z2171⟩,⟨(R u24 Z2859 24),Z6796,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z502,(R (R Z4098 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1488 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5849,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3021,Z7131,Z3021,Z3021⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4344,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6172,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3234 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 Z1111 24),(R Z4524 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1954 102),(R Z5481 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u84 Z2673 84),Z6562,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1131,Z4535,Z1131,Z1131⟩,⟨(R u102 Z1962 102),Z5493,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2719 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3852,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1355,Z4732,Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z5666,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2887 u128 128),Z6810,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4104 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5856,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3029,Z7140,Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u38 38),Z5122,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2526 49),Z6200,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3259 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,Z4580,Z1190,Z1190⟩,⟨Z1984,Z5529,Z1984,Z1984⟩,⟨Z2773,Z6612,Z2773,Z2773⟩⟩,⟨⟨(R u102 Z292 102),Z3878,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1395,(R (R Z4922 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u108 Z2225 108),(R Z5725 u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2947,Z6857,Z2947,Z2947⟩⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,⟨(R u93 Z1527 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6000,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3049,Z7251,Z3049,Z3049⟩⟩,⟨⟨Z936,Z4399,Z936,Z936⟩,⟨Z1799,Z5191,Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,Z7745,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z4647 u103 103),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2047,Z5575,Z2047,Z2047⟩,⟨Z2802,Z6692,Z2802,Z2802⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4056 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1420,(R (R Z4954 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5761 u103 103),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2985,Z6963,Z2985,Z2985⟩⟩,⟨⟨(R Z694 u16 16),Z4211,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6092,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3088 108),(R (R Z7361 u64 64) u128 128),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u84 Z1018 84),Z4442,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,Z5273,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R (R Z7796 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z4684,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5606,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),Z6739,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4080 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z5826 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3002,Z7059,Z3002,Z3002⟩⟩,⟨⟨(R u80 Z806 80),Z4316,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5048 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6136,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3181 u64 64),Z7534,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4487,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1861 108),Z5427,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2660,(R (R Z6532 u64 64) u128 128),Z2660,Z2660⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z4543,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1966 102),Z5499,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2736,Z6580,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z226 65),Z3857,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R (R Z4908 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2189,(R Z5682 u103 103),Z2189,Z2189⟩,⟨(R (R Z2891 u88 88) u128 128),Z6839,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4108 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1497 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z5864,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3033,Z7148,Z3033,Z3033⟩⟩,⟨⟨(R Z905 u20 20),Z4366,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u102 Z1755 102),Z5135,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2530 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,Z7720,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u88 88),Z4588,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1999,Z5539,Z1999,Z1999⟩,⟨(R u102 Z2777 102),Z6624,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u8 Z307 8),Z3882,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1402,(R (R Z4926 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u108 Z2270 108),(R Z5730 u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2962,(R (R Z6862 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z560 u76 76),Z4148,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3054,Z7266,Z3054,Z3054⟩⟩,⟨⟨(R Z960 u20 20),Z4407,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1814 u103 103),Z5229,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z6380,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3357,(R (R Z7758 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),Z4660,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2051 u38 38),Z5580,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2810,(R (R Z6706 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4066 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u84 Z1441 84),(R (R Z4959 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),(R Z5767 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R (R Z6991 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z722,(R Z4224 u103 103),Z722,Z722⟩,⟨(R u29 Z1569 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6102,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3098 108),Z7371,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u84 Z1025 84),Z4447,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,(R Z5289 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6440,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3464,(R (R Z7811 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,Z4691,Z1336,Z1336⟩,⟨Z2156,Z5614,Z2156,Z2156⟩,⟨Z2843,Z6755,Z2843,Z2843⟩⟩,⟨⟨Z476,(R (R (R Z4089 u12 12) u76 76) u103 103),Z476,Z476⟩,⟨(R u29 Z1476 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),(R Z5833 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R (R Z7067 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4326,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1659,(R (R Z5052 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3206 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4504,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨Z2665,Z6538,Z2665,Z2665⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),Z4552,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1970 102),Z5507,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2762,Z6592,Z2762,Z2762⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1370,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1370,Z1370⟩,⟨(R Z2212 u44 44),Z5694,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2921 113),Z6845,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4112 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1503 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z5954,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3038,(R (R Z7166 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z921 84),Z4372,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1770,(R Z5169 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z6256,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,Z7733,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1203 24),(R Z4627 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2003,Z5548,Z2003,Z2003⟩,⟨Z2782,Z6660,Z2782,Z2782⟩⟩,⟨⟨Z320,Z3886,Z320,Z320⟩,⟨Z1408,(R (R Z4931 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u108 Z2276 108),Z5743,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2970,(R (R Z6882 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z564,Z4164,Z564,Z564⟩,⟨(R u93 Z1535 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6040,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3074 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4416,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1819,Z5240,Z1819,Z1819⟩,⟨(R u49 Z2587 49),Z6408,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3417,Z7772,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u93 Z1292 93),Z4667,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z5586,Z2073,Z2073⟩,⟨Z2820,Z6713,Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4071 u12 12) u76 76),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u84 Z1448 84),(R (R Z4963 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2306 45),Z5785,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2993,(R (R Z7008 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z747 u16 16),Z4240,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z6118,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7387 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z1035 84),Z4462,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1851,Z5299,Z1851,Z1851⟩,⟨Z2628,Z6500,Z2628,Z2628⟩,⟨Z3489,(R (R Z7836 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,Z4715,Z1345,Z1345⟩,⟨(R u108 Z2164 108),Z5633,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2852,Z6770,Z2852,Z2852⟩⟩,⟨⟨Z491,(R (R Z4094 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1485 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5845,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3017,(R (R Z7127 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4340 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5056 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6164,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3211,Z7597,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z1096 24),Z4512,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5469,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u84 Z2670 84),Z6554,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1158 24),Z4564,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1974 102),(R Z5524 u103 103),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2769,(R (R Z6599 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1383,(R (R Z4917 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u108 Z2220 108),Z5701,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2934 113),Z6851,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,(R (R Z4118 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1507 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5992,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,(R (R Z7187 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z925 84),Z4382,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1784,Z5184,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3331,(R (R Z7740 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1210 24),(R Z4639 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u8 Z2037 8),(R Z5562 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2795,Z6676,Z2795,Z2795⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4051 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1412,(R (R Z4935 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u108 Z2285 108),Z5748,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2979,(R (R Z6900 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4188,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6070,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3080,(R (R Z7352 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z979,Z4427,Z979,Z979⟩,⟨Z1825,Z5252,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3451,(R (R Z7786 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z4675,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5595,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),(R (R Z6730 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4076 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1457 84),(R (R Z4967 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2315 109),(R Z5821 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,(R (R Z7033 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z757 80),Z4248,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6130,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7521 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1039 84),Z4472,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z1855 108),Z5303,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2652 u20 20),Z6520,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3496,(R (R Z7845 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,⟨Z1349,Z4724,Z1349,Z1349⟩,⟨(R u108 Z2174 108),Z5645,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2867,Z6797,Z2867,Z2867⟩⟩,⟨⟨Z503,(R (R Z4099 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1489 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5851,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3023,Z7133,Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4346,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5111,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6180,Z2522,Z2522⟩,⟨(R Z3235 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1114,Z4527,Z1114,Z1114⟩,⟨(R u102 Z1956 102),(R Z5483 u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u84 Z2674 84),Z6564,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32522 ok32522)
