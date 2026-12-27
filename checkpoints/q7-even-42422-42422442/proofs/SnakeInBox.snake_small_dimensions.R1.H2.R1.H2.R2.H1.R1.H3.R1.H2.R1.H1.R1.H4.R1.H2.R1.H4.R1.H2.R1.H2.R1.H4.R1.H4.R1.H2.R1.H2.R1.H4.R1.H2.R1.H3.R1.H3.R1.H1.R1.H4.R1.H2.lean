import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s43775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 1098955282677694476) (lf 57349)) (node (lf 88859811120682653817520134) (lf 878297596391964716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505150469) (lf 9297978755151535980574) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986815079) (lf 891797947766325260) (lf 7986815079) (lf 7986815079))) (node (node (lf 13355901063) (lf 3211591) (lf 140748494929956) (lf 13355901063)) (node (lf 7315234829) (lf 1144013272338382900) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 9371864816135868874792) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 1130537656955863062) (lf 8523735147) (lf 8523735147))) (node (node (lf 96216999387271) (lf 3416479) (lf 1099008059235991640) (lf 96216999387271)) (node (lf 64324987297813) (lf 1135043456478969976) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973368855) (lf 9371765740242601426990) (lf 5973368855) (lf 5973368855)) (node (lf 9298276040562678857908) (lf 936856485035114564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220745) (lf 878294296917508126) (lf 1220745) (lf 1220745)) (node (lf 1564827) (lf 1135007171320184886) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 9298113881832055013440) (lf 2089183) (lf 2089183)) (node (lf 141304224719085) (lf 1099005862830047336) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3408159) (lf 9076861015148939018260) (lf 1597575)) (node (lf 2751782949) (lf 1008900880973979692) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 85221681070094) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520453) (lf 3359063) (lf 1044942872669356088) (lf 11342520453)) (node (lf 3154468879) (lf 1135014320695902262) (lf 3154468879) (lf 3154468879)) (node (lf 14966907023) (lf 9297942734051098345516) (lf 14966907023) (lf 14966907023)) (node (lf 909393) (lf 1130533259848810532) (lf 909393) (lf 909393))) (node (node (lf 114908697059465) (lf 107212988088350) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 954849992085504030) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 9150593962542034059310) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 140750642700356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14966579351) (lf 954870333990141982) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 1144030863249358932) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 9372081013107238862932) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 1130538762373087342) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 1044917583902081046) (lf 4630683653)) (node (lf 7046897705) (lf 918841538044854318) (lf 7046897705) (lf 7046897705)) (node (lf 114362498449544) (lf 9371720700947792756776) (lf 114362498449544) (lf 114362498449544)) (node (lf 7315742795) (lf 747682760227078164) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3490145) (lf 7674737355146901635140) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1135014321366990912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712273) (lf 7527136367765052981292) (lf 1712273) (lf 1712273)) (node (lf 68727329415221) (lf 91269867700262) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556941843) (lf 100066498052150) (lf 3556941843) (lf 3556941843)) (node (lf 1107989974220161174) (lf 783720902826508332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 9371810779537410097204) (lf 2056403) (lf 2056403)) (node (lf 66528440164409) (lf 140750776918086) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 417827) (lf 810740295393411107) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 9297915704756752678942) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 891797947497889800) (lf 1990887) (lf 1990887)) (node (lf 141304224751809) (lf 747672310840082440) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1098968476816965668) (lf 2617319431)) (node (lf 7181033515) (lf 864790088797028387) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710789) (lf 7527091329569755938856) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389500973) (lf 1130538756333289492) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 3178869) (lf 9076843028238220197958) (lf 774698310208405636)) (node (lf 7717953587) (lf 1144026463994478659) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610133) (lf 9371954890327439704108) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 114359611818040) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080563219) (lf 123154966773827) (lf 2080563219) (lf 2080563219)) (node (lf 11511308769138242404392) (lf 1116988374764159022) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101305045) (lf 8265060179407863906358) (lf 15101305045) (lf 15101305045)) (node (lf 140754200477940) (lf 138004279394392) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 125905424130181) (lf 954855485616971816) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 7822203200455068467230) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1130537656016338952) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 140746615881736) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 1153012773601722382) (lf 548871)) (node (lf 100616656707719) (lf 819749693805658147) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940565910645915652) (lf 8265006123018195828766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 1044920335097200652) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188972292462395396) (lf 3162443) (lf 9076897052742051069988) (lf 1188972292462395396)) (node (lf 130303739125901) (lf 918834390481076278) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 9298167911833444024360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 90170355810340) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938911371) (lf 3539325) (lf 140753863868504) (lf 96217938911371)) (node (lf 103915996881045) (lf 1144050653250650179) (lf 103915996881045) (lf 103915996881045)) (node (lf 5570617367) (lf 9150449847353957941294) (lf 5570617367) (lf 5570617367)) (node (lf 8523817079) (lf 1044942876092203076) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 783715955963707422) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1008911879311720512) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 9371954901322555981888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527069) (lf 140753058619496) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3522847) (lf 738672808166719510) (lf 1335443)) (node (lf 2751782921) (lf 1135001675037114412) (lf 2751782921) (lf 2751782921)) (node (lf 15503777927) (lf 9298275992726942973982) (lf 15503777927) (lf 15503777927)) (node (lf 8121032745) (lf 85221681332238) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187977) (lf 3539287) (lf 140750776483896) (lf 1187977)) (node (lf 7449468943) (lf 918839882200670272) (lf 7449468943) (lf 7449468943)) (node (lf 999913480043151502) (lf 7822230229749414133804) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 860241) (lf 1107975678689460260) (lf 860241) (lf 860241))) (node (node (lf 14026940557) (lf 94568939913260) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1144001176435408926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 9372080992216517935150) (lf 778315) (lf 778315)) (node (lf 1144050661371822310) (lf 108862053744710) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1581215) (lf 1116979577060089886) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 1135043455203901560) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 698134917183275016) (lf 843843) (lf 843843)) (node (lf 9445881521099734106334) (lf 140753863925876) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 9076897045045469675542) (lf 11074084997)) (node (lf 128104447402149) (lf 1008901980485607470) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557309071496) (lf 8264925063722461151272) (lf 127557309071496) (lf 127557309071496)) (node (lf 16040960235) (lf 1130511268542185492) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489035) (lf 3195235) (lf 8781587035567761784900) (lf 5167489035)) (node (lf 385069) (lf 1144021520621748288) (lf 385069) (lf 385069)) (node (lf 1728595) (lf 9298023798844391161900) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1062940781927301158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704687637) (lf 105564056191040) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 918828891647868972) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 9150593965840568942644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66527500640313) (lf 1044949473161969744) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1466531) (lf 819747494782369827) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 6715389548831227346974) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1130517864806744072) (lf 1925315) (lf 1925315)) (node (lf 9482770506747171569856) (lf 936823494652919816) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 8560172045895129923620) (lf 4764852231)) (node (lf 15772000427) (lf 918833290969448500) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 9297978760649094119464) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 85222217941014) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 3309941) (lf 1062963868517204048) (lf 918828891447050372)) (node (lf 12282388627) (lf 1117009263874179139) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 7084360467899201519662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205973) (lf 127553751547960) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256632915856606773254) (lf 136349106503747) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1007677) (lf 864790094165835828) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 9298113876334496874550) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 138004682096728) (lf 1024123) (lf 1024123))) (node (node (lf 6641602578041397330052) (lf 1008898681950724136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 9371729702649489375262) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 140746616168456) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1153052356020912142) (lf 1106053)) (node (lf 127005875364007) (lf 918828892922937388) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931077) (lf 7822338308443889827870) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 1071941932861472780) (lf 16040927463) (lf 16040927463))) (node (node (lf 145138219294726) (lf 3457357) (lf 1098969576328593446) (lf 145138219294726)) (node (lf 130304812884109) (lf 1008906378532012067) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 9372080988917983051816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 891802896575283236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 3441023) (lf 1153056760107286632) (lf 10671480967)) (node (lf 1098981675319574692) (lf 1144052856904466556) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12617996333166321254422) (lf 8265060175009817395246) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 8523800691) (lf 1071964473856475204) (lf 8523800691) (lf 8523800691))) (node (node (lf 156136825651212) (lf 819744752982736926) (lf 156136825651212) (lf 156136825651212)) (node (lf 9224227824150015983770) (lf 954875280852942924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 9298113888429124780108) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445872513900345000124) (lf 1099008061853302892) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3309861) (lf 82469278122006) (lf 872488965)) (node (lf 57727112241161) (lf 1144021519279570988) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077639) (lf 6641602578033813061672) (lf 15638077639) (lf 15638077639)) (node (lf 15638257833) (lf 1062934733740933134) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 3391835) (lf 17180590136) (lf 1006739467)) (node (lf 131403384971431) (lf 1008911876090232867) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770662473870) (lf 9371756731943835041836) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662547) (lf 91269867438118) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 95668451541038) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 819747500822282280) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 9150404814656219037748) (lf 1810635) (lf 1810635)) (node (lf 1144050661371723958) (lf 1062958374113345606) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1581201) (lf 1135014319085289502) (lf 1581201) (lf 1581201)) (node (lf 16980091061) (lf 6420223629252828135454) (lf 16980091061) (lf 16980091061)) (node (lf 548899) (lf 738675560167014408) (lf 548899) (lf 548899)) (node (lf 9408965512754617893054) (lf 6125057697579801018376) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 127554691580068) (lf 1116999921649516590) (lf 127554691580068) (lf 127554691580068)) (node (lf 12175328511995280900106) (lf 6715425583125804515368) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 137998642118676) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 140750642413636) (lf 9887797121270128132100)) (node (lf 4362444841) (lf 1008918477656555596) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 9150503889449974857772) (lf 16309182611) (lf 16309182611)) (node (lf 112434676557187077582389300) (lf 1107976778201088038) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 117110136283283) (lf 112159850332227) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 1135001673762045996) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 9372062981116543303732) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 1071971070926241872) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88255274378863047984037892) (lf 864783498371137576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 8264916051025648255006) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1044909888595886088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 140746615619592) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 936838888352776228) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1008905279020367907) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 8265006128515753967656) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 891797948437413910) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750407) (lf 3309943) (lf 8781695128555888640080) (lf 25840603750407)) (node (lf 1482805) (lf 1144030862041055299) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 9150395804158429397038) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 130852286480440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282224791) (lf 138548129792067) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751533025017898) (lf 1116991673299042356) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794719) (lf 9372080996614564446262) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 138005219033176) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 1134999476013858856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 8264952079822667284510) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 666609718919331852) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1153011673955860492) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 8560027921910960783380) (lf 1597573)) (node (lf 8486285992611741450374) (lf 954857689941966892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 9371864810638310735902) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 140747891376140) (lf 16577847527) (lf 16577847527))) (node (node (lf 11342520455) (lf 3375445) (lf 9076861025044543668262) (lf 11342520455)) (node (lf 1062952877763674252) (lf 1116992771199623222) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730767) (lf 7527055302971760164908) (lf 16040730767) (lf 16040730767)) (node (lf 7449976937) (lf 90170356072484) (lf 7449976937) (lf 7449976937))) (node (node (lf 79724190736521) (lf 98966985793588) (lf 1153056760375722092) (lf 79724190736521)) (node (lf 1098981675319459988) (lf 810734804009386014) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901717) (lf 8265096203806836424750) (lf 8120901717) (lf 8120901717)) (node (lf 113039213253971786519593014) (lf 1107993270875504708) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1288081174635470870) (lf 918821190502998046) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 532541) (lf 1144026465202847820) (lf 532541) (lf 532541)) (node (lf 15101305041) (lf 9372062994310682837068) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902529118) (lf 140753327317100) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 8560181045397803286550) (lf 1409392645)) (node (lf 31338833158153) (lf 864786790262095907) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027366537) (lf 7822194198753371848744) (lf 14027366537) (lf 14027366537)) (node (lf 16712016041) (lf 1107970730014720014) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 3375457) (lf 1108015258624950328) (lf 9597722763)) (node (lf 855780147877691534) (lf 1116998268757762112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712333) (lf 8264961094718503436332) (lf 1712333) (lf 1712333)) (node (lf 16309182643) (lf 891803996086911014) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 98966986424372) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 1008898685172187176) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 7822284277342989189172) (lf 1827019) (lf 1827019)) (node (lf 66528440393817) (lf 1098987171132375110) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1335331) (lf 774711505823563816) (lf 1335331) (lf 1335331)) (node (lf 4362592311) (lf 7527028273677414498334) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 85221278416904) (lf 1990885) (lf 1990885)) (node (lf 141304358969569) (lf 8560027915313891016712) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 936838887815708708) (lf 7231862348606289805445)) (node (lf 127554691563656) (lf 1144009971319816227) (lf 127554691563656) (lf 127554691563656)) (node (lf 1925323) (lf 8264952085320225423400) (lf 1925323) (lf 1925323)) (node (lf 7315742797) (lf 1130533258775068692) (lf 7315742797) (lf 7315742797))) (node (node (lf 95117487743109) (lf 3285391) (lf 8707800060372300988486) (lf 95117487743109)) (node (lf 1369129474180087848) (lf 1117004870861127756) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 46734814781461) (lf 9298113870836938735660) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 107762541953080) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283269) (lf 116557896908867) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 864786795630952494) (lf 66524279119913) (lf 66524279119913)) (node (lf 761941) (lf 8265006136212335362102) (lf 761941) (lf 761941)) (node (lf 141303956300009) (lf 1130538760359821392) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 95119098552453) (lf 918826688061136936) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 6641611579735509680158) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1071941932593037320) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 1153035862943596552) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 9002947946860493013028) (lf 10134610055)) (node (lf 24741897609229) (lf 1116991671687995444) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 7822338313941447966760) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1044920335768289302) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1215997190170861578) (lf 3187075) (lf 1153056758496673872) (lf 1215997190170861578)) (node (lf 64324987412501) (lf 1135030262339436640) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 7822239238048180518958) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513076) (lf 135250333057080) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 819742003734659206) (lf 139647641436227) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 918834389206007862) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 9298077853035035983936) (lf 778271) (lf 778271)) (node (lf 14020088513050675347516) (lf 1062977065811017832) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 30239724199943) (lf 1144021519011135528) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 7084369466302363254814) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 747682759690207244) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 8560226075896518934540) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 140746884317196) (lf 90117)) (node (lf 100617059377319) (lf 810742494416699427) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565911115702338) (lf 9371765731446508404766) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 936833944040112140) (lf 7047274567) (lf 7047274567))) (node (node (lf 13356032135) (lf 3227975) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 59926403915789) (lf 1144021519816441908) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9298113868637915480104) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 1107970730551590934) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956871) (lf 3441021) (lf 1108015258624950360) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 1135043453861691459) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986683975) (lf 7527136368864564609070) (lf 7986683975) (lf 7986683975)) (node (lf 2023543) (lf 1130517868833275972) (lf 2023543) (lf 2023543))) (node (node (lf 10067542152) (lf 774708756708950046) (lf 10067542152) (lf 10067542152)) (node (lf 2056383) (lf 1144014370574942262) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 9371900858127027437632) (lf 1826975) (lf 1826975)) (node (lf 141304224719037) (lf 1130537662458789992) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3440927) (lf 1153055654958497812) (lf 1204363)) (node (lf 31338833174565) (lf 1116987273641295907) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468229558381068294) (lf 9150593953745941037086) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15503777959) (lf 882790748645785614) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122437) (lf 3408215) (lf 108857557303352) (lf 1122437)) (node (lf 7449468971) (lf 1144014371850010678) (lf 7449468971) (lf 7449468971)) (node (lf 16040648847) (lf 9371729710346070769708) (lf 16040648847) (lf 16040648847)) (node (lf 7315726417) (lf 1071946881670430756) (lf 7315726417) (lf 7315726417))) (node (node (lf 14026940559) (lf 92369916657704) (lf 14026940559) (lf 14026940559)) (node (lf 65424633258007) (lf 1008893187614048286) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 9298167915131978907694) (lf 761939) (lf 761939)) (node (lf 136905775440055) (lf 140754334285892) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12819095695) (lf 1008895937332641822) (lf 12819095695) (lf 12819095695)) (node (lf 499757) (lf 1117015862554853472) (lf 499757) (lf 499757)) (node (lf 942181) (lf 9298276029010826690656) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 140753461534830) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 1098960780235833366) (lf 4630814725)) (node (lf 7046766601) (lf 954858789453594670) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476048404616) (lf 6715398561528040243240) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315742763) (lf 1130494775867523092) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 891820484265033796) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1144019866924613667) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 7822284272944942678060) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867093) (lf 137999850078246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704425491) (lf 100065222352950) (lf 5704425491) (lf 5704425491)) (node (lf 1107986125593821334) (lf 810742500590780460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 8265060178308352278580) (lf 1728667) (lf 1728667)) (node (lf 66528306077785) (lf 140754334302278) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1351843) (lf 810740302842593320) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 9371702681051725103134) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 891787501265010696) (lf 1892547) (lf 1892547)) (node (lf 141304224555201) (lf 8560036922513145774088) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 1107975676205924388) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 864790095440904244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 7822239234749645635624) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 738675561106538518) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 3195253) (lf 1153049061244076102) (lf 918813498284261508)) (node (lf 12282405043) (lf 1144026468625399884) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 9298276000423524368428) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 138002668585016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30238650327047) (lf 123158389719136) (lf 30238650327047) (lf 30238650327047)) (node (lf 11511308769138242388008) (lf 1135002773273673774) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101305037) (lf 9150503894947532996662) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437736) (lf 129752774836312) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99517413499013) (lf 954870334661230632) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 8264925058224903012382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1107970729612066824) (lf 7852564549) (lf 7852564549)) (node (lf 3416479) (lf 1153049057083326472) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 140747018272782) (lf 548875)) (node (lf 127005875314855) (lf 819749701120606252) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 9150449838557864919070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1130531059214909452) (lf 7986798663) (lf 7986798663))) (node (node (lf 145136138895364) (lf 3293515) (lf 1153055656032239652) (lf 145136138895364)) (node (lf 103915460010125) (lf 918834384642531382) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9371954888128416448552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 137999715598372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671480971) (lf 3359103) (lf 8781713156148537688168) (lf 10671480971)) (node (lf 134702859460773) (lf 1144050657881211000) (lf 134702859460773) (lf 134702859460773)) (node (lf 7986634775) (lf 9298023799943902789678) (lf 7986634775) (lf 7986634775)) (node (lf 69827109511223) (lf 1130531062973005892) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 156134677839884) (lf 783713201077731358) (lf 156134677839884) (lf 156134677839884)) (node (lf 1400987) (lf 1116998270368809024) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 9298276011418640646208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527037) (lf 140754334580840) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3178789) (lf 8560027923010472411158) (lf 1597587)) (node (lf 7046766631) (lf 1135014320024813612) (lf 7046766631) (lf 7046766631)) (node (lf 14027382981) (lf 9372062969021915398174) (lf 14027382981) (lf 14027382981)) (node (lf 13282196222757368004648) (lf 137998239465486) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342585993) (lf 3211609) (lf 127550328864824) (lf 11342585993)) (node (lf 25841409253391) (lf 954868679756480547) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071971074081079438) (lf 8264952087519248678956) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657385143260479568) (lf 1130538757407031332) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14026940553) (lf 94567664214060) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 774711504548495400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844770111562) (lf 7084369478396991160372) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968363702) (lf 138001997561926) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1843359) (lf 1116999920575774750) (lf 1843359) (lf 1843359)) (node (lf 12953559213) (lf 1144050654458658936) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 698136016694919176) (lf 843811) (lf 843811)) (node (lf 9445881521099734106302) (lf 140754334679156) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 747687701855387684) (lf 13221568645)) (node (lf 128104447402121) (lf 1116988373152940067) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9150368779262130241576) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 891797948303196180) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020005381) (lf 3260771) (lf 9002947964452679057476) (lf 3020005381)) (node (lf 4362461225) (lf 954875282128011340) (lf 4362461225) (lf 4362461225)) (node (lf 696403) (lf 9371810775139363586092) (lf 696403) (lf 696403)) (node (lf 68727329300533) (lf 1130533259983028262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981059645083369476) (lf 105562780491840) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 954857688666898476) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 9298167918430513791028) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 1130531063778312272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 819747502097350696) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 7084324430306089467934) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 85221278679048) (lf 1925283) (lf 1925283)) (node (lf 1157564759124213952) (lf 74772696727560) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 7674737337554715590692) (lf 2617434119)) (node (lf 11745452171) (lf 918833285130903604) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 9371765736944066543656) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 137998776074262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401540) (lf 3342709) (lf 1107999865461997648) (lf 918828891648401540)) (node (lf 16308953267) (lf 1135023665269669972) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 7527082325669036064814) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205941) (lf 138004279394360) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546515) (lf 136352529252472) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 918833289694380084) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 9150593966940080570422) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 134148673929304) (lf 1040507) (lf 1040507))) (node (node (lf 8412526040113757855906) (lf 1116985077504344104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 6715425577628246376478) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 140754333794312) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 666609716570521612) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 6125057704176870785044) (lf 1138821)) (node (lf 127005338427527) (lf 918828887084392492) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369674949) (lf 8265060166213724373022) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 1130534357749841932) (lf 16577798375) (lf 16577798375))) (node (node (lf 145138219294724) (lf 3490125) (lf 140748628885542) (lf 145138219294724)) (node (lf 846771849111306380) (lf 1008906383028650038) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730823) (lf 6641611587432091074604) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 1130512369127571492) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3506559) (lf 9076870070726705397868) (lf 11745222791)) (node (lf 1098981675319574676) (lf 756691608480841758) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104422856315781142) (lf 9150503890549486485550) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 69826975260727) (lf 1130534361507938372) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1279072875734794252) (lf 819741998096760862) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1548349) (lf 1008918476381487180) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 9150593979034708475980) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513899808129212) (lf 1130537662727225452) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1044917583901818902) (lf 1409359877)) (node (lf 3825541157) (lf 810743593928343587) (lf 3825541157) (lf 3825541157)) (node (lf 14027382921) (lf 6715389554328785485864) (lf 14027382921) (lf 14027382921)) (node (lf 16712016101) (lf 1071941932995690510) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 3490139) (lf 1099005860212703288) (lf 2885787659)) (node (lf 105015105872015) (lf 1008911880586788928) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7084369473998944649260) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 137999849816102) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 95667175841838) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 864783497096069160) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 9297978767246163886132) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365750) (lf 1130533262130511942) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1843345) (lf 1144003926154002462) (lf 1843345) (lf 1843345)) (node (lf 16980091053) (lf 6641584558137745408030) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130493675550572552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002361) (lf 738665109437841416) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 1044928033423917192) (lf 1135002771930857507) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 7084360464600666636328) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 1044920335634071572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743115) (lf 3309929) (lf 9076861041537218084932) (lf 95117487743115)) (node (lf 368681) (lf 1008918473160097859) (lf 368681) (lf 368681)) (node (lf 1089987672217763986) (lf 9298077842039919706156) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 112434528969722038816768052) (lf 1130538757541249062) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12147925125) (lf 112163273441356) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136297) (lf 1144008873016803372) (lf 66524279136297) (lf 66524279136297)) (node (lf 794717) (lf 9372080995515052818484) (lf 794717) (lf 794717)) (node (lf 13872496542763149099064) (lf 1130534362313244752) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274414891845003001860) (lf 864783491928686632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 9150359766565317345310) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1130531058946473992) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 891787498916200456) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 8560226089090658467876) (lf 10134560903)) (node (lf 1417261) (lf 1008905283517022260) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9150449844055423057960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 936833944711200790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879698046982) (lf 3342711) (lf 8781713142954398154832) (lf 9961448981879698046982)) (node (lf 31339638579221) (lf 1144030866671910996) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 9297969756748374245422) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 138004682096696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159239) (lf 138551552508028) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 1135006071808557108) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 7822338327135587500096) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 17181139032) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 1135014319756378152) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9150395795362336374814) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 698140415009931276) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 140746884055052) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 747678905762365460) (lf 1138823)) (node (lf 8486322021408760414342) (lf 954857684640227372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 8265096195010743402526) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 698140415144149006) (lf 16040911047) (lf 16040911047))) (node (node (lf 1122439) (lf 3391829) (lf 1153052357631524902) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1116999922186387510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 7822203208151649861676) (lf 16040681671) (lf 16040681671)) (node (lf 7449976913) (lf 1044925283906158628) (lf 7449976913) (lf 7449976913))) (node (node (lf 9731956877) (lf 116559171977283) (lf 9076897093423981297774) (lf 9731956877)) (node (lf 1499191) (lf 819742003264143390) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 9150539919346505515054) (lf 8120967257) (lf 8120967257)) (node (lf 140204444672243) (lf 1107993268728021060) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1288081174635470862) (lf 918841536971112478) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389140541) (lf 1008922874427998292) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 9298167936022699835476) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902529086) (lf 140754334613612) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 9002902903167637831702) (lf 2483134469)) (node (lf 57728185999397) (lf 864786796906020910) (lf 57728185999397) (lf 57728185999397)) (node (lf 15637979273) (lf 8264916056523206393896) (lf 15637979273) (lf 15637979273)) (node (lf 1117020816129425576) (lf 1130485979774369812) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3408225) (lf 140753461166136) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1135012667535654947) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 9150404810258172526636) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 1130512369261789222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 98965710725172) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 1116985076229275688) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 8265006135112823734324) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 1107994370387132486) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 878296496611885096) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 7822176178857304195102) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 137997836550152) (lf 1876163) (lf 1876163)) (node (lf 141304358969537) (lf 8707601867903835865096) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1105927) (lf 3309881) (lf 90165859516452) (lf 1105927)) (node (lf 1400875) (lf 1144009973803499566) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 9297969753449839362088) (lf 1663115) (lf 1663115)) (node (lf 68726792478797) (lf 1071941933398343700) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112709673787525) (lf 3408241) (lf 9076734941847163109446) (lf 112709673787525)) (node (lf 1466419) (lf 1135019264605519939) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 9371900847131911159852) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320629) (lf 138001863180344) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087049461892) (lf 116561319952468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 918829991159496750) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369933) (lf 9150449851752004452406) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283625) (lf 140751448268880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905692598437) (lf 918841537642201128) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 6715398556030482104350) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1130534357481406472) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 1044909887320686600) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9076734923155465437220) (lf 11208351879)) (node (lf 59926403964941) (lf 1135006073083625524) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 8265060171711282511912) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 1130531059885998102) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1215997190170861574) (lf 3219847) (lf 1099005860212703320) (lf 1215997190170861574)) (node (lf 31339638464533) (lf 1135030259721961539) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 8264961095818015064110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618382004) (lf 138005219033144) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237141) (lf 139651064135806) (lf 1237141) (lf 1237141)) (node (lf 2056381) (lf 954863186225037366) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 9371864829330008408128) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675216444) (lf 1130533264412213352) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 56628540203047) (lf 783720896249823267) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 7527091324072197799966) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 85221546852364) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 8781587004781436207116) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 9076861010750892507148) (lf 548869)) (node (lf 96218610196615) (lf 810742501865848876) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953868503918561476612) (lf 7527136360068471586846) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 85221547114508) (lf 7047274535) (lf 7047274535))) (node (node (lf 7305658333200028598407) (lf 3293511) (lf 9003056033251550101540) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 864791188308672547) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9371900844932887904296) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 747687708499165220) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938927759) (lf 3473789) (lf 140753326932056) (lf 96217938927759)) (node (lf 99517816152213) (lf 1135043458626453624) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973270551) (lf 7822284274044454305838) (lf 5973270551) (lf 5973270551)) (node (lf 69827109511283) (lf 107762542116932) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1302683) (lf 774706001822973982) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 918839886764146752) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 9150593972437638709312) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653533) (lf 1108013062084804712) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3473695) (lf 7305649325995941199894) (lf 1335435)) (node (lf 22542605918217) (lf 1116987276527599660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1892551) (lf 9298167906335885885470) (lf 1892551) (lf 1892551)) (node (lf 1908841) (lf 891797947900542990) (lf 1908841) (lf 1908841))) (node (node (lf 11342520453) (lf 3424599) (lf 1044943972181000248) (lf 11342520453)) (node (lf 3154436111) (lf 1144021519950659638) (lf 3154436111) (lf 3154436111)) (node (lf 16040845455) (lf 7084360466799689891884) (lf 16040845455) (lf 16040845455)) (node (lf 893033) (lf 1098968479434702884) (lf 893033) (lf 893033))) (node (node (lf 9731940489) (lf 107213659177000) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 1116979578671136798) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 9371954891426951331886) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 936857584546742342) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8191210140077751713934) (lf 1008893184392585246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 1135030261064368224) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 9372063005305799114848) (lf 827459) (lf 827459)) (node (lf 141304358887647) (lf 1108019659154571380) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9076843001849941131286) (lf 9463472261)) (node (lf 57728185999369) (lf 1008901980485435427) (lf 57728185999369) (lf 57728185999369)) (node (lf 127556637982856) (lf 7084333443002902364200) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449960523) (lf 137998641856532) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3539297) (lf 936856480538820676) (lf 1155085)) (node (lf 3154485289) (lf 1144019869408149568) (lf 3154485289) (lf 3154485289)) (node (lf 14027432081) (lf 8265006130714777223212) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 1044926383417786406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556941829) (lf 107214598701110) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220062870) (lf 819749699845537836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 9150503893848021368884) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 114359611883600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 810740296400142376) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 6420241643651337650206) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1130512367248523272) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410592) (lf 8707610875103090622472) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 140748494667812) (lf 1543626759)) (node (lf 11745468587) (lf 864790088998453300) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 8264961092519480180776) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 747682760361295894) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 3228021) (lf 9076861042636729712710) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 1008922875703066708) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 9372062976718496792620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028053) (lf 10402594872) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080563207) (lf 136349106503715) (lf 2080563207) (lf 2080563207)) (node (lf 516157) (lf 1144009972528431150) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 8265096208204882935862) (lf 16980386013) (lf 16980386013)) (node (lf 140754200477928) (lf 138004547862616) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 125906229502117) (lf 1008898681950502947) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559295) (lf 9150368773764572102686) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 1130538755527983112) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 9076861008551869251592) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3293461) (lf 140747018534926) (lf 548883)) (node (lf 127004935774343) (lf 864785690750451747) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295867589) (lf 9298023791147809767454) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 1062934733606715404) (lf 7986798631) (lf 7986798631))) (node (node (lf 1188972292462395396) (lf 3375437) (lf 1044926379994841126) (lf 1188972292462395396)) (node (lf 130304812884133) (lf 954863187500105782) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 9298275998224501112872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 882795697320525860) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3383707) (lf 9076861061328427384936) (lf 11745222795)) (node (lf 134702322458773) (lf 1144052854756982908) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986536471) (lf 9371810776238875213870) (lf 7986536471) (lf 7986536471)) (node (lf 8121147495) (lf 1062957274601717828) (lf 8121147495) (lf 8121147495))) (node (node (lf 156136825323532) (lf 810737553727979550) (lf 156136825323532) (lf 156136825323532)) (node (lf 2056363) (lf 1135012668878323776) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 9372062987713613070400) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445872513900345131228) (lf 1071986464089030764) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 9076536757075279380502) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1144008874291871788) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995717) (lf 9372080983420424912926) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 1044920335231418382) (lf 16712016103) (lf 16712016103))) (node (node (lf 1384585) (lf 3342681) (lf 134148203937848) (lf 1384585)) (node (lf 91277957943849737030778894) (lf 954868679756505152) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065159822) (lf 9150395803058917769260) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 140748495478820) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 107213927612460) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 783718703803252776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 7527091336166825705524) (lf 1827037) (lf 1827037)) (node (lf 1144050661371822262) (lf 1044943975603830854) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 15100797073) (lf 1134996726899245086) (lf 15100797073) (lf 15100797073)) (node (lf 16980123837) (lf 1144052853481914492) (lf 16980123837) (lf 16980123837)) (node (lf 876611) (lf 698139315229851656) (lf 876611) (lf 876611)) (node (lf 9445881521099733975230) (lf 140753998405750) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 7674593222366639472676) (lf 10000375941)) (node (lf 128104447385737) (lf 1116988376039227438) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 9297942731852075089960) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 936833944576983060) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167489029) (lf 3309923) (lf 9076734940747651481668) (lf 5167489029)) (node (lf 385065) (lf 954875276826345539) (lf 385065) (lf 385065)) (node (lf 16309199059) (lf 7822338316140471222316) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1071947981182058534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 107215269789760) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1008900884195442732) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 9371954894725486215220) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164280) (lf 1062963871671484496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29140078370853) (lf 819747495654899752) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 137997836812296) (lf 1990851) (lf 1990851)) (node (lf 1157564758855778496) (lf 1044909887320424456) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 891802892078989348) (lf 4764917767)) (node (lf 15772016811) (lf 954862087988478004) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 7527136365566029725736) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 882790749182656534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 3211639) (lf 140751447720016) (lf 1171471)) (node (lf 16308920467) (lf 1135023662652096579) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 7822230230848925761582) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 129752774836280) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282159251) (lf 138548129792035) (lf 12282159251) (lf 12282159251)) (node (lf 1007679) (lf 954862086713409588) (lf 1007679) (lf 1007679)) (node (lf 1135030266232471756) (lf 9298167919530025418806) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1007723) (lf 138005084799064) (lf 1007723) (lf 1007723))) (node (node (lf 8412490009117514285188) (lf 1116985074618228776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 7084360459103108497438) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 698136016963354636) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 6125057699778824273932) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 738671706507608084) (lf 1204357)) (node (lf 6715398561535624495238) (lf 918841537910636588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14295801989) (lf 9150503881753393463326) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 1098963530625744908) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907719) (lf 3539277) (lf 140748629147686) (lf 9731907719)) (node (lf 1062952877763674276) (lf 1008906378532118582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027382927) (lf 6715398563727063498796) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 936838892849070116) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745353871) (lf 3539327) (lf 9076897092324469669996) (lf 11745353871)) (node (lf 1098977826827436180) (lf 774706006990356510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422855913029654) (lf 9298077843139431333934) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 8523800679) (lf 1098986071620747332) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 864777994370547742) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 1117004867438575692) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 9298167931624653324364) (lf 15101321425) (lf 15101321425)) (node (lf 9335178535360133824700) (lf 1108015261108060268) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1107967979624529942) (lf 2483101701)) (node (lf 2751766537) (lf 810743601377476654) (lf 2751766537) (lf 2751766537)) (node (lf 15637995657) (lf 7084324435803647606824) (lf 15637995657) (lf 15637995657)) (node (lf 136904835899561) (lf 1130534357884059662) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 3539291) (lf 1108013059601662008) (lf 5033271307)) (node (lf 131404458746023) (lf 1008911876090257472) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 7527091331768779194412) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 882796796832153638) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 107214061830190) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 918826692624613416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 9371765743541136310324) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 1071965573368102982) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 1144001175226966046) (lf 1843393) (lf 1843393)) (node (lf 1135012671898681516) (lf 6715371534432717832222) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 747682759421771784) (lf 1892581) (lf 1892581)) (node (lf 141304359002337) (lf 7674584199774221926408) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 1044928033423917192) (lf 1135002774548742190) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 7527082322370501181480) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130531059751780372) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 3342697) (lf 1153051260133146692) (lf 112709673787531)) (node (lf 532525) (lf 1008918479804039244) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 9371864818334892130348) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 140748629696550) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14295408773) (lf 116557896908835) (lf 14295408773) (lf 14295408773)) (node (lf 35737953542185) (lf 810743600102408238) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 7527136373262611120182) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300021) (lf 1098992668690514000) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 88255274414894044026257412) (lf 918826688060915747) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 9297933719155262193694) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1062934733338279944) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 9002902895471056437256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 8707800041680603316260) (lf 11208302727)) (node (lf 3020251173) (lf 1008905279020490804) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114897932) (lf 9298023796645367906344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 85222218203158) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1215988393071165446) (lf 3424633) (lf 9076861048134287851600) (lf 1215988393071165446)) (node (lf 64325255864371) (lf 1117015860944044067) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 7084369475098456277038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 134150821412920) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 139647641436195) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 1144013271063314484) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 8265060184905422045248) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 17180876888) (lf 2056427) (lf 2056427))) (node (node (lf 30239724216359) (lf 1144006675268616232) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 9297969747952281223198) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 738675560435449868) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 882782498684698636) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1044916484390191124) (lf 1204359)) (node (lf 8486322024707295297670) (lf 954870334929666092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 9150539910550412492830) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 738675560569667598) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3424597) (lf 9076897053841562697766) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 1135007172595253302) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 8264925065921484406828) (lf 13624729743) (lf 13624729743)) (node (lf 909421) (lf 1130531060825522212) (lf 909421) (lf 909421))) (node (node (lf 114908697059469) (lf 89620802043934) (lf 1153056760509939822) (lf 114908697059469)) (node (lf 31339772698647) (lf 864777999537930270) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 9298113871936450363438) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775538359) (lf 1130538759554515012) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960982613777367054) (lf 954852741804097566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 1117009265485086804) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 9371954912317672259668) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902398014) (lf 1099009161364930670) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 936831191771381782) (lf 4630618117)) (node (lf 57727112224777) (lf 918829992434565166) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077577) (lf 9150359772062875484200) (lf 15638077577) (lf 15638077577)) (node (lf 1925227) (lf 738675560972320788) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3440993) (lf 1108019656671526968) (lf 13624254603)) (node (lf 1071952929991475342) (lf 1135012670153392192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432081) (lf 9297978762848117375020) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 936839992360697894) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 107214464483380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 1134999474738790440) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 9150449850652492824628) (lf 1826971) (lf 1826971)) (node (lf 66528440295513) (lf 1130538759688732742) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 319523) (lf 783718705078321192) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 8264898036627138740254) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 882790748243132424) (lf 1876131) (lf 1876131)) (node (lf 141304358772929) (lf 1153011673687425032) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1044925280483213348) (lf 1006706695)) (node (lf 3154485291) (lf 819754099167117364) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9371756729744811786280) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1098963531162615828) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 3457393) (lf 1044943972181147718) (lf 112711552868493)) (node (lf 3691421747) (lf 1135019269370642508) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 9150593961442522431532) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 108862053597240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 123154966773795) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617616424) (lf 954858788178526254) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761933) (lf 9298023804341949300790) (lf 761933) (lf 761933)) (node (lf 1153058410315284712) (lf 140751448006736) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 99517145063557) (lf 954855485616750627) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 7084333437505344225310) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1098963530357309448) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1098953083654438920) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 1153035864822644772) (lf 13355835527)) (node (lf 3020201997) (lf 1135006070465912884) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 9150503887250951602216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 1062934734277804054) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96216999387275) (lf 3375485) (lf 1108013059601662040) (lf 96216999387275)) (node (lf 64325255864357) (lf 1144037461594194016) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 9150404811357684154414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 891820488761327684) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10134659209) (lf 756694358199435294) (lf 10134659209) (lf 10134659209)) (node (lf 1564851) (lf 1008906381753581622) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 8265096213702441074752) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 1071984265065775208) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88858040197222780681601030) (lf 783720904101576748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 8264961087021922041886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 882790748511567884) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 1153035863212032012) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 7674584203072756809742) (lf 90119)) (node (lf 127005338443943) (lf 810742495423397932) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512599404548) (lf 7822284265248361283614) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 76974069055500) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122313) (lf 3342663) (lf 9076861023945032040484) (lf 1122313)) (node (lf 130303739125925) (lf 864791188510081078) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 9150593959243499175976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1130494776941264932) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745239183) (lf 3506557) (lf 1108019656671527000) (lf 11745239183)) (node (lf 134702322573477) (lf 1144050655733727352) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986683927) (lf 8265006131814288850990) (lf 7986683927) (lf 7986683927)) (node (lf 8121147507) (lf 138001863344196) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269907) (lf 783713199668355102) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 954868683783176256) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 1130538761970434152) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3490079) (lf 7674584207470803320854) (lf 1597579)) (node (lf 3825541159) (lf 1135001672419213347) (lf 3825541159) (lf 3825541159)) (node (lf 1630343) (lf 9371954882630858309662) (lf 1630343) (lf 1630343)) (node (lf 8121032805) (lf 936833944174329870) (lf 8121032805) (lf 8121032805))) (node (node (lf 11342585993) (lf 3490135) (lf 1107994367903711288) (lf 11342585993)) (node (lf 7449468967) (lf 918839888039215168) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065159878) (lf 7527082324569524437036) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 893009) (lf 1130537657895387172) (lf 893009) (lf 893009))) (node (node (lf 114908697043081) (lf 94567664025635) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 1134993977180651550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 9298276001523035996206) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 1130517868967493702) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302673) (lf 1116982328389730334) (lf 1302673) (lf 1302673)) (node (lf 1024061) (lf 1144037460319125600) (lf 1024061) (lf 1024061)) (node (lf 827427) (lf 9372081019704308629600) (lf 827427) (lf 827427)) (node (lf 141304358887615) (lf 1130538762775740532) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 9076861016248450646038) (lf 10000343173)) (node (lf 92919941079177) (lf 1008901984982138926) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557309087880) (lf 7527055300772736909352) (lf 127557309087880) (lf 127557309087880)) (node (lf 109412288176133265261412394) (lf 882790749048438804) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3020005387) (lf 3162467) (lf 8560226106682844512324) (lf 3020005387)) (node (lf 4362461229) (lf 1144019866924638272) (lf 4362461229) (lf 4362461229)) (node (lf 15101206673) (lf 9150449846254446313516) (lf 15101206673) (lf 15101206673)) (node (lf 66528306044981) (lf 1130531060959739942) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5704425477) (lf 105562780467235) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 864785696119324716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 9150539922645040398388) (lf 1663131) (lf 1663131)) (node (lf 66528305946681) (lf 138002668650576) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1400995) (lf 878300894658461736) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 936833943771676680) (lf 1990891) (lf 1990891)) (node (lf 1157564759124410560) (lf 1153012773199069192) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 7674728330355460833316) (lf 2617368583)) (node (lf 11611234443) (lf 878307492533633076) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 9150404808059149271080) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1130494776001740822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401546) (lf 3277173) (lf 9076897071433748742214) (lf 918828891648401546)) (node (lf 16308936883) (lf 1008922871206674499) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 9372080991117006307372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028021) (lf 16845045816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691241495) (lf 136350381768824) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 819754097892048948) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 9150539923744552026166) (lf 14832804045) (lf 14832804045)) (node (lf 140754200461544) (lf 130852286480472) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 125905692565637) (lf 1008898686447255592) (lf 125905692565637) (lf 125905692565637)) (node (lf 17248559293) (lf 9297942726354516951070) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 140747891343368) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 9076897037348888281096) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 9076861011850404134926) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 864785697394393132) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369609413) (lf 9371810767442782191646) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 1130533258238197772) (lf 6912794663) (lf 6912794663))) (node (node (lf 1188972292462395396) (lf 3391821) (lf 1062940778772758566) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 954863182198366262) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9372062974519473537064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1130511269615927332) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911367) (lf 3408255) (lf 9076897090125446414440) (lf 96217938911367)) (node (lf 846776247694688404) (lf 1144052852273938499) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856315781190) (lf 7822338317239982850094) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 8121147447) (lf 1130533261996294212) (lf 8121147447) (lf 8121147447))) (node (node (lf 156136825651220) (lf 810734798842003486) (lf 156136825651220) (lf 156136825651220)) (node (lf 2056347) (lf 1144019868133081152) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 9372081002112122585152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131196) (lf 1130534364192292972) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3227941) (lf 891795194289520662) (lf 1089541)) (node (lf 57728185999399) (lf 1144008871808360492) (lf 57728185999399) (lf 57728185999399)) (node (lf 13356277897) (lf 6420241649148895789096) (lf 13356277897) (lf 13356277897)) (node (lf 136904835915945) (lf 1130531059349127182) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 3359067) (lf 135247849783352) (lf 1138699)) (node (lf 96218744414351) (lf 954870336271843392) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065127054) (lf 9297969755648862617644) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577896691) (lf 140754334023716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 95667175669795) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 810740301567524904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 8264961099116549947444) (lf 1810643) (lf 1810643)) (node (lf 1117028513516142774) (lf 1130531063107223622) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15101075615) (lf 1134993975838007326) (lf 15101075615) (lf 15101075615)) (node (lf 12685058221) (lf 6346436652957855711262) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 698140414741495816) (lf 942147) (lf 942147)) (node (lf 9445881521099197104318) (lf 675614716802023432) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 747687704002871332) (lf 11074117765)) (node (lf 92919873962120) (lf 1116988373153112110) (lf 92919873962120) (lf 92919873962120)) (node (lf 5167996939) (lf 9371729708147047514152) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 85222083985428) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 3178857) (lf 1153035866970128452) (lf 5167751181)) (node (lf 532527) (lf 954875284275494988) (lf 532527) (lf 532527)) (node (lf 14295916691) (lf 8265060173910305767468) (lf 14295916691) (lf 14295916691)) (node (lf 112434676557187077582389332) (lf 1130534359494672422) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408787) (lf 112159850332195) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 1116987275252531244) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 9298276004821570879540) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466033208) (lf 1130533262801600592) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88253503491431971867082756) (lf 864783491727163427) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1044920334828765192) (lf 1990819) (lf 1990819)) (node (lf 1157563659344150720) (lf 1062924286098341896) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 9076689887159191650340) (lf 4765048839)) (node (lf 15771984011) (lf 954862082686738484) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947140) (lf 7822284270745919422504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1130511268676403222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750411) (lf 3252619) (lf 8707908152260916215888) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 1144030864524427348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 8264952088618760306734) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 138004547862584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546503) (lf 138549405024380) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 1008905282241953844) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 9371954895824997842998) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 135250333057112) (lf 2072827) (lf 2072827))) (node (node (lf 8412526037914533249156) (lf 1116999921246863400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7527082316872943042590) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 698139315498287116) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 7674584201973245181964) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 7674584206371291693076) (lf 1335429)) (node (lf 8486322024707362447522) (lf 954857684640038947) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15369543813) (lf 9298077834343338311710) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 3244369) (lf 1153049059096592422) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 1116992774085738550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845521) (lf 7084333445201925619756) (lf 16040845521) (lf 16040845521)) (node (lf 1144045712696983726) (lf 1130517866685792292) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6420178585566483398790) (lf 107214463729699) (lf 1153055660864077932) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 783713206245113886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 9371864819434403758126) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 1130537660042870852) (lf 8523800631) (lf 8523800631))) (node (node (lf 1288081172555022350) (lf 878307491057238046) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575917) (lf 1135019265948090444) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 9371954907919625748556) (lf 17248821471) (lf 17248821471)) (node (lf 2089087) (lf 1130538762238869612) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 7674737329858134196246) (lf 4630585349)) (node (lf 7046766629) (lf 819750800632234030) (lf 7046766629) (lf 7046766629)) (node (lf 15638077637) (lf 7527046293573482151976) (lf 15638077637) (lf 15638077637)) (node (lf 15638241449) (lf 1098963530759962638) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033287691) (lf 3318163) (lf 140753058463800) (lf 5033287691)) (node (lf 131403384938639) (lf 1116998268757737507) (lf 131403384938639) (lf 131403384938639)) (node (lf 184724396580940) (lf 7822239236948668891180) (lf 184724396580940) (lf 184724396580940)) (node (lf 16577880243) (lf 1130511269750145062) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 98965710602275) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 954855489643642920) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 7527136372163099492404) (lf 1827027) (lf 1827027)) (node (lf 66528440393833) (lf 1130534361642156102) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 123158188507280) (lf 774711497837576227) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 7084306415907579953182) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130494775062216712) (lf 1925349) (lf 1925349)) (node (lf 141304359002305) (lf 738665111585325064) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 882795691481956388) (lf 13221798021)) (node (lf 127554691580040) (lf 1135002771931029550) (lf 127554691580040) (lf 127554691580040)) (node (lf 13758980235) (lf 7822230227550390878248) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 1062934734143586324) (lf 8389501035) (lf 8389501035))) (node (node (lf 112711552835723) (lf 3359083) (lf 936857580050448454) (lf 112711552835723)) (node (lf 532521) (lf 1117004865827602499) (lf 532521) (lf 532521)) (node (lf 64327135158341) (lf 9150539918246993887276) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 140754334040102) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295670933) (lf 116559172468820) (lf 14295670933) (lf 14295670933)) (node (lf 66524816023605) (lf 819750799357165614) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 7822284278442500816950) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 1130537660848177232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413531813) (lf 918826693899681832) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 9371720695450234617886) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1130533257969762312) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 936823495189987336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 8781587017975575740452) (lf 13355786375)) (node (lf 7315234859) (lf 1116991674574110772) (lf 7315234859) (lf 7315234859)) (node (lf 130305886871749) (lf 9371810772940340330536) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 137998776336406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 1153051260938453072) (lf 1215997189164187654)) (node (lf 64324987412517) (lf 1117015860944044099) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 7527091332868290822190) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 138005084799032) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100615985488007) (lf 139648916652158) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 864791193677463606) (lf 1548459) (lf 1548459)) (node (lf 1040479) (lf 9150503900445091135552) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 17181925464) (lf 2072701) (lf 2072701))) (node (node (lf 25841275035655) (lf 1144006672785104936) (lf 25841275035655) (lf 25841275035655)) (node (lf 1663171) (lf 9371756724247253647390) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1130493675819008012) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 1153029266142167052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 140747421188116) (lf 1335431)) (node (lf 1384489) (lf 1008900885470511148) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9298113863140357341214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 747682759824424974) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 3539285) (lf 936856480001851448) (lf 9731907717)) (node (lf 1433647) (lf 1135007169977540662) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 9150368781461153497132) (lf 16040845511) (lf 16040845511)) (node (lf 909417) (lf 1062939682415673380) (lf 909417) (lf 909417))) (node (node (lf 9731956873) (lf 86871082819614) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508519) (lf 918821195066474526) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956297300) (lf 9371900848231422787630) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 140204444672231) (lf 140750642962500) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10671546511) (lf 954849988058832926) (lf 10671546511) (lf 10671546511)) (node (lf 499765) (lf 1135023663994601556) (lf 499765) (lf 499765)) (node (lf 1153045214564942032) (lf 9372062998708729348180) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544365527102) (lf 1108016360619688046) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 9076734915458884042774) (lf 2483200005)) (node (lf 3825541129) (lf 918829986596020270) (lf 3825541129) (lf 3825541129)) (node (lf 127557309087940) (lf 9297933724652820332584) (lf 127557309087940) (lf 127557309087940)) (node (lf 7449976939) (lf 1130493676355878932) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3473761) (lf 140753863868472) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1135012667535679552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843409) (lf 9371765739143089799212) (lf 1843409) (lf 1843409)) (node (lf 66528306159669) (lf 1130517866820010022) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 100065222246435) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 1144006673993547816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 9298023803242437673012) (lf 1728715) (lf 1728715)) (node (lf 66528440295481) (lf 140750777180230) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 352291) (lf 878297596123529256) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9150341752166807830558) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 141304224751841) (lf 747672308692598792) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1062939679261130788) (lf 1543577607)) (node (lf 3154468875) (lf 819754092724666420) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162635) (lf 7084369471799921393704) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501005) (lf 1130537656821645332) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835717) (lf 3482023) (lf 1098987168514900038) (lf 112711552835717)) (node (lf 3557187603) (lf 1144026466477916236) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 9298167914032467279916) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 138001997414456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 123156242235488) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511308765289750364200) (lf 1008901983707070510) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1024093) (lf 9371810780636921724982) (lf 1024093) (lf 1024093)) (node (lf 1153058410315284712) (lf 127553751547992) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125906229469349) (lf 954855490918711336) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 7527055295275178770462) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1098953084124430344) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1107960283043397640) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 1107975676206186532) (lf 11208417415)) (node (lf 7315234853) (lf 1135014320561684532) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323533) (lf 9298077839840896450600) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1071941933532561430) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3391869) (lf 140753058463832) (lf 9731956875)) (node (lf 64325255864341) (lf 1144037459110920259) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 9297978763947629002798) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 1130512371275055172) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237129) (lf 756691603313459230) (lf 1237129) (lf 1237129)) (node (lf 1564843) (lf 1116992772810670134) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 9150539929242110165056) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 1130534363923857512) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811084653856798556166) (lf 783720897659125804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 9150404802561591132190) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 1130511268005314572) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1062926485121859596) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p43775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cba954d06b254f41c4281907a843b41ac10e904d254b018c04892a38ff24a864328887244d49fe34e9076843b41ac838850320f6185c0e28087253a409c19d821b24fe0872946c40909be4a3294fc75920f94a76835929b8a0a41c294cc7ef011d4a5e45b8838a52b171c34b52938baa18aa948c62b244a47fc467528f80664a360bd9016a5170a9c0ff52898f024a1e33b92858b8e1bda941c3eb0bc61374204527f8406087c22084470c723ed4216906b24fe41dc83580630122181c03192818ff221944439224a4ff41c4281907b0e5a1e8c83e527d8d5e17dc2e8527b8302405a93cc4df081149de2839070a4eb013491c526d864a49b2939d26500c6234c938c08f068b22dc3fb434386860df41a251f3837647ca937c6f705ce19f2936c1bd24d920de41b880591de2012936c60500d6080218cc1dd02b20c5618c8375062949ae3b5857307961e74934d12b033146160419184a3270f748c952678a6614b41ec87ac8e031c8440641e98386013c0f446fb88a612a233ec7010b721bea33dc67d0b6e19ea932c6030c55498e2fd81f0a4c313b42a4525f8172038292ec3d707b6087292dc3d5067949662e7802ca4af16d42db8696a4ab17cc242867ca4a7219446a52518be645b2927c8f910fe48920e8c1bb00760a0c0e8524d8d5e48ea925c0b9022d492605c80e48e631abc37e472d8e5a170439852478c420872922c3cf2331490e1f985610ac6107a920c91510c70dc44388862a47f0cac91ec91110a723dc429523b8c321e8c39552398172038a91bc18901c548d626686ba91c723ec4715233838e099c01652318f461a5a917d22524120242916c063241948ae18f8200a453007c2e852278c1e48961f68422a17b42f43a28743215d42f685e8749220d239e46c88e6a4470b8c1c852218e761ce4855521f86f20e2c149521d838a18742e8521b8402486643787eea42f15f42545215a42a2dcc3618b6ca42b1b143648b9ea4270234416c82d242323ec3f8484991de2122907c86f119d48361f6842324170234904c87f121723e43f748999216243444c520784ca0ae2902cef705f6397a901c4e51206227647b889c91ff17443b986b50a9123d6308863a83ab06ec8bd81d48fc723fc3f188bb0b191f963f288f4a4030fac20351ff91f221fa8fec5350a8e12228fdc1bb03a11de63b48778a3f31da41d08778a3eb1dcc8fa51f787d6176420351f58d6215228f9c2fb0bb600fc0e951f18bb218aa8f7c35f106a23e442a51ed84ca02fc08b51eb8de61e42075c58507be1eba073c0e7002603aa8f4c567081a12228f3c3d30ee21c6c3dd87ac8ccb1bbc36e85d08a4b0e94332877c88eb2304461886c88e311c42928474a3cb1dbc2b486e50f29478e1e987aea3c3144c4528822a3bf1634270818e8f2715ac3c951dd88b21dd42c086890f5e0dfc32951db8ede1e443c986af0be217423ebc7f10fab003c3eb87d4a3b31dc438d87ad0a6e1aea8ebc58f0f3e475689488b8a3a70f743d851d18bb60742406c3d90f551f7e3ef880c89df13ac2778548a39f161c0db51cd817e0abc08b517d801200048be51cb85d60e428e4c5670919471e3768762a38b0b8c19f51c387620ecc0f847b18ee21ec28e0c8d910b146f61f991bca37f0fcc0e18057005946f625c841ea377159c2a4480991f620228dcc3a9036d46de71a8e330a9146d641988d090f722dc43d483391f620b23f0c7e11065030e0c480c2a2fb176431591710811351e17f8d46903f45f440f51b38c36188c15d518d8ac6114c8c646b3860e17e435986fea363076401651a9892a46a28d7c02302f1467e8cf881ea35b19fc15f47ed903e1fb48d5c8b90b1d46a624982bea34f1dc410e861d0c421ec28d2c6210435468e0e2821ca343045415f519f921a22e28cec14f02aa00b28cdc1152333099415f51978ace13da8cad17f0b1d464e3b885810d2a1eba8c8c1c50c4608728c7c563231b130c244487790ee1ffe47787fea31721e4405c8d9101546263b78792a30f23ec43a51858c46086a8c1c8b9114324344505181902a22ea8bfd131117545f648688fc914f230c45348a58fca22928bdc87b116e20c28bcc3ab22b145de31c8448a2eb09948a747ab8ee21eaa8b9c00900021764203862b22e321d447d88d0a2df1b141d0877aa2db192433b516b909e23dc481516984ca0aea8b3c2650ce2076c14a51658fd2241a8b1c0c50caa456246ec159083613fa3f3c7e711b9450e1d19142a2c344a447e515fa262454e1cf9152a2bb0e14161515b838e07241c8515984ca0a628abc4570a9145563b783b30ce61e5289bc769226d454e3b4855f0d8a1dea89cc3b92271454689d83e2907b21a440ac90110291f4e3e9883d04c5453e0eb83af052521364348901109945361fb83f90a91452e28c84cb09d145262658512a28f106c0165145827e1af427c51438abe19843be514185c644fe13283af072144f62af818ea27744c4434513985ba0caa89bc55f0ef521be47c88348fd71fac43748c78fa6231c2d9484591be211289ac3dd079e1f1a899c133005909560ee8254a263240447f512f90ce44b6486881ea257244c413c8c3104d44a6486890aa24f031414c5125875e0a52891c90b121a219a3f4c7e9103544865a780cf1729447e2a98399031d164e2ba83bd033116462c985210b21) (q (ReplayFast.packedGroup 6 0xd7c07b83910c0241f417f80b1252641e47f790750f060a4492a52f18c0a486a945c1bd25154bb60e2833b230921fe04886050fee22dc41c92ed10fd4bbe30292aca5db024425192e690ff4ab48034423a0d63ed403180910c060fb443f8422a5d7192c2a4490b92162002974c6490f0219d2973c69f20ed494e92987f8a3a71a548e9487f8122090c3c5c78b10fd4b96908808e906b20d447c9298a5c712842a452e18ace13e28ebc57323ad12be2298548895712ac29c84aea3df08b418f91ef11554a6e07b88d991f2200242ec90d10ba0dc242cc85911b21fd2048c0912536020c03e900700ee3ed4040805b209a41641169027063a4b7e0de82a5000248640fe529ba536024296ec13109be01040a552ad837a08a495652db8afa167a96cc6af0e514b5e114808ea59b220c10e529ba0d64b34039929aa5ab17a494452d385fe138c0a552cd9f6a41ac02d92cd00fe41340bd9059045a405c94ec033241541ce80b905920f20c5417f84e318ad351e8389067202e137c82c9079062a13ec6a3409181223ed4839843525394b460e2918489ff20dc07b44fb89f614bc27f527f80de49fc45552cf87560a4a966d06b25374a6c813529d81224a747da52b9a44a220e07b880511054a7694e92b8a597184c31d52c9870a0ae295cc17f204d203e47c880ea5530c74100522b88a612b2455c1bd245521d643a84df11f622ac28f5297a52e2212953c063011d4a8e3059224a543017c047529f890611e42a4527fa54220ea905d20b244d08763039224812341cc10e92a3012144d630b863a91e720d43c5c8f90b471fbc00040918122168c835842d20fa419c3ad85e320f1168e953929f01210d86031922481271c6c2e840918b4e168495480910ba649fc95490710c2a1e2c82c80010fee22dc42d87f910ca23cc83d87410b4a3a5c74a863b085a419c2f1907906c20c6c8c8907d006e00043fc8865115a1fc447d88750f02024c89a84d5080a147c22e85870cea1f1432485810f610d862d185a10e320d843cb83e120fa1e043e3478b8b424aa42d3878b0123413403080908f1700043f888fb10ea07142e9927f255241c430a83f51d2e3a542169067006e178c83c86af0ba219343c592b906670ccc19c83908f17174c2d2878b0df21bdc1d784d50cf6117420252ab8b4248b2954d06b00c61684917527fa0ea177c833842d20d649fc30992a8a4ff018c83a85dd20f241c4000850320f61abc3fb88b710724aac282927f20990876951821c919323ec46485b2a58f17a410f863a8437071410d52a3847e4162398c0632546022a203c02301d108768398407043a41c439880010fe223ec43a842d20ce00dc83e83eb081213743ad9078a57b06cc64547318e624162048c0910fee22dc41c92bca51b41dc25190068e631cc483d80010fee22dc41c928d209a4ad60de806124571834915528da0e200043f888fb10ea1cc483d87410c2a17a474b8e95038a4a3418d9191043610b483383eb006e4a0c204907909aa024c83e52898c9219e2049d2c725121e04148828924de44d41c8400181220004049528d8fe21fdc47d88b710ea216c1af82f1251a10b41f59066a51b10b483380372506102483c84d520fa1e0433e4731a0e21cc4826806101221fc43fb88fb116e21d441c885b20b24a349648061037a0d7c10082f10b524ad2398d05920e21cc4000805f0126409c3f8833b11f621d495c4731a0e202443f888fb10ea4b2495c907101221fdc45b885b0fe223ec43a831b06be0bc4216906707d61cc2964c5e90e8e41f483c92c309aa10b483383eb006e1022963d2890f0209948a7867ca58b09cc33c5285a50a19d2961c6af0f021bda93fc72f0676409a203d073043a101c826927f20b14af60ff92bd054e41da95ec4a3054a401a93fc06120e202443f887f711f622dc43a883924fe4b0c18f92bd20f54b0e0de82010c1a4a7c83d527fa58641c403080910fe223ec43a87f7116e20e493f885b258a0c7c95c907aa58b01840de820115320d7c30682f1085a41ec3989066a58741c403080910fe223ec43a87f7116e20e493f885b037a0c6c100835f0b521834178907b257a4ad639892b4a4ff018439a87410e8e41f483d90790d5e49fc946c31b257149fe0de86150402182483b923b8f461ca2203d059038a41d42039191247649fc8139071085a419c01b80930fe223ec43a83eb25194b0640a8820a4ff101c838805f01221fc447d887520fa49fc190907b0eb24ae295fc26d07214ae630a872f085a1abc83392bb20f149fe0e28407230a017c04887f7116e216c3f888fb10ea0d7c1788639257148ee838861507ea3a5c39a87410e8e41f483d90790bd61abc91d85d104da11643294407a0e20c6c93f92bf204e4ad401b8407012648469088874880f0fac01b8409080e137c04984d508da405c3fb8fef026622dc026885b06be0bc40ad52bf863641c402f80910fe21fdc47d88b710ea216c1af82f125724adc95ec75720f210b483392bb806e4a0a95cd071085a419c1f58731256f141c83d4731806e102494184d520f217ac398527fa0e21cd43a0874720f641e4357907d0c2a49fc39452b5885a419a959c1bd0c1a0c94100421d843a41ca958c1bd0c1e0802957c8bb0b1549fe3d1927ea43706f418e921b01214ab615281fea55706f430782010636) (ReplayFast.packedGroup 6 0x114c29684a6a2df0adc30e91a2a05b0adc8b75029a05214148165329826205a2993c6d70ba14c9645c858c81770a2432680baa6470f341f453218b1a217c45d488380d208741548882a63f0b8c187531d8c42086298dc2eb23994c6613685d0a62f1aa404840fb8a6e14fc25640f981f6001c07c53158a7a151c254531389e6107a948c6030bb24a42988c5bf0ce94c3e1aa8b70a0df160c0d240bb817609c2812d06f204921de2ef80b1007a0a04068887724014c36308930b8bd218ea984c4df08094c1e3ad9234a60b114c243530387b20e4274bc06b1d2d4a3e444881290eb21d494753018d6a48ea97fc6af0eaa48ea97ed1ff2385232e32488caa5f7054409e52f98bae1d143155255807a495297bc5e308114bd615281fea5e7470400752c3807241fe96180f6906f0a9441b44ff89fe07f2816c50d20fd40a6814850320594bc618e925ca5df184c3ab92d8a5db071401652e785d204f2828d05120ba08ac82552df8b424802961c8050fb14ade27b853f09114ac62298488a0df1414283906ea55b17cc93b52a98b0a069294bc45701854a1e7488e930a9149f62349200a4f7116c256526380ce0a9430281fea1071aa43509082a4bb470c94b91f2a4ab11a48fb52218ece1abc3b2521b80d2477a8d3d1a7238547be29b853f095147ae22d802ca3bf470c30782a5234d474689888b0906f03dc41b81fea34f221c41d81fea0a309041139050a2df187410c490d8a5a24328a1c57d0df544e6405800ea09b1d248b8490d8a6212a2480c55323bd23ee8a6904c91f3188439448f784524b7a477c22d2435237e302925491bb01848f748d7838a469a46ac05d25dd233603092ac91970fcc93e48c38e6e4882460c1bb23a114963b48524916f1dbc8f548b58ace23723bfc7690efd073e0dd81ce83a706ec0e9440387d6100a202c3eb0809102e1f5840a91670d2489c41fd837a07f20ffc1bd03fd1e6e3b5879a8f431dac3d0479d8ed61e723ccc76b0f3122c63b49142915f1da48b7477b8ed21dea3bec7690ef91e7e3b5879e90e31d5446a482990e220a240ec8711039218646188609127230c46048659186224a3fcc8650ff1210e45b88428fbb22dc3ee4885916e2212408c8b71021224646f8890909f23dc427485f9202217a420c9011081223e480888e8c8f24343234889921a2222428c90d10a120fe477883e912f23bc44b47db91f61f6a3fec8fb0ff9114647c84508fa323e43e8464791ae191a2d9c8cd0b65222e46585b28a5722d42954889915e14aa430c8b30a55217e458852a88a322242284843911611421b8c86106e1210642f837084c7210c131483f9082098a3edc83f04c5003e3ed800e8fb31f6400747d18fa2003a3eec7dd001d48d63c085f1250d489e2e38676843b01a410e51f380de4ac28f1c1c524b9474e0e19262a39b1dcc91a41d18bc207428e1c06f244d1e4e3b78792a34b08ec8f951918ee2478a8aac1c3238544de03d91cc827b061c09e46bb8ee61aea138c1c704e11ea63b887a88f5b1dc43d647af8ee21eba10cc1c50431085e0e2821683e3070c0f841ef838607ba0f5c1c303d507b60e181ec842b071410a441f87e6107a329c7750ca51e463b787908f1f1dbc3c7478d8ede1e32177c1c905dd134e1fc84d2834b06140d247958ede1e5283ec3a7226d41de03f91a4a0e716048e940eb8ee203aa838c083232141ae2b59154a0cf0e141bf833ea0b305ac016429d8f9a1b943e5409180be05fc0484297852e0ddc14e50278a6212b26a3c2910721024682c906b20e2409c02f80ad085e419c83e927b20ee351c95b906701224164120805f0eaa060427d90729a8f41c48138d47256d49ee04882410e92017c2ff917124f5351e048905920e21d2483e805f0302351c357923aa52702c407b528f808241d2946c6490ce945061ea91409037206c1b888c310c120ee432883a9d2f08bc74b527988ae123293bc453091948ee30c923aa00f18643d19006a0d741ac838927702fe017a93bc505204d498630c86490ba145c602091f122e241d292ac22f0e7e22ac907862aa34b071419d91a4a48f160c8c2c453094d41ee27290799176226e480889aa0eb0fac2ec9278a09b47d42a4813909a5405e09a8548a00f4a5439444f189e249827f7c4e308130fac2044fb589361522100c1bd04013a5e0de860525513a5603f81c50676491a46ac5f1258521fe30192248f07000c04644238bae1d0c93240af8066023a02fc42307ea02447da862520b20964224878300aa017c8138081026602bc030805d209a401c0e2862304322006086802c815f04cc04080910486200483d80af209a0c7c96f869f251902be02a83f5038a188c10c802d053e02bc08688d5200e4a6c3f748018122090c976904d10fe4a3c047405f80be3a54826880124ee41ea74ac05f0122090c97848018c3e024474b8e95038a46140418219053e23543f788f910021a7c83b907d056e0ac4346900706661a9407b9075016217cc3c38fef090a19d246ac0910fef090c00047838122189483884491f6a41643a482590846405c0c180810f06018402e904d200e07143118219056e4b9a3c1c081006602441218e971d2a023c3fc87f70fde219445b88f911aa20e442d88010d3e41dc30d84a3200e4bbc82681c5230a0864976831b066e0cc414f82b120f6))) (q (ReplayFast.packedGroup 6 0x434c01b8f97026644349b084070006126425190f521ca023491687f10b42183c8c388332402426422e84690492401484390b9017247ec9aa8273204201340745299a4264d5a905c5a103fd44360018407268244347f24f97880e000c9a08fe51f2e4436031920a9f2f101c001920b26823f94886802f006e434c01990210062401494c90870266101c00193411f2e3e5412b807b01720fcc0e1802d026a053c9c7848308f212942a4510da21a180c9409358a2df01ec8b75359a6c24e0a94cd3411fca443494c90e50c06018c01a9358a68f00d49099390a533101c25180028267101c00184a326823f940999087006a000c203900f213201849b09299268e43929acd36124194bde308875b0c754bc62bf87ac8267000c20381332417128c8725115806e4b949415075806602bc908907482674d047f28133204200cc0018407201e42640309361241540b627192f68267000c88a93411fca101c807909900c24d848168133268e1fbc978808ea68f000c203900f26b14bc601b803121a6401405c91bea22b101c03c807d21ca40b60018407201e4264823936125e242e2807c07b205923de302874923e1101e85c93411fca403c02e840721324454823831d11ed44560bd9114a677057c3ea53338ff200028d2c0332691445681093411fca42e42039099045a00cc807805d222a168404487ef10de4bd20e7c2fb039d44569a08fe5204200cc2039099217208b4807805d01121fbc43787f1230e445488692f50c1e43948819349085a434a88ad021080e42649a08fe5046200cc807805d1fdf20d493144079fde44349999047080e434c21693472205101e9a08fe5201e0174203911521724d047f28037047e4e0c3f891872506440a203cfef221a403c85c91a50492421c99d93411fca00dc807805d1fde443404587f1230e20cc8d28249210e179c900845d217208fc9ab900523f609cc17d9021080e013400d80e8a34b000c2f591a4a5c709240f744079fde44347cb8f95080e179c971440785e24d047f28037201e01747f7910d01161fc441991871f2e3e54204920109aa117488193492042013494d9087046a47ec139840702b54cce7f7910d201e000c30e807f21724ccc10d8249210e4cec17d817b20414cee9a08fe5047e4cea999d3411fca3fbc88690b9047e01fc807800300ba3e5c7ca831b26664db484385ef2536092401788f501121cd43fa91c106bd4db69a08fe52677017401a80890fe21fbc41991ff03a616842f390d3085a4e12999cfef221a42e4001817b20420bfc17d9115210e17ac12491a5a6da23d27f7d00f272a3fba88cc5fb00ae4cea7f7d3411fca090c00087f1230e000c30e8f971f2a4ccc88c8033234a421c0278fef03de07b49cd80832732180c872539b8432450410d5399a6823f94041922d21c946969a08fe5048600043f88833234a42e288cc0c526823f9412180010fde23643f888330c4a408488190b90e921aa488c90f50b3a04a459c8b3b0aa61d8c0c69397102a421c45d80351182163c164857501f14cce9a08fe5048600041a288d30fe220cc02e900501624e44843939920424e5c881911508464cca9ccd3411fca090c00087f1106640149c890870062461c001861d1fde4e649cd837306fe0ad414c8219002207b29cdd3411fca40140188fef000618749cd90d300ae07b41d7934f0532086410b838500fe0d029cdc5d90812137c8815399a30e4d047f280311fde07bc02b90d307d617642048149028627043ea4fef8ba617ec2fc8fef21a54e5e02985f9061a07ba9cad39526674ccc8725395a6823f94301900f00ba4a0410f9393a68200047f253918bb64d5a9c7c5fb00ae107a9c6c27d16554e2e0bd8340a71300c49c3c05d01194e1691290e4a67f1174900400380064cfa889c5e72691000e889938521ca4d8400193312131000e9c390d322264e14872860726823f9400193611f2e3e5403d9389210e00d4916538980ae4a6a9c3d113270a439430393411fca4d8499ec03724594b8e843804f2537092499e449d893a4b8a945c6092515168e08d925e8007403c9a08fe526c2444c9c380030b464d047f282a900ba4a6a9c3d3411fca444c02e936127061fbc8ff821d270a43929bec2fd26f94e1688984310d4243d29c1d34101123f929c0c45d26ff179c900537d8bca074a9bdc5e724f94de63039377806248b29bac15706254dce22a8652a6e30b8c1a0536f89be4d0a97ed2fd0fdd4db63ad9118a6d7023490c81fea6d322149124fef9fde44529b3c07f26794d963118218a6c700c49af5209a41248929afc05d26bd4d8685c9341047e3f929afc21d24134824045535d8fa24d6e3fd80d0a6b34bf484c5357807609f48fd535580820bec0e9406d80da4a429a9c5f903dd46d602181d3236a49929a8c2e307aa0d029a7c3af22b14d362f781eca697010c2f3934905f61f8643e87e103a54d2626f8408a68305fc9a053338d521a7c99990f4a68f1414872534585d20d0299fd33f22194d0e2f391fb22f610229a0d34121ca10d4219910d0d5243d29a0d1030a0a411a99fc69f22254cf630b85ef2677086c10c81ef228207b299cc5fb03dd4cde3ff87d8a66b17ec0f653338926444a248c605046207fa245c48b0a621242998c60f00de0a9c8d3530980824c22997cba3265b145c5ce532ba562) (q (ReplayFast.packedGroup 6 0xfd4a438df91bda486c70054878502521ca2f547387020de41c5829924e2493c15c93690a8e061c29a818929060a04a39945f005a0fcc2479487a8f211b4a42ceb5054a388aa41cdf91bda37d4152827f28bd51ce1bc838b05324da4140947305021304494547386f20e2c14c9369249e0e0493882b9290226e42a3853d0a6a1234254947928e651daa40d27129020a04166945ea8fb061c0c4947ca903087ca41524fa6d20de41c5829924e2151c29a8499091a493c10f9481290737e4110822b1bea4d347045481830e0624140947928ee11ac8df8ebd04420242927c4a30932061c0c49481050251e4a3b846b237e3af479280910c1e01bc0e8924f1055520624c947f8d4e380aa3ec1ed038616ec016547b877a0f8aa3cc1870312284450a802ca8ef51dc23584671bf951de701846d1e0151d6a3a8221046a36d2a3ace85045236c2a38d471046e08ac74254719d360884762536986f20e2c14c9271030e06247068ec926d200b40e18e9f04fa08844dc94711e1a51cc798860f1c1a070c74f827d137200ec494922d01563752a39c42f085a094aa38c37907160a6476481c31d3e0884706827d0a8e14d41fd9087091e20ac508886f08d23d34a3884931e6151c6307806f28e14da61bc838b053249c47648e0d0a8e14d41f983f5091e3c34798803d0c1e01bc9b48e9f04fa179c1108a1523f611a44158f4d10de51c697a84991c614da676483f51e62183c1f98f0d007a16ec0f6821f26d23de4126922d1ba94da610f8ec907ea3cc4037860f28d64da4037860f0312061441c926303fe1aa4718829f1e9a51be0908116a8d7189412b52718a8e061c29a8189038a00b41f983f50b76123c9388e0d1e1a3cc401e946b1d3e07b410f8247049237547bc946d8c0648b2a35c3f31e1a00f413e8a1508d23d34a308f7928d208d421e8dd4a8d30fcc78685e704fa00f41fa8f311376092ca338dd4a8c324b41fa8f31046e23044dd883101560d149538dd4a4e314d42a383f3091e518c13f8a1528d2518429a854707e6123c13f8a1528d237f402183f51c0217842dd83790cbe3864515879525ee087c12591fb1b5220c40319270a8d309fc2f085bb07ea0fcc1bc8535007611b477e86a51e12197c78f8a2b0f2a4bdc10f824b1b7a519e0319298a8c716ec1f99463050228542368e8d03da0924a32c6a51e11518e6fa81ed049251863528e08a8bf061c0c48a0113fa00b2a2ec27f1be922de2b483b1116d516e3118083223151660678190a8af080c12b545582ae060aa29c5f30be213d2a28c55122a21df2435c85310d5513e3ba864f0a9151360e381c50571512e2b9876b0aa6217aa24c30d2869511e13582bea88b0fcc1fb8486a8871b7c37885d0a88315cc9b091d50b1950fe2e085b50df94d861e29360a87b46042c6543b833650e68cf858ca86f15cc2ba8c0ea4df49bc18753bd86ee0dcc10293bca86b17e40f85433840a093aa18c209049d0b0634a82bd85820dfc15e542f84060d0aa16c2032857419c15d54298bde07c2a13c6250e95500e3849402a84b15fc3dc942387ba1ebaa10d1312731507e3108216a83b0eb48c4419d8af60f2c38b819c842b01ec10a541ba5a212aaa0cc687282f0f2c2bd879ea82b116c06153b1827e4ec294ac5c12529504e2ad877ca8231dac38582dd24821e72a07c6b509a506760b387a1225606728d6c0ed2359503603f8214a81717d40f554098e421eb28b5d16b0605501e10182baa80b0b741a68302a6c315cc9b045258ab614921b7c36f04ea0c0aa01c4cb0a32144aa00c7bf27ff1b9c3c853fd8cfe1e7a9fdc15d0a254fe622d80ff01854fde107925aa7eb1f742d953bb8aee4eea9f9c6bd20f94fc61df879ca7df24249cc53ed87421b343bd53eb83ae0b9418748998996146438484e911321e729e1c565076615fc3da83d923121eb43d7866927854f7e06c93dea7d30994083869507ba0afa9f3d00f06854f9617193e383ae0c3a9f0c6870f3d4f7e069802ca7bb04040bc53db83ae093a9ecc2e306254f5e37293cea7ab218448353d38e0605741a153d189f214fc24653cf87661efc9e6c5650f212196432846ea797055c27c53c98c521d429e3c85310454f1630e8216a78718648ed53c1a2521e7a9dfc4cf02794ef608082b8913f207444f53bb8e121e729dcc3a70abe19543be53b783ae4ecc9dac78105294ece0eb8310a47b1c2c16e81f50f3a48f419453b18d7a0c4a9d7c1f506514eb603d802ca757241c4498588a753037414c53a78a3616429d2c3cb0f3a4e8e895819aa743031432a8298a73f0e1414a4193818a064a9cec5570d861dea9cdc52908e54e66361907ca72b45843bd539390c2244a9c2c3cf057d4e0e38b879ca6db0f149b0c70b0f390bde17b885ca6b30b7442e5341873a155406781490325229e453891290cb219448351338bf207aa886c6c32201440e14982690ce943d62f886f90b8e19d2872c15d0e060d0285cc203057142662f781eaa10f179c9ab50478bde408602481eca00b08cc9ab4fe58bd64bda7cbd355080f20b40004133809a056a001d10d1f2e04cc9b0840726823f9400183f3085a439488190f50fe21fbc41991ff2386489484c85a10a0a071403d8249208e421c85c9357006a074c80282fb017201448999020a1eb4d849c950d38c1e07fa001d3411fca) (ReplayFast.packedGroup 6 0x7ac10d82f11dda401618d835f0e6a18ea6f7ce571e1a3d8c984846908623d32203c235080e421a424c02f00ae012c02a945d1d3e375472b8235000208d43f88833039e3bb22eac379070e37ba0e8c03b06f20e2c14c85470a6a07442ea82811092012c247809f200a493ca3b8b48a49f10f4a325005850211b45a4487781620342424c03b03a20de41c582990baa21242a38535200a0fec236848f10ed40166de84370d4a373a43bc03b249e07441bc838b053217544248281093236ac43b8379070e494c6de81cb00aa36b420a8def999a05241878ca690931a9c6e345e1a00a36e22eac5470a6a36a40258049008e123ca2e86a51c1210f4a3b8def1bfa14d42a18e0509ee137c66641d1a49e07442ea8e01092651fa2eac1d100761ff40178063011a1fc48c38833109237d42f085d49093061c0c491bf00a637f46f785df234a38123fec23f1bf51756a2e91fb1be90746927803b0ffa21242ea81d10d4a126471641d180c600bc35288771e12015c74d8235242607422eac02f09263cb412185d50fe212649c38e248bab17542a381870a7a14d42a18189230e20cc0e89287237e4bb477e52a7868a212a938c4072721334e1a2800090931ff435386a51e911ff6927803b005e1ff42f0823526ae20c41a28cd3254e08d42f0935710620d1441787ff050200bc044800700ba0344235884899a71ff411a85e126ae20c41a2924f007600bc24992992712018c24c8e249093389c2518f248ffb0a0401d802f06f20e2c14c8547030e14d42a181890ffa212410f9467237e014c2f781dd091e334c938846d1db23ad403080890fde21bc4558f190d5e1d5c27b86fca4e3087c6538e5d1c82391c03092f69cbb14d42a1927099a714d42a3848f06f2150c3ca84fd28d2329c6698ccd0d9a052472e546988da3b6478a8e4705fe197c6575467810e093a97bc5df25ca4802424c7fd0502021c927837907160a6442494751656519c2f592f71d59519e1bc85350f2a30fc353865f0122131461b4849a49e00ec1bc838b0532151c0c38535031246fc02985ef2132123c42482811d623b64114946890930a041bc8387047e519a3fec281249e00ec1bc838b0532151c0c38535070e0624a39823f0ffa21248df80530bde42642479467862630dc97b846d1e3d21263088219053e086c807823f05020de41c38e1d00023ab405887f31fca52044248311187a0b641ab8c308ffb51cc9278281010e00ec01782490ffa126435380908ffb3874a3380b1290e1fc43fe80d108da10dc7465487847e00bc9c354818e6a08fc140802f063600043f887f50ffa4704068846d1d1a015471e835f05fe3ab43ad8ea4a8e751cc1248e88a8e7493c0c38189201e3a248df8e211db221de2368876a8cf0de41c582990a8e14d4246812d012211ac5a4524fa49e519c11f869d1de1519e01d924f0d3a51cc1198ef0a49f00ec92794670d3a37640258f10a8cf0de41c582990a8e14d41fd848f28ce1a74a39cdd900923a8aa33c27f0d3a38446ec846d014230da929d25300ae012c6d852539b7a0124746524f87160e0492782bf007600bca3992530bc21a743538e111ea21254a338f34a8e70e2c1c0924f05760de414c8547030e14d40c491bf091e06240c391bf0d3a3844788828108da30dc12486a51ef951be24a8f50a4a71a74751524f80760de41c5829924a61a7492754638aea50eaa30c189030a51ba927d45d0a8e14d47088ea328c2518c6ec804b091e3c442368c37046e08849275463a8c2384401782351656074441788310ffe518aa34c46d186d518e1a2946302464e1c7195463a8c63842a30c5e11c2200bc10f81d1105e20c43ff834510f651840258dd928d2518e7a8846b28c551a610f85470a7a14d42a19387011246dc03184951e69518e068800701115186708802f1e224bb62369200a4a700ec1bc838b0532151c0c385350a8606248df804900a6123c34e8f111c22376472d846d0502494c0ee8ca724e3052427b8ccca4a730dc1148243249f3b347be861704310486929800080770de41c58299030e0624927803b038646fca3e802d024249c41409472a4e314d42a3848f07160e047068f8d24e20aec76482a7019e2902938c2490d3e3de2090c37907160a6401d8189030e070c01685350a8e46fc247924f070251e40908e0d1f1a3c34234892d1e9a49c4a2f8123057d49c615481231c6104861bc838b053214d42a38189030e00ec8df848f038600b40e5924f0702518c15d92ed290100ee927837907160a640c38381031249c4a2e947900760afc15d81c5005a0fcc0909477024624b2090d45d07e6383474f8f0d019a11a449694611e9a3de40909469046a375201dd45d030e0624a2f948125da3e3474f82a700763b240e2802d0b86518410c8f79043e51a2976d45f28f2151c0c3853d031211aca4394831ea2129c15383f525da3af2a43c547030e14f40c49369038a00b41fa84b0a90706240c284c1022d520670694738d3a3842a2ed47328ba3832938d24f06f20e2c14c8547030e0e0429a8189091a123c1f9802d038a0aec938936928be51cca418e0ca8e709f41408e9ea6d34da415482a51d994da62a3853d0a6a150c70f82a7236d49c60c48185097a045a927c37907160a642a38187070214d40c4927126d2493c15c948128e6070c8df802d091e)))) (q (q (ReplayFast.packedGroup 6 0x117433c863d0bce09f40dd83eb210e20ac6f386ad118e181c2188dc08d5b36e46d88379070e1e046ee83110d5a0bf46f18759195a1d1c6e545e18bce17842f3803d105f20c443d920081eb00ec07a945d105d51fe01a80311be951762f484b925114ae611a9086905f00ec07a882f000e38246e78f09006216ac95c8e9b210e179c418834525324e24031945ca573373c95c806300ba51767969449894638b295cc5f5251211742d5882f1e1202343f8918724021684249922d1e5938a6029944881eb001c1c58379052638a495c8e090b5606240c391bf1e120fac018945d09263cb403180f5011a0a7c3f7849911b24a4c716545d9ebe3e1428184931e5916ae11f8ee881eb00c4031808d0fde23648ff87f1093238b491691c3016203d42d58ec50faa3a540b08e78a57338a4a2e92b9092638147948f6f0062182c9169475847e3b92a2ec611007619241bc838b052617d40e1853d070214d495c945d28ea1eb49c884b90cea1e4436b86e70ba2006497154758a8618440c4818706f20e2c14991bf007617d40e186490a6a0e1c3ad84f50d76174426084bf12c651ce28b895aa8d312e433a545d8a8614f43088189030e46fc2fa8649070214d41c381850c7609240ec81d7067e12e40bc867527221eb43c084f502b6060a9c8c38b07021a5c24c82b8a573184401d864906f20e2c14985f50312061c0e18381257218ec12481d9005a126426082b90d2e24d43d182cf07d2253295cc03b0c920de41c582930bea06240c391bf0a8e0e0429a81850eb21d5c1f487910cea463c26281b69c53001c01d837907160a4c6d48dcf092618442fa8e291b6a092431d914724a71d646f351479b96451c6e04e299c5237028a3c5031bc53b561138db89c53183c6e585031bc63b546f349178d3e3c42090c7f10111001e09080070d3e3d9a46ac69f1e69048609092b91c52494c0188189030e46fc01d85f50386090c32491471c720fac2ec849909263894058805d27121fc43f7918710de2364204920111aa03dc26a845d1d720a7c33c861d043207640eb802d02b6392c0a18149122e1f528a3c121257238a48a392538312061c8df8dfd0d3e384401b92529c534ae4090869f1c5237d4708803524a7124c9298e00a4e337f4417c5f3105d38a60908243000e00c49388e291d314ba63548e02a573001c3548f44a4e351b412186250a8e14f429a8543250e4d1c34f806100ba3cd475c8e2504b2403a714c243268e1a7c02e8f67094638a28a3c03124a53e7e2a3853d094d04860908e338d3e3762441c0b11105048609085ff848236e2090c03b1bce17fc6de8da91c66048277ac4a3025938ce01e84931b82180c76a8de30c0619242ec84991c6636ac39b80691bba48942f88781110219d48c3933e9dab192430c87a309321a5c6d5829f016201a495c4e3389324a440348daa8fef08dc9c845ff80760e2c0c38379031246fc149869f1bb219242f9867908f604863548dc6800f00ec1c5818706f206242ff80071b5236f42f991bf052636c411b93910d3e20cc6ec88d10c9204843a18ddd1bce1e0433b41218312061c8df8db1046e176c93292e8800f090c3fb800702421a7c3548f111e023c7c7198e3989263bf2719c50308463c6497f8f148243090c0904007848600ec1c5818706f206248df8293000e04840c48187237e37d42ed869f24ca1aa47088e010926380a003c5f3000e06240c391bf0be61a7c3548ea3012220be23d9288800f00c4121827d27224d1c34f882f1062001c03187ff068a034422e86a90cf238cc3248f348fef00ec1c5818706f206243a487430e7a3b648df82931c721fdc77a4e398486385c75493470d3e018c02e8f9f1e76128c71c47f78312061c8df83f304861fdc4388e191d5a4d1c34f80611da91fde0c48187237e090c3fb8e1924e23ab23fbc7810be60fcc0c381890cee19ec2e591468bff00ec2ff87491b7200ec2ff945d0fed3b46a34861d0c323b42a34cf9f0c423b32a2ec0370bb218063f891870a3210222ffc5ff048651743f88345230e234c30091f0a8bb1fdc2ff4e339c66380c7a893890946389a719c493092a38449c48e328bff36e42ec8187048217fc315917111a2234c8c38833068a00046d48dad007a421c20492831b6213546ee80531f5b0c340ad45ff848217fc301945d0fe23eb400092e99b821aa4974545da30e18027d6c0011bb1180630286030c0217fc2ec86250d5251747d68dd91b824ba62498dc69f5b00dc95d92010812117426a94651f5a3e742498f549f5b17c476a8f9f25d23eb276ac5f10d5e21c47d18ed528cf192490e54659e763cfc4388f38a8bb0fcc1fa8444a6af047c08b52f78f020e2c1bc92350cfa4bb60f18292a4b3061c0c485cd24b1493e25f81b69cbb08b4047484989be31e20eac3fb1cba0754900440788d22d220f5c53d0951074624a8e308077074401d81eb1baa012474f88491e1a493c017945d008e101c72b524f84663bb2203d34309be3d8a0f5c1d106f20e2c14c803b10923c34706802f080e3a7c02981eb1ef2493c9298f3109461a7c7c65253848651b2927c1d106f20e2c14c803b10923c3470684071d3e014c0f58f790486395c718805d20ea3d8a0f5c1eb1bdf08fc77641eb9e1a101c74f85ef00021fc43f787f5230e47fc8e08def1e62470c76482490c2e) (q (ReplayFast.packedGroup 6 0xde41c581cb052605647d1947900aa10542ea8ef51c953e8e1f983790716072c14980f50076001c0ac8f5b0bd2061c0c48411005a07142e586771dea08d40188eb91e7e01843c092990bca3ce2455c0f5000e05647ad803b0a8e0e2c1bc853d0a6a150c7d18293250e4264031803126f2023475187ef25aa47fc99b4405811a1fc43f7918710de480420288ab0bc61354a324fa381ea05640c4818724a5169e07a803b000e05647ad827d0b4e3e8c74445a7a2f61fbc8ff87f104fa09cc01880f50076001c0ac8f5b047e4a9c2d393791f463a8c96a9337a3fa4bdc8e18e84a5ef0fcc0c38189038a10440164fa384e6151c0c3853d0a6a06248df84891c534b5425345a7a30e09f4139818703123a448df8efd07d648042d385e31e7238a472580c71f454a9e07a8159030e06240318e9124a746fc220517b82b245ec0318edd047e00028bdc03101153e8e8c387d5028610127adce091b9e3cb40c381891dea3a6c8df84429deb018c01882350bc34aac94c415981ea001c0ac8f490bc21a847be45e181ea05642f08448925745ec95c45e18076192400381591c1206240c383f50bc2071401680f507160de42f991bf05263a6c0dd827d0cf201547298dcf1c1200bc22e841b094604b47168b4b12560174058887702864cda0acc189030e0fd42f081c5005a03d401d838b06f217a40ac8649109209241498679082247f270ac6d70d7521262f483f50c9248742a38535070e150c968842d261a1c7424486bb0dae19d20acc0f502b23d6c3508fa282b3494c2a380f50a6a10b42448189030e0fd42f081c5005a00bc01d8543109237ec6fe8e05047e00043f89187250638543ad878125ee43d40ac84f69093494c216803b0bd206240c383f50bc20714016802f0c4603d44248f011dc23d1411f80010fe2461c419928325723d54048875b049218ea424d253085a06240c383f50bc2071401688490d423c42424c84908d200bc3508ef1047e00043f8918726f64c2475180531cb538de2bd93a490931a847b345e19dea03d471b8dc71b52178401d85e907ea151c0c385350a86062495386492716070c8df802d091236f4029867908d236b40ec8dcb09ee21229c5c03b0bc24a9c32480f50bd2151c1c583790a6a0a4c2169363891219e2953ce3724a703d46e386a11bb13bd671b8ed51b6938de41580f50bc2185401d85e907ea151c1c5818706f214d40c48e371bf2018477a84891c9e37f404687f10fde461c437928b1c22192433c8675052638140e19283005a174470a81d90dae4c32927c6a11e013e7641a928a9c6f03d42f08615007617a41fa85470716061c1bc8535070e150c0c48ef5091238dc32486790cea0a4c0e1802d0ba2076498686d70d761d643c84e3780620fd40c381891f3a070c01680531c6e018404687f10fde461c437928b1ea23c4472d846926123d9a7cec0311f3a3af475a8e85210e45ee8bd937a9f3b00c4030808d0fe21fbc419886f25163a8c8438f109deb10b42f04e379d7a1a8476645e181ea001c1c5818706f206247048dcf1e923b1411486a11efa178478491bf05263a6c129827d1dea2caa2f0c6a11efa0184114803108d202343f887ef230e21bc90085a1119a512207ac0070bc2373c71b838b01ea0e0424a82bf1f3a382471680b11efa0aa402e803101ee20143f993869f3b087c11493651d8938de00385e11c1203d47be8f2d0c0e373c01880632411178607a803b07160de41c085e90bc20a4c71b8da91bb23e742188dc1249e092415d8883290636aa927c63b1b96140c9298de29f3b185430991469c6f38dc07a8ced886233b277ccdf91d9a3ae44418e1e9c9f00c401b8dfc9c6f12540c48379071617841498273007617a407a8381030a048c08b829f0576185c12484bf0c7606dc1f083e90eb238dc11f94751dba140c77c4e3780024a9c16c45e189721782676c5470a7a12c2415c229047e3ac2356c6ad059e0b245a346ad96820b545ac45e199da10dc2f0882b043e1ab4977482b807619ec6768189030e17a433c85c90b9600b401784370bc203d41c58381249e20ac02982bb0862520c00087f1230e38dc6fe8e4f1c2938de71b8e4f1e223bf49b18e229c6f3ce47ce93631c6d393e81692bb1c9d493e01d8ced0312061c2f486790b92172c016802f086e17849278e8d1d323a9400092112575493e218938b00021fc4419937d1e2a421c70a4ced807619ec1bc8381030a1e04676812307d2493aa2ec60724594e2e9778dfb1dba3b6474480630bce4a62977c235213308fc7444ced807617a433c85bf086e178407a838b07020afc676821f045208fc10c8eb099db0e2c07a8381057e00ec33d87810bd219e42df837919da08649b48c2f07d20b546224ced81ea0e0429e803b0cf61e043d792ef071603d41c082bf007619ec0c481870bd219e42e485cb005a16fc21b8387030a33b419f824f02f2014c0c14ced87020e1c41591a3271601622f0c0f5007636a42f084b90cf517866de8dd90bd20e2c1c085e110560aec2f4882b1b6a0a9c6f387811b72070c6de85350a863774356909900a607746d684fd09c60bfc67650998bd2061c0c4802d0b9219e426289348d5b0de41c390990d5a51f2415c379070e185c124863b213251f437386ad80a60c4a2f0cdd91b62178431ec2331b7117862f48db10bc2) (ReplayFast.packedGroup 6 0x1784a308499057517860e28df9070251346f682a5137907560e18df5019e275c25e8922814b001c05180a5000e061c0c4802d03aa09041fa817f1cd23b742828ee483ab012c003812b1249029600381d522f602920eac09d1c120e2c1bc81c3002e07141498e9b28e209f449540a5813a3c24052800700960e2c0c383790a6a150c0c4812b03023d7c27b8e5309be256c169802d1696012414940a5800e012c095809d1c12001c1c5818706f20624492802d00920a4c9c68e9a813b012c21e80068097001c01d804b014a075404e8f4904961fda04ec007009607140ea81870312178404e8049005a21241208ee0909302a4492409d83aa380c02585e1000e07148bd85470a6a12241c58379052602740488237254e24aa2f0c007009607148bd803b014a19242a3853509120e2c0c383790312091c14980a1005a16ec33c41d5800e012c0e2917b0bc2075410f824b048e1aa47848e9b08d200f413e85e7105f20bc8fd41d58d5200ec02585470a6a001c0e2917b091202943fb900f0bc20e2c0c3837903123c24234803d262a0fd40168049008e0a4c74d8e5304fa179c0ea47f7a01e151c29e87f68bc3012c052803b0a8e14f42f0900f0d5238243fbc84909511786003804b04962902203c69f1c210296003804b080e151c29e84a7038a061c0c483f5014a00b2203c5e1080e3d4434f8f48880f001c02581c50a8e061c29e8189080e01247d14407800e012c2f087f70a8e14d40e2917b09120e2c1bc838105263e7c9b282bf1482420c0838406a107493c7884fa3805a3bd61fa84a68fef09cc44387f70139221e024947c8fef290413e90828bc3151c003853d086a129a04ece0304fa0242025c00707160e040c481850096027415d9356813b012c443809d0bc238a47d186a91e591786025811f000d05662a3853d0a6a150c700827d250d012e1bc838b0bc20a4c04e800700763bd40ac9369255651c497b827d266e1fdc418887b00964954a42404b8096469c8bd53379c5a0a9476252f79d0a0a9470e52ab8a8e14f496a91fd085e12a20accef507020e2c15c888706f21784149800702b227f413e80cf1d2228f421791fca4a73a14a3892631d350566003815922f7061c0c483f3009600b20acc09d1dea0e2c44383790bc20a4c003803b0a8e061c29e8535031212240ac802d254e51c496a84ac9deb0e2c44383790bc20a4c04e80070076151c0c3853d0a6a062470083f5095a45ec016804b09123bd28bdc00707020e2c15c85e11bea37e41108ded054a26f405389309eb71ecc3c84887910e10841bc838b0bc20a4c04e80070076151c29a8f5b1f3e3e8c929848928e245ec953c0a5013e2cd40678b2aa2f751c40c3818922f5494ea3881870312012c8bdc02d22f609f48d3c92b015624a28bdc6a91d353e8e01d837907161784149800725aa10ec8fe4f5b9bf237d41108f5b23fa1aa421d8e089eb74cc47088ef5a5aa29063548e08910f17241bc838b0bc20a4c01d85bb0a8e14d41f993629077151c21081ea8bc3001c2a381870a7a06240e18049005a0fd4254809d0312061c8df85470a6a12240e18007009200b40ac803b0bc237e408f860f00de06240c28117053e4894443883b03fe089c6fd45e18312061c0e18049005a17241fa91bf0bea151c29e8a410bc2047c06784a7125a19d435484b51e123c7c4b1824d261a3f949e74a4188d2178608f895282b30fd40038e011dfa11a44a9811f07ea3ae41c58381057238941528a40813b001c0c381890bc23c941fa809d03860124016409d82b23af4701800707160de41c08293012209f4110811f0572389c1528c2f013a517a0acc5e11e4a0564714c38b070206240c2811709460aea2f0c5e10842001c2a3853d023e12a2495c187031226e44dd802c8bc33af40c4818502b2045c14f85a7044e3b822d3c60f00de469a0accebd1c06001c1c5818706f20e040c482b91c4e0a9449a8931005a0124149809104fa2d0207ac4211f3d001e07a85a71b8e056479280631c52380c0038f5b0a8e14f425384a90e623af48078ef5043e178404845a78076001c07a81591eb6151c1c5818706f214f40c485a708ba24ac71484a709524b5414991bf1dea3e8c2348efd21331cc475a4fa39c021cc46fc4e29830e0624a3f91bf1c9d24ae2d3845d000e03d40ac8f5b0076151c1c5818706f214f40c48da908d236f48df82931c51169e01d800701ea05647ad85e90a8e061c29e85350312169c6d48dc1125636c48df84891b7a00f47cf86490cea12a46f387811bba178c900887323fe470c6da8ef58492403a495c5a70c7a24aa6fec107025924ae1bc838b03960a4c2d38da904fa00ec00380f502b23d6c0c38189125636b47cf92d523fa4bdc1f98055005a093c4dc492b82b203d42a3853d094e0de41c581cb052636a413e803b000e03d40ac8f5b0bd2151c0c381890c924b5433b91fd07e647a42088dcb005a286427085d59bce1e046ee45a781ea001c0ac8f5b030e06242d38e010baa08d49298df48bab018c0c381890baa37d48df8e4f1bfa22ae04687f1230e4aac90045d580c600ec1c58379039600d4149808d0fe21fbc8c391ff26fe37f43508e1125aa4bdc8e18df88b4f001c07a81591eb600ec2a3838b06f214d401888ab039608d449582930b4e122477e92d526f23c422d3c5a71156))) (q (ReplayFast.packedGroup 6 0x87c03b80470096185c415488787160e0403d82bf042d18f610f85e9047a01dc003801103de0084023804b03860e2c1c083870a860d04963882b00f6085c15f86490ba21b6c35d4077809e01da11ec04725de18f46d8413387e63a640e28547030e14f429a854303120154927802d250e01fc2828e6280ef17d414781ec808f05fc03b8133086a08f46ea888700ea087c0038233008e398a6eac075043e151c29e85350a86001c1198047250d221e03a821f0a0a001c11980471d3108f611e82271d82141475c423d844e39920e8c125012a001a099cee51cd210d42828edc80ef01dc057c011008a001a03bc0af1dd201dc1138ec4815f01dc120822b1d6101de0c38189038a01d48bd802d000e0fd4092843f00e711fc91b4047851e221a01dc0771e9a00ec74f80731baa10f47bc804704763bb2023c0771e9a01cc6ea84331e6210f47bc8f631c1a3c3401d8e9f0bce011c8c388d124ca1d24776404780ee3d340398dd508663cc421e8f791ec63834786803b1d3e179c021818708124d2426a8e57008e056c1788eed0e9246d2039cf63015e39f403985051e6102be6f780731e62018c7068f0d00763a7c2f3804302f6395c9a49211015d01ce7068f0d00763a7c02180771e9a10c47bc823d00e6023c0e88e5700763a7c03b8f4d08623de411e8e0d1e1a179c02181870fe2461c419840903a61354178815b02663d9a039c07700e63d320e8c03b1d3e01dc7a684311ef208f47b18e0d1e1a41d4039c05d03a100ee0398011009e00ea039ce0d1e1a01dc7a680731ef210f42188dd51e6200dc0318e7f1f1a4e5c10f82491d92023a7c6c0771e9a01cc7bc843d1baa10c479880631cae3e3410f8249015e3b2697e8ec89f1b01cc7bc80771e9a3d8c2188f311cfe3e342f7850325963e527c6c7571dab140c0014e7f80e63de403b8f4d1ec610c4798843d1baa38347868f912576140c7ca887d0ff2018c01b8eed1cba023c764821f0a0a3e32039c0771e9a39fc6ea84331ec63cc4039817d0a0a39f2039c0771e9a39fc6ea8f631daa3e443a18e0d1e1a10cc79886030386061c1bc83870312395c8b8821f0a0a39f4039802d0b760c4c0f74ed580ee3d3473f8dd508663cc43018f631c1a3c3477687491daa395c8b8821f045e140c2828ec91f2a3e3683b8e7c9dab02b49cb4e7f9c1a3c342ec86250386061c0c480371cfe3cc41fa924f005a3d8c76a805b20ea395c04787f1230e102495d84d51f5a3e4273fc2430c06018c7068f0d006e4832706c0771e9a39fc7068129040139fe03b8f4d0872375421b8f79048601dc7a684391baa00c42158f3100c610dc7bc8603241938c611482a5063a4e1c90c81fc8403014423e923683d70e2c1bc818901c6039c027829480ef38c41008e0d00ee12cc1c58379052a04940f54e319cfe38c46ea805d00ee3a7c01a8235011a1fc43f78eed106647fc9be8f91234e3cc4916821d0c163e347ca92ff1f31469e03b8e9f1baa00d411a8e7f1c62017404687ef10de080470691a700a20fcc9278ec924c610b47bc524f830e06240e280830059469e03b8e9f1e1a179c02184b30a6a151c2438e7f1c6208047068189249e375402e91a7011a3e8c3f88273230e03a40268e57234a3d8a927c38b06f20624022829501d1469e03b82351d3d44e614a81ea9f47179c021921323f539fe03b82011c1a12cc1c58379052a046c0f5c5470a6a062407380e100a2121a03bc2011c1a12cc2a381870a6a06240e1804f1cfe3b2403b91bf005a3c3424383f5246e3cc40f581191baa00dc39841eb840238340c4804f0966151c0c38077038600b41fa81ea80ef01dc25985470a7a12a40388dd51cfe3b2403b8f3104524a9203bc05b1cfe3b2403b807d010237547188e7d1f463c3401b82a5045202343f7886f03fa0c747764fa3885a1aa47bc4e7f8966151c29e8e7f00f63e8a841c245000139fe1008e0d009e070c2598547030e14f40c4802d07ea12a41008e0d0312013c25985350a8e061c8df848709ff046c91b4201818a080471890831cfe37541008e31018a00ec03081f300fa01e427f50839d9201ec0034e7f840238c40628e7e840308046ea80ed0966151c062853d095201dc01d420181da12cc2a380c50a7a08040038fa3810612a2100cec9045208027b3c01100750806058805d1d92080473e803127121fbc1528f6684033b24018805d1f464e243f887ef230e47fc8e18f31227221bc100831b210544e62d086051ef210b493e8f0ca1071fbc8ff8187030a470c798808102f13e8e1148ec89ecf06f446c886f03fe07f407985a902be1f427a8c2a516b53d262bd819a9dab3b241188f789cff01c401d4da99ea24a2c75e4a419e6a39fc2828f669257157c1d3877c91df059c38b8e82909344bc1f1483781064d923fbc185036d17861f081b689ff3b2473e8f311dda183c477404b800e012c6d580a580f236bc03e8dc10a0a372a025c007009637040418081070203b41c582b91b6a0a940528daf1b6a0e041c38db9067a089c18e8c4283ab44e40a540a58096370410f8007010636d40408da90162016c6dc82a51b5e0c7427f404b9b96001c0258db500fe14146d7404b9daa001c3078da90162016c41b4007800e02b4025409d80ce20da025c09d0096001c1c58379070202940e181c5052651c44dc81d504fa) (q (ReplayFast.packedGroup 6 0x14472385e7005e017c31e803b0a8e14f400087f1230e20cc9bf91fb08ba09cc96a812101cd04ce0088007009e0134028802f0c7a3ad47208e850bce00043f8918726923b02090c11b095903ce094807280bf18f402f882d1d8a048479680f30c1e0562079c05f105a3b1403080f3010e00ec24881331d35048602f882d1d8a018407981211e1200dc31e803b03121794008807d092238b40468e9b0fe21fbc147918710de03a497a845d25bd17961fa805f01e6061c0c485e51d3623060e1804f00591796079882d00be3b1431e806102423c2401b808d0fe2461c2f38491009a1794729482d80be03cc0908f090c7a20b41fa924f009a013c7298e9b0bce00047af87f1230e4692416c1211e1200dc31e803b03123cb4031882d1d360a3c02780e908ba22aa416c06302423c24248804d1ca6179c03180370c7a02343f891870bcb4d247af449182423c242f380370c7a06240468fa30fe209cc8c3933f01d1048631e803b030e06241f98051090a03a491b8273051e3a6c01a81211d8a0714927802d1e5a016c03d807f011a38b473c87f10fde20cc8ff91fb043a14342f28f7d1f0a3b444654121806a021c030808d0fe21fbc419886f23f64a2c2d08f7d119a38b408e84a3088d017e07980870076062409083f50d5212440178037006a493c6fa882d01d210ac147805e89231aa409080f31182124470683f50842493c0288e391e011246079812111820fd4248924f00a2245a460c8c10d5204845208e0d89263af4030863d0926128c7f78e2694832304248c6a9024218f470e93691c1a017404687ef10de124473448c181e604841fa924f009a1aa44608e4d0d3e124c72d48c18c7a04841fa924f01e6013c354803b00021fc48c38833148240b47318649092602447aa88c10be24b12731c3f5249e013c043838b0702387415f8259106d38760768e0d8d3e151c29e85350a8651bc8db48d5a05a2352479d33310f923567518ea91d4a192435785f1243920b6746813384ae01da090c0f300762354090802f006e00d4019882b0d5218f401d81891bea23cc074828f1d1a38f42f9841f09e63a640998ea524a6483c21141218d520484706882c948311748fb8df4905b18f401d81891e4a11fc039811d01d23894139828f00ba3a44046882d1181074e02e85db02363892090c03b0c9218f40088a4103a6117406d8121230e47dc3548df49483013c008863d0a8e14f429a854304e6036409088331182383494341218242176e0c4818500c6018402e8eb91c4a0adc08b41d3809e0134028863d03a61fc400041d38c7a00ec4198a411c8e3a342ed81d30cf20c042f88f149483461c01d8e0d1c9640b479c85f10cf123560798a4111aa383631e946c9c1309cc07448f39bea062447980e301d2047414780909beb11fc2428f00948300ec0178037006a1a7c520482b8a8e14f429a854303124a1c4158efc94830624788882b1d4523ce0c48e231c3a20ae2428407851e03a20acc02f245903ce00380f300f60564734863d000e03cc03d8159105623cc5208031080d2906003805b0c7a02343f7886f09220a9c0038079148123ce003805b1c123b147be80311f3905660798499000e03cc03d882b02b23cb47048ec511b300c439841598c7a23cc31e81590c0648b401892e882b318f441580f302b200ec003807900f63ae4738926d1e7618640dd8f3e82b3001c03d805b053e05647968eb911e612420acc00700b605647048ec50062183c9b54159800e016c3548e031d7a00c441a849081e720ac003805b004218f401d80f30bea05647968e251c0202c49c487ef10de23649318eb901ee0a7c1548f350c92187490e86490a8e14f44e4d295095251a4324801f00420de429a8883841a06ec8ed420d8a7a0e041c385430d761e043d64159800e016c31e81590c064ddc3019281210637ea0acc00700b618f47048e2d006202343f7886f02b239e403f8ec50c1e23320acc03b1c5a382400388831efa192407985f51056007c010808706f214d40ae850d010a3e1430e8159053e06ec8ed86490a8e14f470641bb8c9248c20acc05b0c7a00c404687ef11b24a4a079c82b000e016c31e838b0702061490f947f011a1fc4419815907da083414f82b9041e0afc03f820501e63a6c7048e2d1cf206ec13e80b10faa05845d740f387da001c02d863d28fe02343f788d9243e39f470e8df51cc602c4079816102ce27243e84e7d800e016c31e860300764d1c354933d24e2380a0accf2d02b22304748420d9cfa18f4a3f946d000e021c129820d00fe016c31e947f007602343f88833003e3a6c7048e2d1cf2421c94c88830a1a3c242f28f7d1f0a232e4658f809cff387410e8ea29cfb20ac98a863d1cfa13045964e7da43e39f416782c9036230d273ec2c9165539a6762869f1d99395e8ca877c9057109c00347fd898204b231ec03b0c7a011e11e8047043e012c6e78077046e36c231ec23d0b57090c2d5423d808e087c2a383790a7a14d42f4823d00ee001c025863d1056020c03d87fd0c924c343ac87570f22383633a8def897212a23fec21f047a01dc023804b0ffa08fc77847fd808e087c11e80770096001c41580830ffa375611f8edc8ffb181c023821f047a01dc02587fd0062001c02d92088c7b18f4023821f047a01dc025800700fe20aa31ec63d047a) (ReplayFast.packedGroup 6 0x102422e84d52509017e093807280bb010c2f391fa806b061c0c489bd137e00b2018c05f006210c401d805f024200c410b843701ea18f477e8035000e016c04687ef10de017403d8eb92516126479a405d8a7a03d429a85470a8600ec02f8121006210dc77e80351c02085c31e800700b602343f8883325724a1c3fa91c10fde21bc2f485a11e6a4a2c75c861704924b8c443863b05e20c6c39a835f1db900d631e803b031211fc039811d01d23894147805d006a3a42018c5470a7a073c25381cf01ea00ec02f803102b21cc47488617038a04842f4863d0c92074c77e83f3090a17442f2867483a700d402d81d282b303d40e78031024200ec31e81891d7201840ac81cb051e20ac07480371dba11742024159839e03d475c80610062048401d863d1d2200d477e848509fe4c5201ac035011a1fc48c381891f4605649bf41cf806204841fa924f084e232c1fa8121249e073c030805d1c3d073e1c083f50242493c1c582b90312061c213802d03864964018805f085a18f410681cf1c463ad474682a5006a26f404686390fde3c7c437923b25ea183478c41cf8386017c21683f50242493c31e8037011a1fc43f7918710de073c0fe845d26fe480497b920a83fb18f409083f5249e017c21681c3039e00dc04687ef10de0e041c582b90c2a062407482731f464bdc4de81ff03fa18e4306831b0e5e3aa20e7c1891d0a073c0ac8fa2841b08343508f011b5200dc41a420d83123a8c78880351f46023413987f101d2461c9c041cf9d0a3ad401a92e526fd00c618e863d024203d40038407043a016c00f80210076017c2f48e01006202343f7886f262a01ec75c928b1e6a192430886750ba208340e7431d8c7a048407a8007080e087402d802100be021c1c58381249e020403e842d057204b4727808d0fe20c746fc8df31bda38c46fd431d870e0e0419e8185063a3ad47328e1f07d611a4058894f163e4cec5bc431d8bb60c7473684911c35176e76c8e21092311a47a8431d87020e1c18e8e31067a388c2348b78880f016c0108f251c06493c040807d00623af47398e271c623b8210ed1fd000e016c07a812100be18f401d842d1c0200c404687ef10de087430885a100f601e475c8e711e7e12449598f3a843b1a8479a40f58242017c01d842101ea00c410b821d000e380c70285031c2e184c3508e110922386210ec03b00be048407a8217006a00dc21085470a7a087474684850bb648da10ec03b00be048407a80370c7a0624147873101d203842428eb52436046c7114217806a00dc0c484371c9e3a3423f840681eb018c090805f0c7a00ec0c482170c1603d421b847f00e604740748273051e02343f791ff1cfe3e8c711821d1e2103d630580f48e63092403b460b842e108401d805f0bd218f429e86490c1619d433b845d08fe1214139828f01ba1cc437d88ab00c63e8c84c48ab8312061415b807b022d1cc603188ab1d19182e09082170076182c21085470a7a04a42ed460b8312038c33980e08c0f008491445e58c2219242e685cf24b2083407981ce841b19241bc8535041a1e8c8ed4217800e00ec02f81210842085c2d0807900f61cc473285051d811686003801f0bd2184401086490ba2151c1c5853d0702168415c89c88b43001c00f85e90c22008432485d1070e150c2d0930d0bca1aec36d86d725c6487c33b45e5803e17a430880210c9217441bc85350e361d640e791db28d116862a3853d0492487c6f792d4842f018c31e808d0fea47043f791ff10de048401d805f0bd20e2c1c085e5057e182c30b922d0b42181c70892991cfe0924971821705e24014778460b88423be49b490d28bcb001c03d87311199073e2a3853d039e1a5a2edc11b095112462a3853d0376073e08984a882b3117470441338c2a0044003838b0702220c25182b882430044003804f009a0144017863d0bca048409981cf00c612442ed860b011e05643f791ff1cfd182e788935f1c45176e0088007009a00bca2e8e5a892351747784159a42605620e7cefd1c963a442488edc826700ec2f281210022001c027804d00a200bc31e85470a7a046c253847f01ce09cc0998063011e1fc43f7883323fe48942d0860723f63a8a099cefd1c963a449b78f28824300ec02f81210c2e14f42a38011000e220c15b85e50bd212a423f928901b2176c139804f009a0144017863d14821fc441981331c8e3a340e78ed8826700ec02f81210c2e14f42a38011000e220c15b85e5003217a4254847f251203642ed82730cfe013c0268051005e18f40998fa31d2104ce31e803b011a48b43f885a10c16461c41991fb1d1a235471e4121824204ca466d45d1d9904862f2801100be18f401d81f300c2048448b88cd26d229043f7886f251607fc3078f34948300bc04749178022001c324861127221a5444148cd87160e0415d8007031206147cf811d022d232e08d8e289107005c00c85e906f214d432485d10d2e220c416c67501be19da2f2c05f0862048602f8011000e013c028802f0c7a04842f280010fe2461c419882d1db2444c744482d8022001c028804d009e0de41c3830f0a8614d427b802f007620b4746902d26123a9422e8ead0eb61e0487a482d8c7a00ec0ac81cf26fa09cc78a93071e3d17967828e991dca12462f38f9682b3179c9aa41218022001c027804d1c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x39f6172802c9cf30ebc89f915b05ce1742739c567081a37ec27a4e718d7a0c5a714c7271c51394e15d8e53057d09c622a845704e139b613582c29cd30f743b887270e4a398a732c0510891398e8ad9319072139761de83b917f9396e027934c9ca701ec10d4e4f85ce0e42726c5b90b6a1cba725c4270881391e1c8915b04d21742720c3f71de938f6028841e8d6b1ad42e84e39881a121a719c58507be1ec2718c6910ba138b63768dec9c531c942e84e27899a13d2712c26926e5388e25c848a9c431c848394e1f8772454270ec7eb07c5386e83e813f0d7a13ea70cc5790335385e25c91e89c2312e493b4e0d8d164dca704c3d7072138160b38e038af20662700c40d1be937ee29f84869bf3197ca094df582ae13ea6f9c1df04b137be1718171068137b620684fa9bcf17446ec8211067d3776171876c85370c1414d4dd98e3a1c8c2e84dcb83ae09626e3c265052901ce3b591d6807f00fc0394dbd873651426dcc0611cb90dbe1ce836e9b6b01a49664db184924d9a6d6c3c927c1182e229860a892315c42484dab813250c247bc22f11ed1db61d793b28c8f1db43234263837e098a3e9c1bf0fa520fe0df883e8fb706fc3ed484387de210a228c3ef08a136a61d18882906b15ec41a47f5878a1fd23f0c57d0fc1176e2be85da87030ec41c0420d874e08320ffc58103fd07f62b181fc8087010c9bf41bb8c3206ea676c55727d92906020902c939317bc97149bf8456498a48bd0bd0e6e1cfc39e90ac8e63160c398411d8bea047202ac5f700a923561fa924e919b015c99a424d849a411a465c05723a523061e9919124c21eb2455c3dd0d22081c8b448878a9e12d42c748838aba516243dc19b10770aa4a0b483587961e72418c3a70abe2054898818f276241f2417c3b102ae1bcc189482b8406496a3fac57727051fb62bf83d90f591f8622984bb09591ea62bd912d22520664190879c8e630f6c08a81a48c1b15cc2c6460ba55a1222300c2e5065d179e3e791928bcb15c42a9858c8bb7158c25d859e8bab47840cc45a18b0a0f7c3d8817127ce049a0eac0b1007207522a3c5750ed6163c8eb88b90cfe44b492280ed033514f62c684ffa3aa1e72248c517229111de1ea90b8881316141ef87ac880f14b429b86ed279510160b883d706790e06373878e86d70e141ba81d705290cbe15d82bf01724eb2196c3af273e0c4218ec3af03ae4e7c9d9421d87364e72106c55f032107fe347871f0f5107f622984bb0919074e0c8881d12121df2099c133095907463398792839f1a242e841598fda066a099d24b00fa129a049c71f0125049e1ef92a8823b013c14781f081eb11dc240854881e717c4a3340af806e1764047860124e5029608d9274811b0cbc1b5832c80e71384180814a80ab01549894067830e0624460405f881a1122025c6e50f2100d623d8674806301e40bc402f8062017c039804b011a37041fa8067005e00ec0c38189014a00d40e180ae806b00c402f808d1b82019c01d8073009636ac6da82a5005e029431e842707020e2c15c824f006902be213802c814b151c29e81330959012e018805f1b96019c025803b011a37042168dbd07ea18f49278731009a36c46d6934b1b71023601780731075019e02f8031041a00be039803100be372c025863d00760e2c1c0847f00ce0ae40468dc107ea493c215802f009a013c6de811d1b5a36c407384df04e64d0a046c03100be02946e7803b0096180c07980510119029601d807307160e0403382bf0c920ae4018805f009611fc6e5863d0bd21cc421b92d50cea36c46de827300864d0c26e85d480cf01cc018805f009600ec03380a50c2e33b444180f2814b00c402f8dcf1c6600c402f8dcf00ce0294025803b08fe01cc6d58dcb0c7a124c30e8dc1043201a43019225110a234c2118ddd0be24a24147825880cf00c402f80731b5636d403380af1b8218f48ef40af8926376434f84311b9d029602f8031009600ec00880f280e700c402f80a50062017c025863d030a02bc925829f00e636d471485a71b8101ce03980af115603d2039c0af0062017c6e5804b0c7a00ec23f80730402039c017804d009e36f41398dad26de36c207ac05f006237646e5804b0c7a00ec2a3853d0a6a150c25383f5249e00bc028804d009e36f46d684f71b62137c2f3934301ea09cc6ee869f1b9e4c1c6f340af8062017c08d804a80bf0744057863d0076061c0c4809b000e017c91b8485024e071401681d304962492093c0af0312026c00380e104e600ec91b848508ba07fc31e8185039e492c714829f024e04840ac41cf8136001c057803b03fe06241c5818707020ae40e792f7126224d401641cf8c7a00ec057809b000e017c91b845d090a0624070827303fa048421a81cf1e1107f60c480e104e648dc22e863d024207f20e9d23700760624070827308ba07fc31e81d31d363c24090c5e70241085e06e8674841b371c3548dce83ff062414780e083fb3bf475a921b1c45074e0c480e308ba038413981cf0bb2048498b41cf8d523c020accefd0b4e3ad2093c5470a7a14d42a192870b4e3a12090c043105d02366de808d023b00c4094804a81eb40b418087e0811b176401d847f0c7a01cc073802f009a013c1398dad1b6201749a188311066138c43d88d11bba18ac2f887351bce1e0402185e726fe) (q (ReplayFast.packedGroup 6 0x3d429fbc69b0ef94fd69a4853f23d120fe37486d91c61190e321883ea27b44f4832830120f94fbe3748766a7db0e7c2ac8149031d4f9e43493e187720f8a8b1c3a70abe205489891629ea30f2c7a84e05878638129e8c8fd115d458e10691630ef94f16a0f93c50f614bfe1ed92fea79f184c39953cb902a063a80dc30120354f1e02b9338a76f2054898913d05fe41f2195c1670af20cac9e38198a76717ac37c53b1a76234bc1aa8d58a7630d2c1a78d3aa75b0f3c1f453a58dd21742918c55f074e48c4106535385320a540279352a74708dc11a8fcca7430fe41f984f4a7231b9c2b592e4a71b013c026830e8bff4e342ff8d6ea71b1c5c3878da4a5c74b8c4334e318d1638c2300d3130c014e2e32584b0a5cb0ec49728794a70f0ec400c944327070c4c0298310a7031edc8c9537f804e00640704f9183ba3e423d4c3c50f52204a9bec57b079606629bdc3b10de615a43ca537987961ea29bbc18126d13d261e58f48a6df159c247853f09f94da69998049061d4d9e7b388669cdb170c30c8e6d00594d961178fc6a6c7161408a84530d2a4d7e25c84aca41b48342f785eb06294d5e33f80ed05794d56a0d82bca697171c2df872ea69310348cb53478be219da9a1c6210e5d4cfe7c0879ea62f1e8c98b533d84d6505299dc1c7038a0aea97bc80125ed4cde9e38326a66b505c1e5857b27454cce18792ef03d94c662fa8676a57f1dd495f531785620cfa989c68d0d261742984c5bf0ced49a689492690ed60f0c89691291e920c8c076885d04b60afa983c17702ea00b297fc1150e623e7c03f82b8a5fb0e1415f4f9585c63e5297bc2bd288e083c0164323878a15ec41a83230331393e3b98e4e9f3f0afc15c861d04353d6e1d886e71eb52b562b587930cce3e7a568cad115aa00b27b3c57b079644b48948f66a5eb0f64a0452ef861e17e418941a1834223ea704c2e31c114ba62ad865f0efd0dc64138370a5cb0c442fa8e9084e309c41c852e3a25220d27cec5f522d907ee0a98f9c83f307ec0fc93f4a5bf054418952cd80a2497a963c72106814b1689d907ca573159c24352b38e1e132c28c81670a254ab6403814a8faf1f5c0475231903a48c2955c5410a6613da954c5852299483e308920ea54f20f41f152a58e1e132c2eac5790ba949ce344927280eb01c403a82b8a533160c8a6529382e64fda943c385060e0a527cfc76f081203ac2c286191f3d4a1620f938f00a20a4a8ebc3af03c6475a940c61d0d2d49f63db83e8a4eb16043d787ad0d1238a2939c68f288549c61d786f10cde1e3a7bcc70302ba3de2936c23f048608a484652698cfe505a933c7091c6d498e1d3913ca4c3109425552559cfe174241fc83f0fb1494e3ad87c49b9f0f2c2bd9269282d17fe3848d6a8b5716ac2ff8dcea49f1a5483986211ca544ae1e5912a9e7f0e9c79f523b85c60cf2738c3a71ce1477e06291de83a70e9c2af81d2a46324243bf5229a2521fd290fceb120dd48666dd82411ba5484e29685310961484637b8310a41f184c3d8520d8c7623d430987aaa4170e9c904d13d103a4fba8fec4d30a91073e2c081ff039e1eba8fdc57907961fd40b39268a3ef0f249dd51ed860a0e428f5c13f030547862c18eb1034a12b40b791eaa3bf1fa41064f3b874e3cea8ebc0450525474e03c91eca257099415c916901da19fc8958f48a36f084415d51b5857e0ae430e91a780ea086a8d2c8150319465608a9244a25744aca0b507587ba41d28bdc721081145be270877aa29315dc6d6512f87b644fa87ad3c521e9444e2ad846b0ef943d683882150955379e1718f3122821dcc6f34e71a27a41f409f8e70a1cb159c9e848d78b0a0f7c46b50d387361dea0f9c1f3057942f60bd87309bcf0b8c8a083d50eea379a85cc6ed215b055c18a509983ae0a5a843c7b3232541d6348868b1cf141663d9872124ce1e42823c6eb03be0c52816c425088140161368e7e9fdf116434486529f5b0ec49db4fa38e064fea7cfd14d23b53e760ee83149d5b1c0c83948d791ae3ab47194f998de637b27cbc78106293e5610184049f23054c1874f8d8c721d9a7c0ce1d122918061be83850c013df60ae833c9ef349a441a4f67906a43940cc4f638a5e14fc2474f0982ae0b947844f5f82fe049c0db4f55839239f2796c3bf1e593d46a0b91ad1e913d3676681b69e7f44c440a855f041a1df40628655269d3a1634a8e849e7744c440a83af0abe20c4106877d070a4e8279ac77504d20e42798c3af03ca1bac1884f2d91fa2424792c7a91c393c660b790589e2b1c847544f118db60c4a786c1e50dd60c52784c16b277d3ac60888eb09e0b03148e44ef98abe1df2710ce210bcd3bd61e3819a9003044c4004ef1830e0b9489f4ee98abe0e9c774818e9d37043c74d4eed83c6054c18a4ee9a2ca41f276ccee91db2321a774c35b069e35aa772c07f04313b7637b83129db30d446324ed1870a0aea766c1710e6138e62b38e389d930c5446684fa9d8b44bc0cd4ec1815a3af60ae81829d730eec1de8be29d6b0ebc1c2830505253ac6085802c91af3a5446b807b024d3ab68b788d700fe0692754c5810f593a961a88bfc9d470e141bb838b1cc53a7e1c2837706213a6e084802c9d330b9c35d4e9186220c4c02981ec9d1b19846674e8985ce1b6c8ec4e8587ba466a73fc4590ca5) (ReplayFast.packedGroup 6 0x1ec10a559b8a76151425355998aa2153c63f4e53870a0b8c7295597874e33229cfc0e303c64e7c9c652fb899e4beaab9c2e72ae538260c28e08a433486411f82431dd556561cc8190ab27071c14a5575aaea2c4a98ec655005d085610a931d26e13f6e2a7854d17213f2e7e5823f04823f6a7e5cfcb048642aaac8c5eb0bde0c42ac7c5510a9a3602ac6c3cd079e41c2ac5c51b0a2e3072943c3af250d562617281789b3f146c28b8d9ea4db0ec4a2187949f9b15cc29e4fc3a4da3f0c11582411f7d3f0e9368fc3044e3f32827c56b090d3f06172838905ce47f27dbd04f1f8208847db504f846a08a48275587873251eaac2c15d2871560eac18b14aa87070caa155839b522c7aac0c1dd00b155fe06d802caafb0b8c1ec833ca5f70b9497d557b8bea4082abcd077057955de7028b56aaeb2c541688b1caae71b848e655718aa2153c5cb556f919a13dc18684f4a5bf1b8496f4e47875e391aab6c89b09c955ae6bb8da9198d55a67028d5caa8707141275477902a36a201dd477007538f62f98e3caa7f54fcaa18bbf06a22ed2ab3c3d90e4a5312ab2c1672871467e8cf8198a87315d4a1c81989d8b0ef476255639c521ec2981c77105c64c0aab0c19f0305557e0a9814d1d6155761c28377062d556e0f285eb065955660a681531001555e172814d0279555603c807b2475554e5ad82c7169155467028cf4aa9f1544869554d9c0a2dda73ed15b1cfa0e422e0c5c10b6a1bda908c1c303924842aa5c07900e2060a908c5cf0b7a4842aa4c21d07364542aa3c575033555162ba83bd02b1550e1ad834f17fd55065d8834f17b554fe5db8c0b06a62fe20cbc575032d54f65e4835117a54ebe1e093aeaa77146c59d55398a3654de28b8d7ea87715d41de943aaa6b14fc2584edd86261abc9778edcaa670e5c1cd8b50aa6315c4287552f992e0e94685552d8b9a170c3974f51a25244b413283d51ea15436053862f2a1954ae9f69529a582381200ec01d0022056a9d2c6d92749549e22980dd097a4722a92c4ad0a9213349894ad587be2b52a91c5690b0247743c691890cca0dcc34787aea2f715a48bd551f83fe1604a8f866723b954861df83bd184d547e993948b06e61eb29fed3fd26a948f61a5923c83d32334a0581e9091554762b486650f21546e25e92b0aa230eb41f454d38362544277cc3a7102a44c41068ef9018a534aa88d51123262d7c1e994d505922d32a8ccdad22c237e2a88c1b12a222e9c5be81a923f62c8aa88d32306ea0eb41d581b12a21545e1019515820e0ae2a89d1610ef954461e68ba7174a2d3445888fd1ece06a4591550f82e6083c1a1475f8bd217c43af550d8416095aa85c5e922d9542689b8332aa0f080c83384768063541401853b1a762319462c834918e152a6a548d4a866b0d246a54137866a04daa82c023003a045a35ad14d0d6a1522a81c35506b23612a80c4a3093210faa7fc66f0dc61e3aa7dc0ad049d2b560c2877122b62b5209bc13729f553f60ee80a1049d53ee35b82eea9f30b74195c3c3065553de2b484f4a8cb05b4a3254f58dda4dd291fc167247d50261ea9408a9e70eb41e6949aa9e30eb402554ef8a0e0662a76ccef069233eaa75c39b0ef923fe30f88fea9d309741ce88408eff0e843bf4f7987aa080c1e5857b10563de419f4e8d9d1a36543318cde9d1b197c74641d187660742435c2dd07724f844358328a99f0764a6754e787661b5c3c854e587660e42a71c1390a915386149864929bf17d433a54dd804a007c08b54db87b21604a6886890f615366334866f1c51535e39087b0a9ab0eac1f454d38caa0a5a9acc3c126b153462c085d11c521a3c3d854cf81be0a4aa66c3d329971eec1f454c9a2c621a2a63c34927c152461d9867326a641aa9fdc3cf07564feaa47d48f1a765244697548fa98e5244a4754c79b0a0d346ac54c585d60cfaa61c20329830f5489554bf85ba0c0a813c52d204d52f610183d522d14cfe1df933ea977134435d54b9a93e1e7aa5bc77305da0e42a5ac023002a038aa59d12d22523d4202fc63900bd52c61ca9496a95f02b422054ad8caa1af43bf54ab8dca41aaa54c3491ad9529e1d08df8a94b4fb48b28ceca94705c4837549f874e527aa50c1d901420962a4fc90f122a38769db8e1ca93b070c0e28250809715a4025549b8f820fa2a4cc04501c5525e1df949586ae0f8a459c7171165524e4339129277552461a483511a91523e1ab8d6aa90f44b48948f49282e03b4a43548d815a060aa45c093290715aca4154898dca1d82a43c67f058552160b88126a90719b4371878ca64f15ac3c987910cce19b499346158c2a1742a40c4cb09cd45ee372878c91071ecc8bd481b85ba206c441547f8f1e171c2db85690df94c5e1018477057a0e1498b547d8c72095aa3cc3d5040651e44138913106a505c381867f285551e61e5857b1e920664a3ac0ed02ba51bea3784769da3065c0ae942f10561e8c768547197e20d245fe4f1587b23c52a37c38510553aa61ec87210f763aa2a36c3491add4ede1d393b6a8cb0ba4415546184ea2172a2fc7bb232548fe1e28717247e1fd22d0c7210b41517610782b8a8b30cc415c545185d20e42a24c5ef03dd50c636c91cca83f03148f4541b83021122a09cf6711fa454aa04d12d22523d9c1c28f50a7f709948b1890f1042))) (q (ReplayFast.packedGroup 6 0x70c43e862d0ba2181c00c9449006e216476d4037806e018c0479077124a21641148eb2811f023c42cc23f1249023e77385051cd5018e178873500c623cc10d831b1df608fc1af8859011d23ce7698229124921f63ff85ef09322394479803725963dc47d392bb226a21f476987f920bd23ce78e861324fd239624c87730ede4e5c95586f691c312e43c547ff887a17bc24c88e10c76184c3ff8dcc91c323846f58de491c3140c6e647ff8a0637923c5c7750ede19d2243c4990a8a14cc2448077090d196e2e9929c8017238447288c70ffe002c068431f863e319a2e9c1c30bde185224cc78b0ba612647938a9b04923cbc3ba876f0d4a3ccc2fa94688933087c54d82490cb61e2c0e188390bea17e471784991e961a947a7449991e61a9424c48f3806e3e0c7b088f3250538be71785d3153609240e18eff1e1620e42fa96129c5f174c54d82490eea1dcc0e183f30bf6487441c8f370d3e3cba6dfc6a91e5d20e63ba877307ea56d23c5c6a70d52174c54d82490ee63cbc7bd86a107ea17d4a338f7e8cb7174c54d8249015a1dd43b981c31ba637141fa86230ba217d43528dd68ba7087c056865b153609246e98dbb1b9a1d242e988cf23fe180c3ba876f0d4a375c2fa8675006a11746df917310fd174e93296030ba600d46df465b843e1e2c32d8f130bfa0d8232dc0630cb62a6c1248f0b006e38bc3f8918710723d8495d85031f063e1c3aa8f8a9c5f087c047483980c61fbc8ff860925463e1a3c1c69f1de5196e3018063043e48ba304c7730ee223e2201c65b080500d63ba876f0d521a946e480351bad1266249960a813b018424c8f2f092612547bf8e2f0c124a2c41c809d068a1e0a24cd331243612647bf529d9e26186c7bf842b0d423d2a54dc0ad1536095a24cc4991c5d3406030929d1ca92a6e3188a9a961716747a34a9b838617bc30a8d012c2a1dd43b98f130ba22a6c77f8037043e1dcc3b88b0b0e521d647a14b0b9d763cf495a8839068a36e254dd46b2c2e18e41c48383067e1dc4b0d877115361c5c58587411d852a6e1c48383067e1dc454d561b863e2a6ab0bc21f1da6585c9988fa0a8d718e493fc7730ee21ca2680d46b2c2a02b40e18dd30bde49fc6db838d07061dc41c4862f0c26184419f8de5057634046ed527f8c2a49fc6f287730ee21ca46f5c7591bd549fe6e28db7043e49fa30ac7750ee60fd430a561987ea23fab0ac0ad04ae585476f8eb3043e5864308961aac333acc10f96192c374cc47795619843e585e3ba87710d2e0a7c2d356158eea1dcc0e183f528d63bac2f78614a8d702b4a354d01863e0a9c67e87091a010c9618f83251cd52a6e55287091535584e3528f0e8e7b1cf43a48efaac231a7c7a9560f82fe39eab06c73f0e7a3b9a789c7750ee6070c1f985fb0ba118ae2ee84dd08ce100a302c775071a0e0c3b886050d3e3bcc354861b0d2e46a4771460587ea1dd42a28773071e14ec29981c30c0a23fc2e885fd0c3618ac34f8f128c57176434f862b0e7e3e82b05c69f1f1d18162fa85f92c1618143528ecaac171a9497c8f928baf17642eb8f16ac13130c9c75453875a514a44ac895103a36a2b03c4b50cbe395ab02c6630cc22e5ab01c5d924c951661c29458abdf0efc2a895eeac031a1c03955ff874a198472b50758ee241d2ab1c3d52ac550061d88565280157f6434886d2bf32054898889325af240483e51bb86a24f8288bc4532375408e17d82fd2045423e4e589d10692270a82fc06125ad414e28b85e49f9f20549314f819f024fc27e2c56109e93eee2ba858f23aa20d2298c53f0a6213d211cd5f9222d08961128fbb1f9e088c7e24225844a08e41169052844b417c112908e89ff15cc27f55fba162420411c8fe0abf3441426e90d4abef197c88255f5a302162a8d2d1a51175514e3e187908b13157c2c4917f20f94baea2986750eea4baaaf9d26325820662af8c62906a61d4aaf7c39b0c1a3f3445d88c522621facaf6d0d30e760f8aaf5c2e326e918061738600abd31b9cad3548b8f6645ec20486672915547e3d9951ea9e31f04a7855e787ba1eaaaf2c68f0b02129aaf1c62d087d57863339372abbf19b43778794abbb0f2c9dd55db872a5252920c76b04ba49046d655d98ae2146c2c655d7873e063aaeac3c91f994ace2bc92b29f33055c7cc519b87b6466a057c063015d565e1cc9596a9ff0ecca7f524d8eaa4932706c26d1c19574e086933ca9770bb4a5d50058d1a4012ae8c38b005e19541bc82988a8f0f2c2a3432fa6760cba44cc577113150461e294109caf154472b55cf882a4bec01652a787324a9aa5bc187296d573645d85e4ab4715ccad1858cab970e943bd55c987460642ae3c5730aea2f0aae2c3730681565e1d19596ab87006c00880e8a54f4a9c0c84135826a060aae0c53b095156fe2b98575165114968b28524ab7b205410680c5075e0a641c28830ab7720c41068385224d14f62ba83cb0a7955deabb8b16ab7333d4adbd1fb1a1954d629b9534a33f467c2c755b58c461742ad9c5171a3956c628b8d80ab5f47ec65955ad8a2e301a92ac1c924a938f62428e3ca4ab0e141739254ab5714fc29884f8ab530e8c0c755a787621e5227fc4ff0b1d56962b9860d077e568e9e088b8ab4315cc9f854a387ae528aac9c1c32b25567e49482c5126156761df8072842b) (q (ReplayFast.packedGroup 6 0xd601a80371e261aa432d8f2f0c221a8479b4035884212cc3ba803707e61dcc2fd806f006e3c4c2fd8061006a1a846e986111bb5018635384990d521a840478f8f1d9e018403b88d900d1023e01b8f13093218447bd8ec700ee23647054069a662384a031cf130ba607ba030c2291d9d00de01b86a700c100de03480370ba6023c7bd4037806e021c03084b3088100de01b80630ba6018425984870d4e05f4799406380c6018401b8dbe80c7018c047c6a900c101a603084b3090e05f2031c06307ea0184259848709321dd41c687730706070c7bd8f0b1ba601dc2fa8e0b107217442348ec70c363dfc15d82a701522d6a031c3f500c21dd43b981c300c601a40478f0b1efe186c2e885f91f063d843158879101605fc0c08e7b1caa3bac17f92dc811f1a8c030406980c21a8c6e940638d36018601b8063015e018403483611e5d01a62e9843d1b8901860578063006e01a4797803709320e0c1c48edf1e56018430986170c5a3cf475d833f0e8208b418f4061806e3b7c2f7806109321dd43b9876f0386174411f89f30cbe12e44ed40698ba602bc0318499071a0e0c0478069013a3b1a047c5d30452023c76340af80c61a94030c03700c23ccc2fa88e080c312643ba877303860fd42e980af1e163dec03b85f51c1620e42e8803d1d8e17f430d8f7f054e01841b0c4331ba50186114806126d502be2498499071a0e0c05780690456090c2198db6815f070c057960b0bea20e430240af919e21bc0e1869f1f1e17d441c8ecf137e125471a408f89320e341c18069a35220da031c7750ede121c05780371e4e174c2014037806e1084acd8069006e018c21084990a8a14ec254900f1d7e089c771406980d2018c01b8487084212643ba85450ee614ec3b881c306c2023c2f786110ba200649a6878b0d2e12a4807811508463b2c1138eee88470e0c3b8846715c644ac4cd406980d20d8621080372b3501a60348499201e3adc03182271db501a601b84210a8a5702031c06900c600dc1b0406980c600dc24387750ede17bc03486751e1d0d8678186a91e1507be308959a80d300dc03186a71e05018e01b848707da12643ba87730ede1dc40e18063008201a42ef81ef0bde0d842338c7f13b6275464092010ba221cc2fe862d0c22184c63e869b0cae3e8438288c686c307bc2f7806900c604fc01b84870932070c1b092ab0ee61dbc37b87571e8e140c7ac4361827e1dd43b985330ede150427e8f5709c6108c32f8c8283df01a4031813f006e121c24c85330ede15041b085f909fa17643518f5709c607ba2eccf4b1f06119c2718c7886c301a42ef8063008200dc24383ed09321dd43b9876f0ee2070c1b08f4b08ce31fc4ed89d51902480432b85d110e61a6c2fe886f1efe231c90e86191d8e3e1c38991f286c31a9403440afa9be3d3a034c063027e00dc243842109321dd43b981c3255602bc2fc83610bb2137c4f180688bb31dd43b786751ec902be031813f255600dc2438421087e05f4057406fa43a566a031c4990a661504031939709ea01ba2ebc6a91ef5108e63f89db18f21744361862d18f9100e3528f4a80df01bc0318037090e05f47a78499272e3d5c3b78f4709ba07be641865f18f105f63ba876f29bd01be24c8063272e00dc24387750ede01bc233808f0bde19d4057c5ef09321dd43b981c31f2602bc2e886170c223b2c9988f8e815f278c26e8f64811f00dc210843e80df00dc243849918f2126401b84870ede31fc2ab87711902276c21087750ee60e0c1c481c3087e17bc2e886170c5a184c19f8c7d18c21b0c1e2889880c73944722849900c6140c7304069abc61742031c50500c638ec30790771c85018e3b987710a0a38ec83b8e4300de489492e88850636234c39988f70c26395201bc49900c601a40478603015e4e5c1b08735006e47c48b888cf23fe141471d85031cc241dc8e18e42806f018c01b85051cdd00de01b817f08421112057c06900c600dc21080af1e2e141473781ef09c239240be844483df3c5c2a0853309ea12641bd8389088a05f472485d91db502be047806900c602bc0f784dd09be378472f817d0a0a3a020f7c08f0bae018c2a0853309ea180c0348037084212641bd876f071227746418445009221640be831303de315c2fa84031dee413472f44038c060fb421187430d8223444679171118e461c2018e5890b3180c2828e6b0e9245f494845d986260bfc62b408f806e018c210808f08890d862fc88e480d300dc90c8063006e01a4047c5052c1d01a6034850500c501a6034817f1cce08bc735406980c601a4120806d8a063bea034c0630a0a126483b82411cd5018e24c806300d217647838ee704823b9c3a28f710c064be446888cf230e21bc8ff8a4106c239446e6808f1d8641dc0368e76811f3a5c04747ff8ede1dc43e24607a306162a1b0c60306c101a60318f711eda17e447287551eed018e78385d900c601a47b445d9806e3d82034c5d909323b9cb0682412c06233c8ff86071d86403c034460780de237a047c17d1ced01a643f80691c55018e01b869f1ec100de26087ff0bde12643ba877307061dc41c481c3006e1c0c03188e5011e3db4773873b047e323c4f787170ba2319c30b833e811f140c01b40638bde12643ba8773038618b42e88503124a08fc77340378ffe17bc24c87750ee6) (ReplayFast.packedGroup 6 0x152c01d84d88a4b132c1f980190ad6009c0718ff51c0e152c01d87891ffe118444488b909b3162c4b1431f803215ac01380e30ad2047c01583f3063e16247fa84d909ae3fac29290008b131f042c4846d09ae44143c491088b131f042c4431f823e1f0418f85890076258c2a584630c0625eca2592ae8c070f4c243c7c12a210c7e08f87c1003215ac01380e32005047e296811f129906760d58116807712fc2be819d0b3e159418f803b12e5067625f83f507e6110430185c30b7606743df8498833b12fc243857d07ea0fdc25485c30b92181434b82b7022a19fc07683f30882180c2dd84990eb205fc1a1836113622c440ce8aa08c57008400c9237000d183e2b2857f0f6a167a302c6030b8616ec1fa83f30f7252bc31d460387ea0fcc25f843e8bf304a400345dfa2c208722ecc65f0cc228522e9c36112e5166e1bf82928b330f3c9034597879e45a22cac75501d516261f990d08a530f6498b45258dce056a263c6e507e60fe4a7b44938aea0f0c8cf44878afa390221ec43d24c511a617183af27c510e62928da8886f0eaca664423837e070442043618872119c01dc03b063f0fd41f984c708d100ee211831f007610dc243836112b5121e2cc859b21d910de18f803b086e0d8424384930afa4532249cf450b3a3dca243cb0b1eed10de4ad8423884610dc2968486886f0fcc1fc8436890f10e44b1811f87ea0fdc1f984c10952047c220440b87ea0fcc20544398076157c26f848708720fcc45d88152262083449580c50caa388a243c31f090e22ec40a9131041a11b449544878076157c26f44398076157c26f831f07e622ec21c8487159d0c7e01d831f09261304294453387ea0fcc31c80ad0889124e249803b07ea0fcc86790c1218a10fc3ac85032199124e01d831f0abe119c249820d102a22ec26fc5710b1d124e01d83f30a660c7c23383a7018a124c26f8ad9091619542b88e5689bf00ec18f84df08cd124e062803b0a660c7c233859509be00ec1f9831f08ce1ddc2c484931176121c2b6459587e61ddc2dd83f507ee17348f4848b26561bdc32a867f219624ac48287e7213e1d143554533898214ca2c4d3a715b1150625c89528a6700ec18f852988ce12e44a984df874e157cb038df90cbe14a443244dd8d861622249c493027e482c9318acf103a242483e86bd2741124e1f983f90926241c44985910a3a13dc5674493874e0fcc1fc907d273a1af427e8ace863f124c2ce8599063d124e1f990cf1e063c0426e446787ea0fcc4b1840b898211a2117c3bf07c500ee25983f307ea08bc22080a90076102c2b1896280771ddc2e485bb0032009c33a80e312a6119c4b1857d07e612cc01d84df08d64354787849289bf0fcc7fb8dff092513762cb84938b364532117c4b307e60fd42208571045e22ec40a91310926083449580c50caa122c26e422f89660fcc1fa84410abe163426f822f0a3f02a4a3944df896a13760548952893302b431d4493874e205489891130419121e40a91311c36498a234c0a9088110de21b84f488cf11a423381d2887b45944954439902a44c493184e320f9108e1f983f90ac2108c21bc4f708671af409f8ee888470fcc1fc8fc488170fdc1f994450912100e32a8383818a074a1b0c4dd09be3ba218fc3f31e3e3c8c2ca914c845f0fdc1f983f90ace13d495c84890d7a1954062923083df138c205417d808a3992057c6af1d2a0cec39787330eaa464a04ec6490c9a0afa047c5b50b7e19e2037c0b11b6901b637995ea80c70e9433085510ef900de2b29452806b015c01988d528b500ce0e187730eea126401b83f30bf64f1c78982f1006a00cc7a3806d1dc6018c7a5806f243a5842037c3f30eea15141c7853b0a663afc037842f11fe372446e8f5880df3c9c281869f1eb218647a940638066018c01b406d806a00cc7a380371e263b8c3a087491eb2184c7a540338ede00dc2fd806f0ee601b439a86f7013a3c4c21b840d006605f40f74033806e10dc0368735006602743b787710f8a02ba036c0370856023c18f806d0066027424c8037278e01bc01a8f130bf6015c8de837b0ede1dc41c486ed081a08bc6438c8f191a56642b9858f106222ea117c245045e37146db85030c42379218fc037087201b424c8037278e0bc42fd83f30eea15141c7853b0a66070c18f83610ba620e447f8dd31d8e23747c34361886e3cba18fc06d013a126401b806f272e3c4c21b8dd30a063e1c3108ec7045a3402036c03700da10dc775408f887200da036c03700da10ac76f406d813a01b401b8f130c321e0a019c09d093200dc9e3806f272e3c4cb0486ed097610e421b842b02fa0c7c0198eef1dd63b7c281808f1df500ce26a858700660d846e28dd70a06379430c86991bb50d863b78245191a31f432f859d1f3500ce72a8dd31e5e00cc281851f1f0e22b431087f91b723b1a18fc037013a12ec0be84371e2607bc2ce80ae83df3bbc775808f0e7902be3a48f8a813b126403793971ca200dc7738f130bfa10e421b842b1b9a3d847958033048a48b2037c03700de015c2fd91bc811f186434c8ef280df126401b93c706f60e249ba4069874e454449540358d5200d2030c22b04823aca01ac035006e10ec7b080611e5e12cc78985fb07e61dd43b98eeb00d201bc7634069844e140c9988f870c323dfa030c42f006d)))) (q (q (ReplayFast.packedGroup 6 0x1f3445b43f5823e0fd41fb858d0b2215bc25984a6898f154c3068475004109362338019023e03ac463802b0ad21f3a013d1810c1900861cc822e803306c408f8019004225ec01385d2804300ec233802112a6153c00c89b1049a047c2b9858f117244a46d691951269009e2c28748804300640c2836112e61dbc2b5929880332484126803b08ce0fdc1f980190aa60d844b98673209e131c259897b0796151cb008934803300ec23389530a9e2414490824d0042006401380e30a82045c2c4854712f5150601d846712a6153c482824d023e0fd41fb9245096224d42c083c70a8126c601d8467023e0fd42599247120926ae3e081d093430f349b8499b8ae636b24cbc3c92c01147e1e9851e9303446c153909c925b2c449b08aa08e931edc8c8469f8f820e022fcc5512b951766122823b1f7917268288233046e088484645bb879249022a0d60112f509360d8824d0076119c2a984b308ce15042fc858e8a8322ec40a892d1b521502141d4b3235509360d8811f07e609341fa937f265509362e485bb07ea00641f98027130219e41268443050602440f6821f0156039434f869d023e3fec1408996850717242dd867913020a0c2ec83f507e609344c0811f0032009c3db87491336431c878827f14622854343846d14023fe4255810701c9266e3528748932f047c1f990c90032009c50a89bb08da02ac0728ffa8e9317242dd86791302093434fd0ef023e1a7c87945d9849a17242dd86791302047c2ec8499a1e61a7c877424d8b9216ec33c898107ea126412685d9132e436487487591da909364c0849907e60fd4220824d012217242dd86790f820a0e00c83f3004e43dc074874905063ff24cbc5c90b7619e42ec90f6930306c401d890508cd25ae3f1877c85070a0c50a4497871a125a4b1c3bf278124961bd838d00660a4a45fd04b04523eca3f3c27f1fe11e0ea8994168bb31764515866315b918ae07685cd818a04b22e1c3d329a9162613283dd0b9216ec1d582990a3e19d2263c7b703a1125e0198294863f04fc062818c84730ec49ff411f8cfe17242e184c7096608e418f8697092e16243b784c10076119c0db81851d9a45342a5811f0b9a0efc1dc8aa48b9b01cc4bd431f807608e434a831f036e231c08f84d7859e24d21fcc3a30502064211cc2390972131a11cc4c7096600ec233867f0aa608e426b85890bf2163c45c88bb225220541fc84c10b990fe61b2839f0f3e2a0c1fc8af28bf300ec2b884668b9b063c09f878312b516261b084c112e5135e26b87b707a608e42dd85890d2a2494a6a9289283a15a41648a1c8b13135c3db8771047206c47b984c7092e45342b4895a89af0d844b9831f8982131a11cc03b08ce154c26384b30b9216ec2e683f309aa258c015831f0cea15b437b88d9118e14744b589810aea22ec45f87e706c22b7411c85891eea4344884846109ae217a2c4c77100421e948a685f90c550c7e0d481b112c6131c24b87b70076119c015877109aa0f8425989210a8216242ba8f73063e45324c0c5910b1e14742ba89aa92c7131c33f81a912c613044bd49638076119c25984c113352436019838d06f60a522c4c9630a3a256a28fc3ad24f9131e263849987ea0fcc24c44c78076119c33f85c90b860fd41f9802b0d2e268428f84c7159210fc31c82d713f1131e4c094171226209c44983f5079600ec2338571033603b448683f307ea110401d84670ae2221c263858906c22b722c4c3f707e6122409281b6898f00ec23384c70aa616224c0c3f507e6265c21f863905ae260228fc1b107ea0fcc28f844093430fd41fb8583022a12a228fc03b08ce00ac0bf873106c225ec490855312e60f2c263851e9337154c03983cb12411cde25a80728a3f147cad142398cfe08e488086ab0f461cdc001496b8b9216ec33a803b08ce26ac4cd89b11342197c28e910c893312642204963898225aa492c03b08ce00ac28d8a508933170c2dd83f507e6126421f4905896a254a271c39b1bf100ae482802b07a65444492402b924a131c0158aaf0a660b5c4f1402b924a131c482802b0032145c271811f1eb6056c5338149203d138e28b85710a6624942638553120a0fcc2c490d11176205416b93ed223e271c27186e7221124961b0853313e60b5c5608361036225ca482c3610f761ecc56088ff8a660b5c4f948f78f663c52479c5712c0d239644888be91c311d41f148dfa8ee22ea46ec0a727b5231e0c288c691b30d8458248d3a25a3812468c70b0005233e1eb8dee918f1dc495448ad8ab21b248a543f982ae0fe244cd3ed110b227c274487da27651ea41cc3bf107121ce1d493d890df15ac7ad48658dce21661d88312907b0b8c1ec92c687f30fcc1fc86f30ad213f241cc3952926525a3c5c2dd069a0cae387832a8f0b1434821478387e60fe42b484f68eaf20f40c74749a19e11b47fe474585c61cf61e6833c8e0b075c18a46a39b5246042c846998792568a32dc3bf1f9918161d483d307d1180e45d913119d916261fa83f30b1a163c259851f088114963e5876089b31bb46fa431f8ad2256c08f854b00760c7c26c80cf12c625ac496858b117244a429280190ad6009c07183ad0f6e1e144bd8dad22b224d2292c8b9114206a4490852525662512292c3cd29a9136600c856b004e038c2a583f31fea149480084e3234a) (q (ReplayFast.packedGroup 6 0x453c14981e300b6315c0868f9e80b70ea41328293079e06bc9a785f51c9e456c53f924500f6165a026c265035e0ea41e7804d1d6a57441c8404d835e0f3c778826507520fa417883e1009a0cbc24b912503ca075c182830d072200bc033805b00ea029403e820111ea1cd43ac817b1baa11f41b186a71dc10d8e1b18dc11b5e14346f14363847e0d8c669885a9bab451c6ea8f291cea14347b74dd59baa3e942818f389bab38f477e8dd5222938f628285031d0508061e78265092e44941d481af060a0e44033807d014a037403a8e3d0402111203ec07d01060ae271ec265092e44941d483cf035e0c141c8806700ea111a052c3cf04ca125c89283a9035e0c141c881d70312564c2a0939f014a04a415c92d12629125e0d78655005e45041e78265092e16d433880a5057238f410d81b1003538f624b85e90302372a37bc6f71c7a090411f8fb89c7b1bdc82e82431f651bde11993a2892f0f3c0d78655005e44fc1d4915b009a00620d7c3cf07520fa41c4876f0ee60e343ba803306220c3c72a8497052617c40d786f71c7a1d6c33a847f283506be1d4838900660c3c1e7838d1caa0a4c9c68311092e17c409f86bd07d21dd43b9876f0ee21bb42798151065e256c3e281af0b3a396477489ad22562c3272cc5d10c82184421f4e55836a0ea41c48033061e0c443ba838d0ee61dbc3b883cf07d239542d182bf0572256c37587c49cab0e241d4803306221af418787750ede1dc41e783e90f8a494c9a386eb11fe395401987750ee60944a4e82070ba1395609f876f1caa060490c4e559dd230fa728c2510b9226e2724c2e30a821dcc019849701e60c4200dc01b0022038a723c519254921264248198848f091c8d34e4584da5782721c4bd24ed390634a92449c7f25143d64e3b8ae2376a71ac0c5229d38c689180209c5f15acaef876f030a160c88b84cd08a612b437d8e2f0c8213ac3ca4e2f88a612b437d86412571162e28b84cb0b1641e427443f584ca466415c915907ea0a4a715c45326bd1d5e1cc8757004138a609f8fce9c4718e48e34e1ba25a164a709c8e508dd383e25f92da9c1720548989263228a1dea442c885031d381e25f860e9bff1ed41d887909bef15fc2b287ad128a1eba44cc559029222626fac68f0d121742143c287051a0e426f7c6130d6e17426f5c58123cd026e051809b0059379e3c8852d0a6a1eb48ad80929bcb0c54466936e9bc30ecca7394ff231219a42e849458c324624324894490871c843f646418c92186c2e84263a25a222442e819b016e190422f884304c5136e2ab90d307361df43b4858d1176205488f820d0286136c0a380b126421f4423287fb10ed376e2a6858c9baf243c4898815104e375a6ecc8fd120e44b43f48dd78336075693181d5041937262bd8dc89ba7204c47e8dcd841a24ac062865503f937261e5912d22523d243cf80ed0cfe1f826e2c3890ede0dec019830f0dfd1cbe0b6817308151abe35787550e5d36fe2c084590d1212b2394c04f05160c2ca1a46018e5e4c0c3944019803218026ddc019291536e600c95629b6f0064ae74db58032391a680c01924d9319e00c925498af00647aa4b118032557a585c0192ab12c1600c8e7c95e70064a8e4ae38032547a56ec0192a492b6600c9522959f00649d24ac980325362560c019260d2abe00c8f18954b0064a684aa18032536a54dc019264d2a0e00c92f694ff00649894a67803238c241fc019107d294600c9272948300648f041cf8032073a518c019243d28ae00c9274900300644004a1d80323ac250ac0191d35280600c907493f3006473c49f38032398a4f7c0191d45278e00c8de693bb006471449db803239a2197c019065d024e00c809280cf006403349c78032519a079c01901e526fe00c8dd89183006446049bb803246724d8c019288525ee00c93de92e700649e1496b803248ca4adc0192439199600c8664928b00648ed45d180321742016c0190059002e00586d2864b0c944a28eb285fb00cc77d8eab05fa3e9a4a9c5510ae625aa2d1c04d0b4525362ce8f56928b0c84733493d9db60bf478b4935806624d46dd82331b6524d60198235047e3a2a496c75b27650c0601983011d163a9c17f8e3e8603481417e83011c89092e30b824b234d248611982211d65241611b82211d8d23fe019890511fe3a82482c27f04fa383a47fc2811bed23662da8728918f006414c8295017246c2306c3f30529150600c83d504ca0b8c8a08ef1031257449c6802d2aaa5172299c38506ee0c3a233c057119a4d3c99c440b80320354abf43f5803217d4a3343f38032019c00343618032559c718424d8982112201dc3bd287100ae09f911e803300ec0158019081606da015c02b0076119a015c60d07ea15041b088c70056161c12683f31622236426384d90a6629fc1aa89f287eb15041b083990aa6231c0158587049a0fd445c88c522521fac3068b11125a5684a4b83d702e21c0c9b88a7e918f15041b0851b0c1a23fc46c460d805606143b78569253100ae0d381ab08ce51cc0d3895b034e06ac015897b08ce154c2a083bf1f9a183445c91290fea22ec40a870327da2514467893c89af1fac08fc399237500ae08f8e330356119c01581a70a8254b40b8873109ad174e38493f08a83102c2a0458985c63d9a2a0c0191299129e381849087ef) (ReplayFast.packedGroup 6 0x247213ac225079e0f4c13a8281888628b213ac225036215ec1e683d30b8a173c0e182810e5624e44a0896704ea24a2140c1b105ee08941e68939128206c411283b712de24a4a78828112ad0bde11283cf126100de17b8037036225ba01bc22507a600dc0d88976806f08941e78037064b06c44984037806e0d8c11283cf07a207141929417054e06c4a6e42a785520a9c80443259baa1da411283cd064a06c44a04325921e08941db82dd29d21cf201bc037044a0f3c1e683d307a226344d989910ae626244d9832513050d8e1f28224864b0b741d285ba806f00dc26e81b112bd0bde35e80370f82005c012822506e61e442b580e9005253c40ad83cf079a0f4c1db873d05ee2a045518a5b15be2bbc1ce82dd04ba4d040678149102637c442e42f78052005c0ad8dd5073a1dac17b8a43151a2b2c12e881a85ef0e743b581c3064a28dc544825d2682033c0a4881305ee3fa2192c39d0ed6070c16e8281147a4fb40a480cf102651847f4428185ba0e743b5825d10ba204c9f640378d7a08941e783cd07a60edc0e281c3064a00dc1408a2d140a289450589fd143e15cc91e94fb13710a0619285cf044a0f4c1e685c50e560f3c14082c914990a061e883d3079a0f3c35e803705020d8c221c2c914b50d8e1b183e7859228da1b1c573038609d41648a3484eb1c2c1ce834d282209d4831428195fa268c5498a47050229ca192c225079e0f341e983d108860c941b1865507a60f341e783d109be175c1f386c5150215ec9b6890f226224aa1f3c5d7074a29dc1f38b0686c7173c1e983cd0b8a1cac1e783d111fe0e9426f85d70cc2000c1b18a77160e293416e857b0b7523fe1648a548baf2a5c3628a5c89bf269c362898c87cf293412e8769076e0b7443189150fe90d8e3628a810e162972192cb0d160229ec4d68a9d14aa0a061ce857b04ff0974a084225844a09fc0d885bd0ede172c00b802501c219dc47f427f84fe16f42e782250ede0a0437c85cb08863eac19286771f261a9c4a6432584fe16f42e782250ede0a0437c84430ee21f147d542fd838a070c76b82211d5d0a0613f84dd044a0dec3b787710b9616f41f48677050209f4a4e8e5113e227d44f385730cc2175caff42818ede07142e781c9125a1d6431c833f05020b4c4e189cb06020bf40bd8324850307140e18a051372282c1a589211d1509fe112837b0392070c13f828107d21d6c1884281844a0dec3b781c903860c3c0ab921084ff089413e949d1cbd09f60e281c300c2241474e4225838e072411283ad04f9089613f82250caa39841408a290cbe2844514855f075228140e183e71caa0d8c51284dd143e52946e08a191176159c93b84b309bd0d8e51483a90b7a173c39a83630df23992728c1c503863942732c3a9140a070c1f38ee9217e422c09f9022850309fc1408e61838e007c0e483911caa001a140c3e705011f9e2c6918104190a0613f82251caa070c14087e69cab005c012812501c109fe112827f0e7b06c4494427faa86005c012873d050209fc0d880e084ff07140e1827f117e089c7f6473d8cc227c213ec39103623952112c02f044a456a082c105057108961d4827d07ce375411281b1038624a40bf81cd0e7a25041a59064844b09f40e181c50b9616f433b82249bab06c449c427d9cc2397c1d485bd0b9e0f9c13e8e630df109f67318e650386029c4948dd5246209f48454e65814e25ba731c639293939860e281c3049e397e0d889229cab005c00f802501c2001a729c1c703920eacac9931d072137564b3896f0d8a24e2531c6730766564a4fcca63294e2a9a406c0a72a8513760da81b313f225bc0d989490366375426e83a1038a07240e182d505ae0b3c494892312623be4aa1886902fe51ec92d880c9c7b0d246f1cef927cd37560d5891c9b9b20548988dcc9b8344c440a83a1276e44f239ec1c503921cf26d7c8351501334e31c876293f31efc477c5651c1d216e814902520d920361a489408b5715e40e281c91c0a06647be8a5c89bb06cc49c44978f9a4622221ca2506c728143628a28861b1d6431d4201869253e20d7c9dd101901f605081d9049d01d610191c480cf2e8c5d3870b16f9016eb028b490cbe2d42026c05b2ba206bc1e78ef104ca0ea41c3938d065e0fa40268313061e075c7f2806700ea070c2a0924d040216ac977869500f90c1628e84dc80fb0e1c0c283a900fa2f0c6358e050e1e208464788310f82324203ed24d030a01f438b8bb4840300bc3528f8480fb19fc6e793fb02ba23bc63486df14fd016e0d783cf04ca0ea48ad913f00b608041e783a907d2013402d828f062a1e041328e4f0be206bc89f807d0b0e02941828ef1065e037c8eb830d228219d43e2934b20e50c362f883cf07520fa43c0875b0cea372c2df8e52860b02e414783150be21e041328649105a552c58240a5857e271c15c407d80b601341e783a907d201f4052828f1f2d02961e7807d00b606bc8a0913f04ca44941b59287009e41ac0d880a480fb016c1e781af227e0ea48ad826500fa080689281e5009e0062052d23900363e7a03ec05b079e09941d481af009a3bc414783150be2029406b80df090a11fc3358b05065e27e403a807d0c22110a052c04d00b60a3c18a85f10d7a195406283cf0cea027408d81b524622e9202dc1af22820f3c89f82650752))) (q (q (ReplayFast.packedGroup 6 0x17140e281c70392070c00f806b0756564c1498655005e065c08281210d2e0f9419281a30236045a0d1c2a720220a9484d4197838e07243b883d307210416082896f0756085a082c1c703860eac14980c52b2619540e9406b803e01ac08282cf126104863b794e4820b0b3c16b880d137901ae00f8a3b059a252440689d0803f25040e281c70386007c0358949020a037414983732a29041608285cb0b7a071c0e18aa7039a071c2ae81050caa00bc0e281c9018a0a440e98abd0ede0e441db83dd158a046c0d982bd156619fc39b41058386071cac98297224a0ecc06280dd157a083440e890913f101ae14f89410b9616f40e281c70386165c0d183ab0b321dbc48682930cea117424284a300d6041422f827d0eb224d4490817f20523a4a082c1c5038604142d38e8702423ada082ce9302423bfa035c1c505fa3b5c2d38f42803f007c4a0402987ba0e4200fc923020a0b5c035801f038e07141ea82b9038620344f883b3004b046c149401f87c207240e18197003e0d44012880d13d60ebc18886e713e1007e1b183990052029c00f8a630b560f9c4d6401f8b9616f40e381c3003e031414b81cd85260ecc33a401f86c606cc00f4029838e070c4f883b314c60a4c48d89d6804b2034847401f802e007c0148025254e22fc2a98ad0832f20344e5406b8386071c491810505ae07143bb8ef9042e07344108373075e0ae403580ed12ae065c1b18938832f04140e281c9101a496c4be89e702ba065a491c2d7038a070ca7d892292af0e6471e4941806e283c11282d713712416482947a907720ec7a442178b9616f40e381c30526085cac949399322551c549492985ba48fa48dc0c5117f15749534221917e088411a8fbe83470f3c7294117803e00940d18116923322ec44346ff873215740c746438a2e50e22d5c1cd15f1117e1d5821f038a165c1e795931ca64c3413e42ab874e0d3c1f141b98d42163a035c06b09aa07345398a7b0c86117c45c88bb225a20542b8891903720aac4c683bd0336164c032816103a9117e32184d50b56117c35e891b2a9d16ae09f911f0556204c4c6912d22520ef42c985ab0bca141c1ec8dae88bf190c3b4855307321bfc0c88813103a44b4484892b0ae217942c782ab1bda2634534859308be140444446ff8c8613541cc86ff123724640dc88fd225a0aac4c683bd0aea066c2c9806502c23762321ca5d0c860ee42a983990cee4f8403492a70d7a21a432a80c5102a447c09f891b14d210349b7491b8732070c21c8de314091bfe2a985710b1e444c6f68a688b9f04c46ec406b8b7a173c37f892900d62bac53d88d1a7da1cae40a84e19176414a035c029002e056c0358a6d09c226341558a5d07720e6439583e30ae257f2395c4e1131a0aac52e8643869e270c406893889c30e640e281c3077a15d4afe83e3127220344e1822704660b441a790552026281452e84e10e5501ae014801702b601aa155c1c503921012035d4a5038a072415589df00d64edc1a48821151a10144ce8ec10b2501aea528399038a07244a0806b28f64f844ce8405151901aea5287690732219c43488152262447c106954f125605140a082f900d50aaea52839906aa2504155911f102a21a44af42ab86aa52943b48399038605140a0822120c20be44af886710d22054898820d125601ae4ab912d123606e44ce83bd0aea23440cd885d00d60aac058827b0c85257ea3d899d12af069c4ab4941838a070c825901b212124a60e68af914e6529457244dd818a46320e6c1cd0b8a16f40e281c329f618ec2e481b31245073649484dd12820ebc0d981cc929b132c44c49418392070c496c31108660c3a494c1b312dd247609f93ca920b219c896912909bd23fe1cd8e1f0ef523462ba884890fb154440dc39b06ae21f4457473da2fe5762395c551077a07140e4858d287222ec0ae9131067a53ac1b986552b250d8e1dc83bb06c6041451b4677a58a0f8a2fcc1671c8d175e1cc83e689bf3d249ab9416888714746ed43e78aea154c1f192a710ce21b4062912d1126066c2c780ed07a312cc0964363877a0ee44c842f78aa21632162c19b050303b40964105838a071c1ed810484ff15cc3cf4275a5c60082112c037101a25240e6c2d5125100de0e481c3044a0dcc01b830f039a08941e781b12b3e248a0e6c1812a8500de11283cf079a0a041b18281044a0f3c1e98037088628b201bc5bd0b9e09d43bb82f70df208941e983cd0b8a1cac1408037079e0f440e1827f13fa28d452689bd039a1c2c844427f8b7a173c3bb86f9058a25f44dc89eb138615ec1d2827e858b07140fa909d058a1c2c51242f784ea1da401b8225079e0f4c1e883b709ba0f9c17b8a2d140a260c4fe8a1f07420b742bd85510ef623f4151d12910ba0a8c3cf42f7850208941e783d305ee110e52d82c513e90bde13a83a507ce13741408037044a0f3c17b8a35137a291c16e81cd069645ac2fc42f7858a0f9c140822507a225f417b89c287cf0a0411283cf079a0d8e5058a37058a272a140c225079e0f3414083e714150a0613a8777006e08941e783cd07a6172c2e285bd0b9e1a5c731872b0df20a042e585bd0eee19dc1b189fd149a19844684363838a260438582c914490bde13a82250af61da41db82dd29d2243c6d64275844a0f4413a83cf1312260c162897d101a) (ReplayFast.packedGroup 6 0x25be00f8a1492cf007c4f1495f803e2772049c01f0125256e00f89be9183007c4604949803e26ea470c01f1361199600f897a8c33007c4b945d1803e1992252c01f0ba100b600f802c844b007c3248619094a1ad201bc22704663ec200fc03705a6007a01bc03711c2089201bc03713a2238416a89b8806f00dc470c273003d212e2a78492906744a4896857b10660662423c3af260520ce9e988348f430f6c090479983b6371a029c8cd00a613ea2e2c20502260af22dec7c1075a2a6a2d5c56b0f2915be19b8331072114ee09880650fa1136e03280b120fd00fe098880b007d0fd604188e086f71c741758340868b133488b432b8c664fba192c4c325710c062f585e90f1907e61458285066506b60c3897b2ba104ae0d3812a834b0efc2b994b882570f54a2682650572083c4a4805d034a57441c883ab233219fc43e8477053e04ac5db93e918ee373c63a8c77079615ec4e989cf02ba05940b083410e061e844878913102a209c10692631e9202c4961412b835a0f54a268265034a466433f887d08ee07e409593e919220c040d98c888603154cace84b305eb02a4096412ba7d204aa131c6a70ef904ae1ea944d04ca0ae48cc84db041e252433f847704c604ac6474263877a0c6c6e794171ece244ca4f881310ce209c4e089c5041a498c0108f49016204c401c835f00ca4bca095c3d5289a099415c919909b611dc62e94a5190a4af42bc855f077a0f54a2682650572083c4a4805d034a57441c88393042211dc139829f12ae581c1318199065604fc0ae85670682060c38e812b256e0c9420c80a5052d098e2bc855f0ed20ef477495f3031e204c40a881d10d222ec48483e30b1e179449582f50a02098a0fcc3d5289a099415c919909b6099423b8bb307aa513443e8bc1233219fc9f48bc3077e527c2bb879e835b0f54a2682650572083c4a4805d034a57441c883932332136c43e8477035a07e45e08bb30d8a0d5c33b83bf27d22f0a0fcc3d5289a099415c820f129201740d295d107220e4c8cc84db0cfe21f423b83bd27d207e41808c5d138227142bd879f1b9e3d9c2af8913102623f40c78827043a04c47a480651bad0c061de86c506ae19da0fccc5b19224d9ca5841ad87aa513413282b9041e252402e81a52ba20e441d5919909b621f423b8bb718ea314ca0993e918ed06961ea944d04ca0ae4107894900ba25ec0c3839107560a2c1c980d901a60374062919909b619fc43e847703f20c041a281ad1582049c1a081a50e0615bc1bd8c7f191232442ae84b52b390dee77c81d3121e1e6432f8c80868b2f040798bb8860307e41808c7f18b615740c88813077a0f5445f940906ae3244646816d258d0c060fc81d30cbe0cac0d98c7a83f331d463680f38cbe074a02ec90d0eea0f548cc826505721dcc4ad85e906f60fd402e8125243101761ea944d06f61dcc1fa919904ca0ae448680f30caa136c43e847700ba07e216ccac10e6107e6062853b03f20c040bd81a503a62f0202ec37b07aa1dcc1fa80c5121a1dd48cc82650572256c2f985e901e619543b8944d09b6083c4a4867f10fa11dc02e81f9072a0c0409f817b06821c0c16c81d319210b661de857b0f42243c40a818a83f3074c62d405d8ee209cc14f805d18ba316c9fd8c5280bb171409282d9108e212c419834500ba07e42d590830b7925261ea837505d20bac4bd83f490fb0f5413282b9041e1dbc1d9887d12f6061ca28487d87661dbc1ea82652ba2472c1fa44db875e3922195c32b18f2145c43e8c5509b60b3c623487d8aa615d42c688bb102a0cac9f68c7889b7154c2ba858d1172136c63f88d318c20b5461b83b30ede275c2a044db877a154c2ba858d05aa22ec898943928c601941958c7913aa276426d45cf86ae045a1b3c1490ead0cae49e8c7d09aa27544ec8553077a15d41958c7f073621f416a89571292315461b819b0b260d440ab83af00ca31849ec86bd21a6173c774432b927a31f44af894906ce0e5462a806d065631824afc35706a231540368c60929324f463e8553077a15d428d8116927b24f4640894918c2259c89494170d0e257a4b3c5750aa624f464088131172163c88f813f166a02a40c186a102ba373a4afd409188d252649e91fb190124f649e8c7f0aa615d459a894918c20f6439089570b2605741a082eb0e42275c55080a90c66104c1264957904244b489888b929d61a9c2c74949927a31fc4a0c55302ce164c249882122621a9ca75493d838a0ecc16a8c368b330e542cc445f87aa117a49cc7731b890a1e01982868bf30f0c2fc45c5927a17122e9c5730ba522b60a488ac9263061489741ef808207ba057c621015d248e1be945892430f54a8b491b806636c2470c033253521ae2b08e0e839307246f74843879a4712036c3b100d920362b595de84fb0dfc13e47378f72210a2e5c66b1c4917160198e8e8b7b00cc6d945ab80663a720fcc0331d1506f60de81f88b4f18847364599869221aa22fd33b15050f9e1ee924e87cb0e1c7e0436387b22a9200bc017270d0c96789911885fb0b9c96f42a78bd2556a148c3d9145509f61c689ee842f0eb41e981c6839b0bac35d41c78f6e38fc3a441c58f66012a0e1d3a723aa57720d1d40910cd065e26784f6823742e446684d8822f23842c641058f6a37da035c3b30ce64ea200fc9410b96)) (q (ReplayFast.packedGroup 6 0xfb43039530920b0bac70a488d897a48aa43dc521158a2ad44828af7111a2b4c43d85590abe2b9c57d86e514fd21ee29089a50a422b1455a8a8114422bfc1f783f10ed6218448993f10e0614ac414888910ce008443d89331e9229240ae832101da2a54a83935113d20d5453a488d8a422b1455a8a8107de0fc45108aff0ed6157444483bf10c2244c3cf888d146d2a062908a2115022bfa482c52114422bfc4828a818af6269656789a4920b14845628ab5120a27a41ad8a2115fe25861df9493004124162908ac5156a288457f8a8d152a24145248961034e269443d85590abe2b9c57d806d107229d243dc521158a2ad45108aff077e1dac1f883ef10c214ac489882910f524162908a8d152a25842908905034e2692482c2030a422b1455a8a2115fe0e647bc890505c62a02546c521158a2ad45108aff06a21c2c71893f094c70fc41f78a62944314845108a8d15692bae272813f0d7a4f62572c3f1113129fe8358a7e95c70eb43db879095bf0e640b3857910912b762298e1695b3126c4d34ad187b21c943d84acf834e2582565c66f0f292b2620c841b13aa29cc71547398e721dea562c52115192a4e2c08a92958312e471c4abd8f462512559c51715d92abe206880d097227f421295e2954f0fac1f7854f096a384c4434531881a13142988488954b146c5814aa390423812550c51715e12a7628d851715d128d61f883ef27260f2c51a4a9b8a2e25624cfc517133d2a5e28b8aac951b06c44b04a218a420b5451082cf151a2582502c2cf05aa2812549c7cf0f59295e1678a56951b4fa4524498ba0e60b3c4c54a8987e20fbc2ba932095070e6c8dd4a8186ae29d253fc2d5144129ee5788a778ae20fac1f8854d088629a445788bb0e7655b2457c3f107de163453b88b906d2222239ec5510e7a22ba539ca73222d29de1f883ef022e0db49904a73899e25ca50dc2d51435085e2b48216838f16040e34a6d8b02085a534c3f107da54c48c18e3a811b07d40464a678f6a464a531d2630abe4a3a474c2e31ef11f7e4a4802d083613da36acdc91ba502262d7800d001200142d2814b10121f7c3f888e901121b541ad875294bb1bcc8354a35946a296e283883494ab1efc0e84a518bee1e3251fc6a1282d284e1ee8104940b28fc9f48a128a4306cc29048998d9222621c1c40d140a1af473985310caa0e0c8f44a4d86a25522290c5210356247a523c6bd0efa195473947c38d86480a290c5211c0e1f0c52348ef881a38e42e8866d1c4e19023e1c52111de1f0c52681b31295293629088ef0f7e29342bd876b036625444b488392bba24ec4878f99142215644ac48ef91de1482526c5210aca383c29087bf0af61dac1f883ef0aba217c48781b32bba25a251bc3eb07de1a74350846e946b0fc41f7852b10520662518c39b28f524ce9be8199077a2b1a290c521146228dc0d98579146a24cc3dc855f148225a2499d193059e24ca51ac1b312f214845188579146e0ef43b483f107de28d442f890f104253bc9f84a47836625e2521d12d104e219c489947b0e824fc2520c39b0ed20fc41f7888910ce23f4a3d874721a528f609f8a3b8152060a51bc1b3036a252a516c65f125515fe2bf87b90b3d14862908579036628b451b83f107de217c3b48970945b15e41f883ed11461444287815d0e0628d45164a378abe25c2516c1b312e20fc41f787690a56218440e8907146e28b40c1813f24c528de9f98762945b0fac1f6843b086a430a290c521036625a2454c3f107da059c28888a910523812290c3f10a42175638783c302ce1752290c5210366250a290c57907e20fb4516876b0e12143c4518521142128b62bc83f107da0fbc51a8a310ed2217c43088691146241c288850f02ba06d438188af145a2b1c53283d926e128d62af8a31836625c2290c521114e5772516c39b077a57b2515c3d9020928a61d49222944b0ec43739058943f0b8c977895b26e108b685b8fe3045a425a50ec3d504060aec50cc3851ef128566ce8da7294a353242cc2e310b128461f783f110bd283e25d91428a43148c29087090a1d282e1d38e56940b159c774907d027e241c8ef92b693fb159c372853109ea4ae42668667094927e62b28794865b18bc0eb9125054e0cb413486db094927d61ea942c93e30efc1cd95ef0aa20f8c3a08747272a56824f7c5730aea30820e3c3d3075a15ac0e349eb8a0e140c81749e786fa45724f1c69d2b39277e2be84bb2309277681790350a0640c24ecc649271516f62f8864b0949007e00f85bc90fb007c43e41ad803e06b20e3c01f038d085e00f821685b3007c16c49d7803e38ba0d7c01f035d026e00f809a8e5f007c3974641803e19024eac01f1be9274e00f8e58928b007c4a249d1803e3782082c01f0209150600f8540918f007c463440b803e102a1b0c01f06c1006600f8018939f007c6dd49cb803e36e230ac01f0c29270e00f8db69383007c68046b5803e1ad24dfc01f162126f600f8b0a9377007c57949b9803e2b8a4d9c01f15b926c600f8ad8935b007c56749a7803e58624d1c01f1591267600f8ac09323007c5574363803e0d8a4c6c01f1541262600f8a9a8b4f007c2d34983803e29fa4c0c01f14cd20fe00f883e92fb007c528497b803e29020e7c01f039d25de00f8a308523007c1484801803e20024b9c01f1439) (ReplayFast.packedGroup 6 0x16942d687b301d6102438185710a2a22240ae8f410946049a2d6c87b20a62bb22d2c86710f6154c1f883ef0b4916a6434881510ce21ec2a983f107de1cfc29585a58ed215c4444452b89e6069c4b844f3801628d443d855307e20fbc4da84f3133e15c428d89a90a56219c44487690d9e26ba295c00b10f613cc28d89a9133e11ac4ca8399146a26d4295899327c20d241a7898f12fe42e437681d71f1a38044c287b3133210e44d7452b801621ec279851b135211ac4ca8a35136a1c844c544f3801611ac4ca8399146a26d443d85530b5e00241f885a907da0fbc2b885e5264222bc45c88bb118a0db445088150fd61444a98911f02ba1c0c190899326520f649b88811131e23c4a4a871888d706a4005891e811312e41c1400b90f6154c0058a8906d215d42c688bb102a063c09f836d287205743b48089147625c21bdc0a70259002e43d85750aa60fc41f7837b08d61da41d3852b10c2284440e8907117641f43be890100162ab40d8895888d70dec0448ab310f50dee23583690ed2022443d85750aa60dec410912d102a22e40c8818f0b1e031409f84b327ea16921bdc46b0ed2022443d8aa506da13cc2ba83eb033238140ae8507153e0f64390837b1e36104c4c6446b89e6022443d85750aa60fc41f7852b10c220a448385ad08d61af483e8e05154a2a7c39086e90db226322d6c87b0aea154c1f783f10a562074044813f14c6575c0ab8a7c88d721ec2a9857507de0fc42958829011211ac1cc839f074e2afc53e88731c0a2a7a235c4fb07de0fc443d85530aea2184483808908d6195449585ad081a2b6a2d6c87b0aa615d4508891888d721ec2a9857507de0fc4295881d03220314ad58a111176163c2598861120e135404491c908d624ac2d2c88715b511ae43d85530aea0fbc1f8852b103a064450888bb0b1e02242358adb00162aa40d8895080170fbc1f8887b0aa615d4430890720fa284445d858f0a5620740c8846b031e1fac2d885af000a16a42d285ad077a0f8c520800a89e7022443d8575146a154c1f883ef161e1da41d38a630a562184508813f103a241c45d819120fa1df42c780c522261af4480865509662b848728af08863029c0c1421782ba28f2044c43110f6022454e84f30f66085c1f68f4107d63c84368842b1eb91b4643d8a9d09e612d44dc85171599085e10b843110f602242ba855307e20fbc29588290da2164c0ae8a3b15351cee37388588da321ec21880890da1085e218887b01122a7427987b3042e0e64368ca9703622a6a10bc13f10f615d42a983f107de063c4098815111222ec10b858e89e728d4550887a842f0fac1f68f211e821aa42168f888113022443d8575146a154c1f883ef0da22c2439d8217027e055c0c78a7910262054896888910d238141b68a990332066c0ae80ed09e62ae41f1835513da51bc1678a4e89e715a41f587b715c613cc790473b946a2c242b48399073e2ae453c86f315c5085e368808910f615d42a983f107de085c0628191102644b4444836d0332057439d42178da2022443d8575042e23143f842178da2022443d8a35161215d40ca85530a420fc41f788290fe222e4444836d0332057451d81b70b02085a3f8c87b0aa6163c25993f5110e2b5a368c87b0aea28d42a983f107de53c4368852b1052207439f8ac71266447c0ae813f147625e239fc6e50ad221ec2a987b3038a45ec1b98393031e04fc27d84f90be614dc3d687af0c92024a368c0890dca53c443d8575146a1b3c563897901521cfc57084c520d6017c368473f946a21ec55386630caa28bc1d991e48da327dc1688a2e8d9f1b9426a87770b5e0fac00480050b4a0fb43d98f211e823ea436788eb0ff2022c2178de8886310c426a887b0aa62a241b485750b1a22ec40a818f027e0db4a1c815d117222840448777146a16bc1f885a90b4a0fb445495310e3223b447186cf0da21cee51d89688da31b947b5443190f6154c54483690aea163445d8815031e226c45c88a101121ddc51a85af07e216a41f688a92a621c64476880911c610c49f68af115d223dc547443190f6154c2d783eb001a00141f885a502961b44272408990f61cd40448a9d146e10c443d855315120da42ba858d117620540c7813f06da50e40ae88c50fd6226c45c88a107e20fb445495310e061cec5568a8f292a0f649b88a6e8e7721ec2a983eb07e229dc57284e5150e299435e885888631cd443d8a9d146a29ec5634089946e13543bb887b0aea154c1f883ed0a3622a4aec8a89117222ec45e88c506da0da445088150fca1faca98818f08622a1c1f194950e760d6c39f8a5f139a02243798943014e377a218ca3710f6146c2a98a8906da0da4aec88c50fd622ec40a818f027e0fb41f888b9114254c4a1c815d0322518c26a806d0862525451d894a88630314076836906da003400283ed14ca052c1f1880906b61cfc3f889c5254224ec0538dd11b8610c40964a3790f628d42a9851b151228dc0d88978946f1edc7ba4a3590f6154c1f883ef0ed615cc9908a35146e06a448fc1b1123d29260d3895880170bfc1fc800a946f292451b887b0ae6154c1f883ef0ed64c8451a89949493069c4a58a3790f615cc2a983f107de512c45d858f121e0efc510c6a10f3d27a635e95ea8c0f21ec2b88606934b0f4c6f5832b039d181e43d855307e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7e2da9310953b20848968815226222e496b449989321a9634e86a521e12a6e88182969533075c74f914e952f089c7e34a95853217d41494a8f92d615ba545c3a715152a3625a89969517243cafc8912951314bc6fd4a8787720eec5ab4a81925a0e0253fc2cf16c929f61df83b91805149e293844294f715ac4e04a798fa21fea53bcc0727da2fb253ac0df139d29be6c193ed1a8129ae6a993ed1b411e8613287a094d34fb45ce4a0ba42a282a52bca571741282e5058b9c94cb52945d44a6396da2e745208b2094bf4fb45b44a5796ea52945d64a4f87661b8c5654a49876618b43ad892d0f29273e4e780d70059291e1678b1680531dc4132802894830ef4aed4a37878e2d6251ac65f29d505662ba8158945f342428e8d04868f403c1a34a1f85962d9250dc3bf11723c944624a11975614745d04a0b97521b345b84a079e922e3a502cb210a3a2c924ffc09b03050a6e1c2829a868f0b8c1a349f7abaa2d624f6c6710cd612924e7c9cf00590916122822c93c71b9c83544e98d8613a24f0c03323d9274631686330949273e4b592968133075c04c9432939b0b3c5f249c5872a531a4dac2e9024126be13282929353301c28e8c0a933f0d4c9d74999896a2e524cac51d28c5264e29993b50629263e0eb914f052e1e0474f498b8c220af24c2c203298925fe966930492f345eca44866712b525c64ad876092d308444f9404b8766012a4acc4590ba12546a7f809291cb2394238494b8b961292498c0932bcd08561718931294605c41eb8215080914862c083df030a1dbc290911701be035c267899112ed250e40082be92771ecca7f89d129ce260438f95e688d71ecc23549338e362602496c66f0cd2129248fc267282924063738ddc91e34b8c08f48ed87aa501a195c32b01251ade1cd93b728f50cce19986b7268523ae1cf819091cf16e491348e38bee49ba46fc6551ec5232620d84fa915f0ebc9ec45a182e21684390942e9147228c27d48a9837a0ca2451c7710b0a0d14564488b82f625da444c7dd0b65220e40a95ba90f70ebc0c282e302e20f5ca518f35137e287a3a9c62906b21d4a122c24526c921b62088058905327547194811874a13ca3f8c40f26091b4e36988e70fe1203e3b991ca8a7707942524005800a14ea26dc00509b520260028dd683ab00140ea47d7800a1f5a0dec00503791f6600287d8801f001400747d1800a1f422d9c0050b651fe600288c88fe3001444547dd800a1f723eac0050fa91dfe2ab86cd0efd130e2b184c30afd05f607d84cf100103960be80e5249249ea3d4c7b923251cfe1fd84e48e33393c30046d189660e0a367c3a12c0d181e523877a8b63458c45d45ad85c620c22d4c2030a5203b476845a5876604120e7c581039d14ae3d994ff039d14862b5906b08a619cc2a486b11ec649dc27785f7237a005426941cf8f5a1c6c0e7451590d2047a288c3af03ae0b8c496429d83a20a7483544f3a73a45fc221446f93c6282a235c1ff13a110260f2831087e3019407783ef902a44c41f742f790ce22e447e83e305ee1d1caa743ef800a0e9c2af9263032237e4098803926b90c8e1e5876b225a44a4191885c87db0ea41f5c2e310620022150c2a110810e4e9b6912323750db62af881311fa0fe449542ab91be221a006c55d079622fc3d4959480170dfc7b340099042243c41a937d0e0605744d04005800a21ec28d82ab001100161558005001313cc0d38968800b21ec2b8852107260014155846b09e60f7c549870310f6154c1f883ed0b1a22e44509530800b00241c9800b000a28144a84005801200141c984f326c641ac0064169818a4a9a006c2cf05aa27fa005c00b09e621ec2a983eb07de12d42c888bb102a223c6d4846f0caa2924004800510f6154c2b4937b0f2a0ecc503857106ae22ba005c00914ee21ea004c4f308d6069c4a540058d7a21ec2a983f107d616b42c688bb113613941f7932106d220540c788c50fd622e4450836d00160034004800507da102408f94950296201c40781690a2110261c984f30d7a21ec2a983f107d616b42c688bb1136139445c88a108d60fb455686ef0dba275471987032a610e4e51a8392855728d4155839389e6069c4bc42ab872611ac43d85a908121c0c28a82ab0a562ab228ac87b0a562a3a155c2ab072621ec2048703073216949f083490a562bb450d887b08121c0c29585ad07261ecc28a81d1159914ae28b8a688a2b21ec25a8aa70c0e195428b838114dd0aae20487030b520e4c2d2887b0ae20e9c3b4846b10f6154c1f883ed07de298c990888910be04fc54b8813117223f4451907d12022a3c28a83b905560574a4689e0881313cc43d855307e20fbc2048e330f6614ac3b483a70b5a222445c88fd04c6163a2d6c57110f516a643d857109e6220c3908e330a561da41c9887b0aa60fc41f79321034e2a6a295c46b157e1a5452b43938b5216b429585a509e611ac3d981c51106273c45b839315162aa4a638a6a8b5b21ec2b885ad1176205439f852a8b5b221c43d45a990f6154c1f883ef0ed20e9c2d685a90ae222242d7c813117223f410691130b1d16b643d8571074e1da443d855307e20fbc4448a63102622e447e813f041a163c83e877d018a12cc35e865521c916a627981a712a11696436889310ce2284279887b0aa60fc41f683ef0b52) (q (ReplayFast.packedGroup 6 0x523c76c81d7014e264c127898f02ae41c4094890c8c8f069c738444d889a1a0c32c82610c8d0b060d382c1181233146ac8e61aa5236a2160c7cd034e398c73090730d2a041c1ee8e5d117e523c76c83b105820afca2385c5040e0e143578f91062605340164e639cea398c0678cdc9ceb033c6624e63819e2f4465c85eb86a22b7a144c7cd1cc64fa42f582891b0a37561678d2085131f349f48dd51a0e157454781a718121f349f48d07078e029c51e8d3b11d639dc4098d7d225a386407687fd0ad20ecc1ec81291b7e37dc3ca8655051219bc017880f06c537569f481a71cea0e64718881510d237541ad8e79859e312273ad3e9034e28f41cc8e31102a21a46ea8357059e33ba6ead47b07c60eec5f14a3d9baa0b8c1348fac8bd71f3473193e90b02031473a8d851a0e28f40bf85eb151f0b3463845eb82da05cc1d983d90ede57444c78d3b1cee35f42b48a8f241e17ac0f385c70dba257c98d4a8f82da05cca508a8f04ad28f63e68e631cea28f463887cd27d20b346834a3d8f9a398c73a81a7181203144c78d3b073e4fa4683855d1cf228f40c74e79814e0f1c0628813225a386407687fc9cef132c28c88989ceb069c9f48e71819a0e6416780c51a4229145f18e7106ae0d6c677898f189139c62bc83bd28f621244338161225a136c70c4e6f86b63162736c80b029539ae0df81c110b9398e3e68e63034e39846eb8e6b198a33745e88c3b077a0d6c45f4e6b85aa39a61698c709cc33984733c2c905aa341a731c7cd1cc6375c0678cc51ccb0b5c61d4e63819e39866628e5f859e327244fc8ad113e4d02274c4cb09d1396626593d52739078e0f1802c8bbf0efc2ef93ba9caf1a1c3c14e55876204124c6c7211319394e1ea820312b65312728c56109f13926a648a309c1744a489694b32812137c159935495330e9c705443383ae453c54c84330a65391e3b584cb27264eea18fc98f063e2a9a71fc519290138f64af87b09c770d2456f4e318aba5652478c70b11e125663b7895909dd38be4c192608bd70ecc33785eb0f29389624d89b2936b0ecc3378798892b1a4c31184950579094613283d5136904960eb820b27b60944092861320ce453a70fc0ff0059385e577926283ab04c40ea4e158d8a0d5c33b4e13a6fa2bbc7a44e0182c2136a6fdc55b07363cb451a4df78dba1bbc1b1499d85c60d1c1d7899c9beb15cc4098815103a44a445d8909282e4fdc2c74df184d600b26f7d2c12ad52c4640a9131162137ae16a8bc48cc712d433182aa9bcf0ecc6f34de9809e0cba6f3c2e31e6a37526f1ce0519653786b038cc89bbf0f4c2d493ac9bbb36a46504dd99f4641ca6ebc10704060b020f0c1e11301198e331939a95ff0ebc3b887b30dce0e04a7f866915fd375617183d91ba9267689888151ce10d1e0eb8771075e382413383d905c6061479a81e503c6257c4ce8e33068e049a6eac76d11c21c9c10591c4934719bc3c0866913464c6c1b14dd18f764c8a6dbc26b1919048617183d7030a048413383af1e6a36da6e4c38506ee0c4a6e2c6e71b71370e13289209b8344c41cd877d0caa56f26ddcda9168d36e60eb8a99063e0c526dbc6e71e624e0c4ad899d26e136ce38b87091ab536c63fa8bdb23ee2ffa4f8c7f517fd259e38495d484ef0db41cd8f2d064609dc495438f92ce0e3c2a0473987360efc2b995ef13e20bdc434912922621ce4ad04daf8a9a045a57ccaf92375354e898806284731f0411c4417882e1122680c8eb2bae32460a2814109b532361ea9222990310e45934c7f8fa21fba63ec0fd18eb04040164c61840602aca3e4c558ae6221a629c67f236d2f0e083887c8b5f0e9c2a785ae8a8f12d42a34bb3a9664f42046c35301192c461d395f3041a04fc0628313295a0a62587c61d1dc92c3609680850cc92c2e373876096131b5c25241e78cca24b414c829704d225ac0f384a4960f36a45eb4b038aea0aaa571c8e11d3108c6229823095bf0f0c56f45318ace14c20fcc03303f1010602092d28b1715c42c549e1a52a2b8a352c6a70d490c2618489e092a31ecc4a8429b875e0a6a4c2c3d513092c061d793ea91930554464452b8b0214aa514c3cd14510c962068324868b1dcc1a24a7d877a29f2482c71d1209178e132847687eb23541fa407587aa01d20f7c5e303dd2bfe3d98de68cef0e6433b458b8a9a162a4e9c64913a521261de88488a830ebc2a04afd87760efc1de8be895f70eec1df8b6495f3448c9b04af78aa60e6408b4889876223843c843ff9b52332a1fec3ff07fa2222579ccff107a33ca578c0cd15df04c426d480b9016003a576c2cd176d2ba6470878e95cf19948a74ae597321a1c5ad4ae3a4ae1902570cac5164107ae01781eb2ba12b6e45d8883a262220a56bc3a709e52b4e592944116352b3e48b90fa952f0e9cb034229952e424c1148fd0952f08fc54b4acd8c521d2a441d3b911052a362a78a8c8d331a1c34c4acba04e13f2564cfdb29e255c2563cb2728322eb2562d3ed16312afe25a8b988d2f1924308869695730f344074aa584ca459ca678207154a20020f5c65503d52ad676e89a09567111c22085ed11e92ab60eb8533229d2aa613380c2954f075c4c9490d8882111c0288637083d09163b989ed121908c625c89ed1c7108b611682451fa208c48494aa5a96e1292550c81f1255) (ReplayFast.packedGroup 6 0x546433f8d07020e0c848cc83d50fea3562190c125011a1e3a152c1030059049602583bf011a069c0928c250cbe166c03481d3018a0b5c1678bbd17c6370c2199470824b012c0468125054a0a7c190855d03e616647a8937905ae31922ccc8fd146a0cd616b8c8886430a94132829f0af60efc05394c30b32076c0f98335121e208441a941726fa066c26f83210cfe03b4102869d1ada2a448cc81d306e603140668a9b0c8e136c0ec812f00590cd61cc855d102a44c40c88a35018a35b48a783348b33530c14f81f3291e0b86193814d16010a962ae82d519be28d46fd88fd281232e2092c04b011a15742bd83bf059e348c522865f146a074c47e8907019a44b43f4937d1c2e066a007d1c1001d023602581a7011a302409282a518e20b845e181e685c30b4c66242a5854a370c0f342a58aba331473a95c91026041c896937d02ba51bc4864125811a15740258d0705923314092868285430ff42734125814e341c34381a7181250646e7890f02ba205409282a11b8a34ea150d1eb2bad04960d38c09024a079e8fd8d58824b1e5c3e681a71812341c2bd83cb2832244c413819b121e029c343876b03ce0a840928d3a85432054aeb839f05e60a820f3c3b321760a9492b9295212608241059281138e079ca3f9188811b012c0468659034e0b8416b8bbc85c30b7c5e182d723f631920f9c399077e1dac0108869084607ca16fc2d51cc907063738970811b012c04689011b860ecc0d3876f03820b8416f8bf10a2b2ff4239c9c52452219a16fd1fb05c2370c16f8d2e85c31b9c04c832712421c1216fcdc3152209cc14f80a70a2a15ec1cc855d077e1dac0c88813103244b4894889126fa066ca0b80650d0a1a0434e86a108e211cc22780f7100620143ed885d05c20b7c3fc84010fb1145608380c50ff907ce2bd83990aba0efc01092a710921d5c43380cd026244b426d819a8383370c13283bf034e1e5c3b587cd0aba07043658c2317fa24ec385811f254e219c0629129229e1e6c5f8867f0b32041c0f941c1873206fc0e08af51522210428a46cb820e370c14f89050d96523c1be81d701320c9c187892180461e32482c57b073215741df92a720161d5c57888489203069c2cd839323f614aa2cdc2d517a10e4e50c8920811b012c1c9808d034e0b3c5f1859b23f633ea2cdc1a717c6029c0ed950d120251f410489c9125a166c482852f29cd272667783b323ca34649f688132252505c33f86a100160a6414a812901b2272424c400b870a002a2cdc90119de0ecc334892d0f02256c17594bb2636199468c864727da00b440981d90b363d9a1c9c393011904969ed81250412079a1c9c1a7072627061678be2872715ec1678d21073227041c98cfa9383348405389c10412082c0f38a0119dd079e1d981d705c61db418786df029a079a500c8391a4127061df883327b6219ca588cee83b718d40ed82588dc71ecc371432f8766099414a915907ba1dc477881e5065e1a443458a010a6a27020ffc7b303fd102617183b30e4e257c47084089b3b15a43ca8df7161f09a47f742898f660a22196c0a706592c261a494be95cf2ef41a78bfc951f0f64a6b432d865a372a4c9c09500590786390950f014e541c1019465049e26144fa80fd03c200b24a8d50306ae321a49dcea518450c9e1328326903f0f648e29371161e1ec23d6c4c11c951e360a6815300591d7e0ae91ea8e031ecc1c086e70cd225443b046e387ba24ec29694230f5a1a2c4a846cb84ca523c76c8ef1064f02645734289a5ea1c8438085370a5a1a443458905094a1b8c3af878c8097069c0258289103e0c9c6c446c1874e1b349f6916525d10c9e0d3899318110bfe1d3876905ba050436082ff0d96210419382610379264e9f48d07078e361c1d3865f1bf2074c47e80c5225a386407684c105e924367028d58903f069c0258289103e369ca90865f00d2074c16b82cf018a322c6928433020e178ca368d4c903f4fa40d382cf0aba348c5228be30cbe28d40e98579077a23f4066912d1c3238040cc428985121e3e6c3843919890a26746808d0512464c2ae87cb011a388429582d519be2f44a7586bb903e3812341ca8f1a0d196616b8e788c8f099c9fc452b85aa32e2144c2d519c102367338e5e8097069c0468289009630246c48d592326341c1648cc503fe36142fc878b1afa22dc69d404b834e1964323804b03fe309c6b78d9d1c0a54ac4108d4d102a1b9c37f813f0e0a11ae16b8c8a83ff53fc1d981ff0a5611ac1be868323ba2c243c746838a5e19a4496878912a21aea323c1a70c8e464c0d382cf19f634842f58be28cb319646138d6f1cc2338232cd193059e33ec64e8e6117c5191e6d28c270bd635ba144c08d05123c546c482d519c22f0c160c2cf1a490a2604682891b0a36248c982911a0e16d42db82c9198a0ecc93889bb1a7639dc6be4289811a0a245e18dd517860b3c69283b323260a442da85b724e226ec6778e771a310a2616a8ce12326397a046c1a7011a1ecc6c48c2705aa157467082891ade381456f834910420d3c6a688150cb2322a144c7b31b120b5467082d7059e322c6e18d24811b069c3e6828905824fa43238c091b0a3564683855d02ce1c3c702878b1042208c69d881510a619640468c708cb30ecc18f464785120b041d987cd27d2069c72e8647117e))) (q (ReplayFast.packedGroup 6 0x59c24948d78fa24d6a33acbdd1a1234142ba854d1bb641e471f421585aa3252090c1a7042a04840d48b588a2715ac11c4215834e085409081a916d1124635c82ee868f02848bb4215834e06a46d583af02422bd42c3821502ae0d1c5bb84911716146c38785130de612c44be85e48a2716141ef8185171a2a4c3e7934b1c9a03ac4ea8345170a19d4afb44b1916e055c1d78aa6868f0ebc1a344919e12055c1d7858507be53d437684d91e1a3bb417395ab12e627544bd842b096108561ef8771030a25e428d8ad70bca08544bc8b770e1e235c56b8b870996146c2b883df117222f445087e50922144c4df815d12ed25f64cf8b3292ef25dc1668b32842b379c10a497783ae2c0452289770d7a0284a13825492f325e45c54491875e0f7c093815d02d605ec24887031c6625f4522831303ca0b9c4ea497992f2563c6ea8ddd8a2e2e1a6eac9790ae2163445d8f3b1719267e45c8851133e0b6c1894dc5902a36e256bc571171a2b5c5c34dab83521ab2696c06322fe414a667c3532791237e106892b018a237a118c34504612bfe390881e95eb069c57a487f90fe1d4257ac12115ea06a457f4b058e1e2e0a57fc553171e259c5c54a7b8a3629ea57ac1a902422e3c35685731336244c4498af513c6221c5c24af5875e161c3e58b8d13922a2c5c345458e121c5c5bf42718a8a09c2578d131102a0e9c10692630efa031409f86551bc904860d3812095970d4469649678a36259a55ecf3b11752a6e6ee8d14933b0ebc4e44151a5f6054409c92e0868f0d1c98f4993898a0e0a133c267252d04861678b55059e04840c28b61133a2a6c1ef85531326576446287eb023e0b5c5ab8de716592a6e5b08b650aa62af24cec2cf02422d845b18a9b16ca264c28d85e5117623144ce87eb023e2d5a24bc56b0ce6125a55ec51b0e12196a54dc5510e712a4616a8b5294f71c247e64a518a2e57d2522ceed11160c5250cc04524bd20a63aa8828824328644c982cf16aa278c09089790aa62d6c5438b5716ca12d438b84fe943328641678b549433264c1d78a01059e0b5c4418b2d1176075c82990b916b928061678b6293931bb4a7a95eb0ece1d8417393ce93270f84356498b97421fd45bd4989a75628d24bcc3df15fd162e0eb83af061e1db409f86bd0b1509f613e82ba8fbf159c3ef49718e5e0b7c2054951aa4e0d144f6494591ce134a49dc3d90e4224c60b6934483eb0b740fa8e0502ce4cda22ac40d23d2115424593470a6101ee32a8f04802b01ec2554011802a00440bc492181f62b2a04fc09f132522161d986f326f60c4432a802f050d06b63b7887d228204040d646838cb21a0a190c17302da1992025c04b0e7e06c4190483b800a4d6a39fc0dd0ce615ac721400ba25a002c4198f49041203b4205929700591b2e2ac85770a32132c9dd8e47121e112c44d873f209d13f626585190a1d0d9e487882110750ba607e944685bf0ba40a793be85b315641b341e785c6564431d91350c26210a025c1a7009505d61bb8944809705d402581b11989012e02581750d95012e16f817505b206c473481b1009615ac0ba84fd0b7e36242cd81e689fb029c0d8804b0ad605d46c284fd1b121f3424b88e90cce3564444870b040e38dc12b80ed131513f60d883b10ede20141ee8d590bf235f43798157063220bc27e8385070e03f40808b049033131424547ab8ab20b8c98f8311027e1af444242df82ea1b2c16f82d9036205d4734817500961eac6ac804b0b7e47ec6c447ab814e15ac10194572a1a093c31a88cb03e2036c3d58e450c92193c24747ab9ca6129216fc17505be1b2e0d88c0885bf0b640d881751a76361416f878b1ab10b7e16f81751cd10e4e2628e7285bf012c0ba82df0726362216fc0a70406093c12b85ef2ace1eac4c08e0d10310b660d881750592341a055c0ab098a04b20bac1a705aa05d465c81770d96333c5e8878f23f633820bac1770d960b54667856b02ea05dc16a8bd105b233841c982de85b30b543658ccf0f1e05de16a8e5e82eb1cc425e817702ea102cae992b108220b62244c41b0911125e1d895e9092d24361d889452312271c8e248058ad60b8c40295a725ca1f6c03a480587620f7437888048f5719b43ed940b130a26044fa475d8f66520c0e286e522f60dd41b991d90cce024c25287ab0c221d72482c131028e136a480c4bd01f612ac74c862309492246a418978900b1b7c4028981238a391410888e0911b12f437d44fd87ba0ec441792fd101a15ac3b7868b0d222af44c089bb0ba213348e687a50b5613f41c380f49033257c4fa47fd87c21ff2402c56b157a39144af478f8b02041c3c746d794a24c122dfc3dd0f66520c2df898906ea1b5c4c08e4509491b5e3d986d723b116fe2df869112611ff64a88e6f1a911f6e333866d12bd1f663c891890be20a423cdc66d14f51e3e34a888c8d970f8422e804a8b370b8c37388e925c916666d582670f19156e1be81a3870a0b9c052412583460f8a046c1a717e1012e0258599011a04946cb855b1aea0b3c6888dc305ae31ea190c04b064216660d38c128643012c6ba83211b2e0b3c68882d5199e2f0c2add1fb1ac10c860258125824a35d49f482cf1a210496025808d9aea0b54667404b824a012c0d38c088097012c04681251b0e0e9c6fc88fd2252197c2ad857b0f06) (q (ReplayFast.packedGroup 6 0x581c67b82d701ba10cc62147e3877a154428b9564880f15443f1851716ba055c20386ed0e0a2bfc4a08b569067255c70247e3877a50e40ae8167107a2d5a342c539074e15d4b038d030d0a34140ab8e2c8d0b28e41d782730a2e414c0b188bb0b5a33d20b1c3c30aea15442c6943928c622ec0b1881507de02c4106453997ba0e6c1d7846117c2055c37695eb0e0a2f6caa093e109b33cec4344461957a414a150c3af0a71085601581af0242161c10a82a12172136437688cd0eee1f2c7c642a188c206bc0158121042a0a842a88aa70aea2a2c16a8ca3147e11ba230c12108c116ae74a9454842b1544230857505420ef410a90b909b2233435680a728aa05744ab8198842b118415083bd0aa22a9c10a85172b0a20f2150c5750eee325ca9782a11a0a42e426c85fb00ae07b4aff960716b212cc68180a700bd0a862ba87770a2e1f8a015c1af024211d401582a11a16154c0908be7077a294c1d781af0b5634a434290b90dda57ac0eb8cff189a0d3c010827110cd1c0623690528d0b34742a9857514a611b4ad9858c88db154c1de8575117222ec896881508d916ae0d785ab2172075c16b8c4c8b57154c0908be7077a06bcad9943902ba059c57943d194f221da150c3af0dce1c041e882a102ae53d445b856900da12c41738a49015228ec3b1815d281a1c0c7e1926b189d0a8638089e30aa61b9c1e88575054216ac342873b027e447c4098815225206e645d81b9282d1a162ba8685110e414c68746858ed60e641de8575117222ec50d912d102a108c67c846d8b26066c236911e8b5715d468b888711760b5c40a8db9189d0a862ba89e31472341468184b5110e22e445d912d113616ac686876b07964df47dd80731e92019434286812b72145c265871102c21cec990813f016e0a822d5ca252aa10f464f185530dce2f745ef870117d215cc44382d7117637145d8402b88ea06bc090802b02ae42e426c86ed119a029ca2a815d07a22f9c6858593104220546f68a9a87a3136485c88cd014e51540ae815707620714036882f0ae20b940bc954b08c256e42c98821225a205445c85532b2a163c06283d0805704840d7846108ea00ac4bd446d920a5652015c46d0aa62a9c1de9053042a22ec39d88150055085628b943902ce0852236c6e7076215d42a98d05148a21bc2d58d0d0cda199c1e5851720a647eca318fcd2b4622e467a80ed0e0619fc480883288c337ac5ee41af88c211b423081b1035e118442a85512bb222ec1d488828efb0e942ba85510ed2163445d8815226220c40c8877d05b60b8c13d8b570786210242ac121035e118433a85751682146c2a887578b1a354c45d467583622c5a23ac121239d11860d78551024211842ba91cf08ea34241de839b05aa255cb038c9f0336344c07689be8b17131417a4589875e15d429cc55115b616320eac06503aa063a23ac121035e473c230851b0aea15442c688bb226211d46e08a2d273224ac83e8d031a0a195435e839288eb15d42a8858d117644c403188150eee1f8c4fd839b287600ec0c8806501620fba230cbdd17ca146c16a8bc5075e11845ed82e310625732230c35107f30ee42b88af6835f04840d781b107f22d8c230851b08db06c45b044618362147c2ba85530b1a22e48968b650b1255da1fccbe70ae2154c5f295d9117222ec89488a1102a147c5f48a7b1b620edc1b2806d031e2f8409f940310e6057436f89a111f248ea138c575225a4de42c9819b254e1d5c0af897884d300e473641af82422b5c0d782690a36349a134c51b0a2e346c7cc806d1a2636ac67e41af82422b5c0d78d271a1617ac2f28cff11760b5c16a8815189a328488f83af03ae04fc98f41af95ea15d40d783bd07f2154c2c6943b007622ec0ae881504e2059c1348a4b1a261bfc71880c915ee00e400282d710aa0d7a134c5530b1a22ec40a8a7b05ae447caca813f018a57445568c4f1886211c1ec8269081310249b842718aea154c2c682d51176205401d943b04e227ec0b086ff12f238c21fcc45d04e219cc06e909907f20b5c62543f981ba41ac36f86f10b0e125c3b783f905c60f642a9803b02ba57449b887271b690fe64cf84750bc909c62a983990bca50ec01d88bb05aa05940b0881513f6064488f803910ee02c453c41af95ea0ec42ba81211a12154c2f288b9117622f48969129102a226c3f28e052bba33d468682e300da0f6468284cb035e09c468184b50b1631141fc83690c7a3cd42048581103d0fe668284cb15d619d21b4c81508da11840c8836910bd09c62b581d120d619cc06e8a3d0d7a3114272862907f61d2c24787030a72207a0d7ccf500da34141ec82e30aa60ec42ba8c97148a0e8cae4856b031e031409f93d925de1af436f84e507f60fe40178271091e48d4333890d035d2bd65ac8c9516c21ab42a9803b02ce0b5c57a84b100da310a57ac2d715ea0b8c5ae8b5b165a12d42c54dab8a9e25de25a8976992b2d842c386ad092e074457a82d7147a2cb257ac5eb16ad2b5e5ee8be50a36154c2f288bb102a447caca82d7027e03145d88aad1bd52a9e16a8c9a948b340c1558c96937f02a426280dd0259267e16b899f0ce6037484c811f1885267e08f821492fb0e5c6d74589879a16224bcc03909b51f8e68585510fc625e24bdcd0b05aa32824bcc063192d085610a8cf492ef) (ReplayFast.packedGroup 6 0x2b6c37086f5022a0f6c0c2803306160c1c4f984252a6a484cab7406fabf601bc2ec91110a06438a009c01703520f6c0c285870026045439890bd0f9607b482385c113061b6c91083151b9207ec48d82b883db1cc40b7816b08a642f42c1811507b6061408d92ff15ea0e141bb838d04d609b42998dc9271a4bbc8df93470d6623ec2458693092a484a020c13103de462c0204049862a01240f6934d14221d8a111cd690fea368200cd0b1210208ec11190ff04964252009c0170026087c39890bd02fe1cb42b885c10fbe07ec18a899103be574c4c180c52ae6311400c47df822a005c0d48195053e2b6c07c45c18b06045471540f98ae2161c3e48c45003240347f080f9271100662a9858d1176205453c401387b6004c08a873102d605bc97f83771615004e00b81a90b0e1f241ed81150e6242f40b5816f14922bd47cf8013070a0ddc299938d119a3d8c24587df0966311400c8ae88457154c113cad70b1d00662e090b10456089c11990ff212a42042f79134802f1dbc1d8801705c605c49498e0924b609ac108878d0625005e00b86e7189e07ec39890bd1322219482380192ba5313e00b86e707620f6c08a873102d605bc58549798ae231142a989790b190ffe1ff8d7a92f322ec40a88b9225215c46218c4d12f22e62626c7f50ba62dfa56bc8b922522b5a625c54d20a6132c83d4c458b0e146c9974ae9aa762ba2621cdbb170930f661a8c33023e30f2574c5910f1322e48948b3b167e4d84598401787621dbc0d483db0b0e1f3445b801715d2039c08a87312ba626440fd8f910de21b7c1c289830586081c63385bd0f120682574c8b707621dbc574401787620f6c08a8731217a4bfc0b5816f02fe0e14135826d0a662c2c01692ef002e233436f8983057a4b4430b844497d30b541698b32894f05742534a3f88de2a2c51f490d8aa20e9c4864be595d632ca121c553287a0632115c22b048642548d38fe090db21b4016445784d603f422b80d501852b8e26291e88f370b8c1ea83b1257e323410882b113e6272c29b8ae28b6f16d42db879a97b3114c5604bc58972111a04bc097040a0212529c3b103891d569e588ba81d71bac07543818f660e02075c755130203aa359c6db06161aca485cfdf1f5e14347e9406fa01642a40378ff281f3242c07c406f80de42ea3aac6eb0db61d545294bb183be2602585cf9f15ea0e149c146b38d6627ca57acdf11f3d2bce81e850d21ad2ba62b5879115d21cc2575c3a30aa6063a574c45303412b6e37a86e1130506860c281a095af2cc43fa8b3e86270f6c0c292bf11c20c4a553c2070c62095a54ed5791c652a6e10892d894f30834ae48b5094a726047194255840e0952525c3a92759292604e9346947b09941d792ec8bcf161c2f34a3384d64a5a4c4c4b5131128462dc85b50e6512262b38453020603fc2058489005912be3b88581095d267e3db88b6930f18e412c497ba292360a441c4391b522ea44418b9e92f3153c5a98a11123350f46d4405b9232117402d8815226236a44958b50928307540cc490d9bea063a482c553140a1a62480cb212b7e13ca47fcb97172a13cc5c845fd874e17f2441d181088520465a38811170d21561d38a9c9083031456e47e397a614745e7477d9af62a5c6c7471391fa241c89687e903321d7c93146d38cc20e9472b468587624774574463f8aa60f1c2ba943928c6163403280ef117644c431f45fd8aea50e4a31858d0bfa22ea33acd77152e362a31fc8b107dd16ce16781ae89c303340a3818c83830b3c1648bca835f00ac0e08ce9036206ba0e0c02b035e0e642a9812117b20ef40e084e10e6a15d4519800f19d61cfc67989570b26066c38081d5102a207445d89090b1e0d7e353892a801f0e642a983bd0aea221c25a88b911762314aa2912d102a1fac16b85931c0a38c41f1806502c20d7c05880cd001d11c6238865d0b6517f640a81d48a7304fc21844e1835e06c40158cf119d204845ec83bd1466154c1cc851b2bb250eca1c88bb02c220540c88979031d0fae2ba846d088507060d7802b038206c467441c180560b5464941af96aa00ae0d78121005613840d886750bfa07041d483eb23f62d5a203c2e329e9070629c85530bfa07040d884070a2e0f2c8fd94391f9a057438189a119fe1f0458541c18ae62f9c3e0869f0a2653fc3348bdf110e070445c922917b517f60d88b648a7314e433a81b10bfa2d0421c863f09662d6c1c18b5c8bfb06c42fe463f8aea57fa2fec3a91682145c3be4589896a2d6a29cc1b10a7215d45b18b410a260aac5ad453997ce2f145f485130ae60aac5ef44e1805608540d7440796c653c45ae42158f761812015c1af024200ac10a840709c214e42c4857507360ebc2a887770b0e1f2c4e48d1f0bbb11bc35086a70f05162628b85888a73101c09081af005608542708afd07360ebc2a88735130e2fa42b9853917c2055c85c86ed29ea56ac78681d72bd60e141738bdb2a8236f447f822f267e195431f85dd10ce19fc3299129094a56842fe87130da514e62b98517054113861d78bdd09c2341437695eb2b7113861d795b719ea16b42704407824206bc01582150a721a1442a84070fc633e485c81d705ae310a3f1c1af0056048410a853912821a12203c40710aa1f8c42048558aea154441e815d12ae164a420c39b0aea)))) (q (q (ReplayFast.packedGroup 6 0x8ec2a985750b1a22ec40a88b9225a0a7cae495a9019609ec5cf896d02860b545c683a904562eb412a80af1bbe07ba12ac3cf04a909ee0d8827b0aea163445d88152b52050c0d895c9019622e4896829f071a0b546c78abb04550e362ba858d117620546d482d503621e3c6bc43538476154c2ba8756860f2c9c0d882d5181908ee11d80130a2e2c840d882d5180d07760ee802c858702a4292871327e508ee2a983070476145c13dc2d51b0108ee13d82c305e20e8c28b88b105aa23f44838d83155644b43f4823a862707549be430784f60b0c0d883070a2e2e7a183c1b10a2e2e841f68305a3f62dea161c5750586145c5cf878f05563642161d45f08720b0c3c782d505a3145c6b942c3a8be0b546ee427b84f6161c3e28a4b05aa54e213dcc450362179a12ac3a9299508ee9be81d51e91086e3c6830e81d715d42c688bb0ed20e9c27984230bf9031e2f38bd680ff0b8c03a84a71055006603f80c70032055c9bd86f32af60c5200cc58700324cbc28d801980fe031c3b783b10476004c2a980eb043615d42c688b9117644b48948815003108ae9be84db1e9100667028b31168a2dfc6d495dd16f22e0c2db87b72042006210dcb13164a2c6c569835316521edc85840eb80fe031c3b783b10476004c10d85530aea163445c912d01d638145bb82d1166103ae07585e5117208ac8968e05197508ae45c88c5225a1fac7028c3d06b62dda0e4c51b1715031e12a822b0aa602bc0e480130a362ea45928b8b0872031c5ca8b7f0706059c259849284ab02bc125c51b169d08ae62280ae82bf145c28d8cd6818f0ea4115807e815f072403f801305e2154c05784d502ae09ec2ba858d1176205412583a926d20b8c12a896d16a22e0453c8aeb0786031c065943928c6057c00292ac84ab0bc40ab83a926d20b8c2a985750b1a22ec89884d504aa154c5a28927078617f2125c5530aea163445d9131102a2e341258c4284f7154c5938b1508722c7cae6913104974fcc57840af8aa6072403f8013053e0b0c1d4824b0aea163445d88c5102a29e4057896d16a22e7c57580cb028604fc9b482e303df2e041e1943909b6518a057c5750aa6205453c80c522621da41d3883124c624ac16d82e3027e19540f78305110609ec47f886309160f0c25980ae860b2d2c9cc8b4e8497004c0e482c300fe2c9c5898b2516420e9c48093990d861dc4481824b0fca57c458d42c3802e15d458e42558342572a125c3a904770b8c0939368846b0c44019812684570b8c9bb41ed980e4e6460541c987c207220d0c6bd1d9103ae2b880eb2aea07b42a9858d117244b4aa640eb8ae203ac0d04227990a1474647421b802655d2109cd571abe15346d9853c83f70f0c0b385d50a4650e20f6c1ed077a15c40b39439109215341cb8b4a83db0b445a240eb81d6317c63985f918dd03ae2b88553077a50e408b816701d506865db8bbb175e2ed41dc897c8213356c8fd8d8c81f3059c42440eb872e30ca03fc587002601fc0db83cf01d61dbc8dc812702f6054c0ab814d01f2042439689bd15ea07ec21381a080ff161c00991b901d603e40db807f079e1dbc171929327b24c7c0f392ef0dbe3f0c1f9896881f303ac3b78587002646e408481ed02ae049c07c821b1b3e145c8fd8c6283db004c0758183042607b210dcbbb0a3a2efa0f6c587002607b2109c76f0b0e46e41ea82e300da4f6498f92ef0dbe23340db81e7088a084c47089f3200a48d4a9d8f728427084430f884281d7161c00991b9021207241e780ea83f7367cac585170a3647ec6b341ef919a238c18a41a19f9606849a6885a80ff01fc0c141eda37201fe008933306fa0b9403f41c98b0e004c0db412785c64a4c029878c8213004c2c38109270206da084c1090b0e004c8dc83dd0bce049c0a6815323261a5483989bd270a2bd415e8385042639343578e90834308d448541278212161c00991b907ba060c34a907320ee0aec1c28011266501fe00881792666552c03f92c88213161c00982e3252646e43b880530f1a4bbc084931e821f26041ee877107e625a415e4109a0e60fcc4ed40f9ab8e2cdc3c48dda81d71f141f440af96fe0c145bd4053831236da00bcb8b10222e32009c1a7002e004c08a80530b420f6c093816f02f60c546e48f9f208e01be15f82b90d160924049876280a71b6c07540178026005c0d48587022a3d7a00bc01300de0ec400b8053024e05ac0b7817b015e03e471986910d162384189831505ce2ec207cc12702f60ec4726934b01f204240fd825511c104260b7816b07b606144c885a704d61c6207cc3b10b0a0f6c90781c9062502be09383b107b62c2c37886df13022a72037c1a90bce004a029c109021e1e34ab0401785c605c494981272ac204243c640139d9a004c07380530e62574c0bf899103ba261c02987310026039cae98991217a05fcac08115043e005c0d48195053e105407c4053a17a014c6e492fe80a706a400b873102fe07b485e81150b0e004c029811b0ada154c37586db1272260c0d08459094a18b42b88765015e187c116806f095507b62c387ca80df12cc11340538026039c0d48731217a574c0bf899100de0c54029897880df06a42b8872d0e6205bc85e8115002e161c3e480e707b60a7c4bc8adb03da14cc16192d10436185c25584b300de08aa0f6c1a912f2) (q (ReplayFast.packedGroup 6 0xb9c17281df08db260c4a143eb98021fd461643819abe09b61e191fb02ce190c6c14255a3f6059c18a943884272d4c8fd8b4482c732cc4bb8cc0821f50e40b38b44815f018c6c7407f821e004c109825517ae2f3c2a980af07022f4c0b18bcb2bb222e446288a10fd6047c16b8bc900fe2eba12ac0130426043c5e78553015e09b428b801304aa2f241e287171f9909b62b980130426043c5e7855317a61f8c221944111722f2489488a10ba601fc5e581b10031043e057826d070202bc1368255021e084c1b4c3150a2e47ec65b43158a2e336a024c3bd0aea161c45c88bb225a20540cc911f02ba04fc0c181b7014e0122136c10f0426057a123ccbf14f632ea103ccc70926332a087c575015e154c2c688b9117644b440a810f0dce0954103943b0b26447c076815d027e219418a8dc906fa0afc15c861d048e060a103c0af021e09542ba85530b1a22e410988d3196606c45a2410f8aea154c2c688bb102a084c05783b1040e50ec88f80ed027e09b41b482e325264f6498f92ef0dbe043a1b4c213053e0da45048cb707d632ea1b4c8c50fd6047c66b8a2308d909b62ba85530b1a22ec40a911f2b2a00e445c912d0b2604c409f815d053e0da4136832286d30e6446287eb023e286c6724323997e282411542078aea154c2c688b91142084c0578323040e0b8c1ea8f6719b6332c0d88524840f0da410395af1995081e0d883cf0032081c0fd8cbe86d3331c67281b1079e081c00c43238aea154c2c688bd0fca22e445088bb042602bc1d8876f07ba058c6618cc70bf2132c65982e3100a049c9ec807f19824bbc35e8c35189618a41b4874b0c7a1c0c3cd833e84270b5419180130426154c05785230a66144cad64533815e084c0098323070214cca1b82ab180914ce0578323079e121a291c2550026148c5fc851304e22fea291c381002615c42c684591172144c89487f5181d11661388c0503622c7a191c2d50026084c19189a903622812191c0130426154c05783230a4611642b9858d117222ec45088151b5214cc59081b1180d14ce00984a70ae60f5417183b10b0e14940d887cd180a1e4c2b586671112084419e815d2805149603f80188a4702bc10980130aa60c8c22c84a715a651040d88bf8894f302c0d88b2488b3004c607838d83622ca2191c01302c609c4602878f163909c625a86a284db0b8c1ea93d926a22a6c19e425587621dbc093873a837f154c1de8271037e0c8a109c2d50425081e894912d2966137c135826d040e0814470878d1b91084e12a80af04260e342ba82ab08b206c46c18d730ad6166c8fd8d5688b32e1c2898b90871b11642a9838d174212565ce8493879629ea22cc5530aea0a7c2c688b9117644b440a95c92b52032c22c81b11b062aac7094459974200645ce944111d22dea183c9d10ec5084e05782550426145c1d185530aea163445d88152b9256a46d480cb027e050c39d85750b1a22e489688bb053e0c1c0d884590ed60f2c211822a88b315d42c688b9225a38146af4307860e144c5c7894704550c1e5cc894f0455084e1098307071b06c4a9c43078a3a4cb2109c5530aea163445d88152b52050cae480cb117244b412a829f04260c1c0d88d8d156e08aa183cbab12ca08aa109c5530aea163445c88a104aa0c1c0d8838d04260b8c1ea8f6700fe0b4c63b438d8aea154c2c688d311710c1e2ba85530b1a22e44509129003217e4aee807f1705095616a80af07020954183438187ba1ecc3738f5b0b7e0e0429687af25aa1d9a183c307036235fca9c85530aea163445d88151b5235cc40281fb1aad0c1e0b18b8684ab02bc84380af04aa06c42a98575060e54e42c64307815e09540d895391176205445c912d015e09540d883072ad620147028d5a860f154c45d88152b5204fc6d488bd0fca22e445081b107ba15d41d8838d0786132c3c78dd9060d0e5e1ae8fc8871b22e48968575033205742a988bb102a56a409f8da9117a1f9445081b107ba0ec42fc878f060f35549ec937100fe1af43818acd18d90956395855307ba56a46d4813f04aa1ecc3738f5b0b7e0e0474483150a5a2e142fa88c084ab058c6218b8b100a08ee2fc8b7682c71edc52540af8026154c0578163179e004c58a81b117962f5411d8bd70ae60efc2378a8b144108ee0098bd50ae2004c1d38b152c0e1e3c5e6416384aa08ec2ba80af0aa60a7c17883a702c60e3418383970bba336a1cbc3bd0aea154c1cb43078aea2d2c51f8b5282c708ec1d382550aea02bc2a9829f02c606c46658a0d198637d448688550322051c2224163815e154c11d8255060e0e9c2ba829f0b1a22e445d912d102a44c40c781910ef604fc01c86bd02c606c46658a0d198611160a1822a87d318d46f94255847615d40578553053e0bc41d38255071a0c1c1f496070f1e33321f4c3bd0aea0e5e1cb88bb0b1e1a9c054871312550e5e1d38815226245bc0c7438d877a0e9c3b485750b1a50eca1c88bb102a108c23681d484ab02bc12a830703620d4e28b8cc2860f145c5a5425584760e9c2ba80af0aa6163445d88152262063c3bd813f0d7a058c0d88de10f1e33020b1c927168e058c4398b44847702bc5a88cd903623324513829f0e0102be11d8255015d09ee602866112a61e3c607425580c6241c44985e4815f02bc009830683df38145c040af86a6) (ReplayFast.packedGroup 6 0xf1c1d480170032135403f95eb0d7a043cae58da92b9221045cb410f96a2249c2fe407f878e50e40b38b81127e17f200cc2f1002600ac00b807f0aa6043c00c82c70a3601b46ad8f991bde3812087c2f1002e01fc036801300560f1c26a857128c61634a1c80ef117222ec0b3912d102a00641638be52b92032c2ec4019802e043c0368018821f005c03f82f1002600ac08782c7063207ec5c5431980da2dda13dc2c7171501fe0d882f1002e267c03686f3002600ac1e381570ae201fc28d8ec91d82066489688b90aa6005c2b8858f1f32266203fc553078e50e40b386991705005e1788013024201fc01580170381081e0d882cf179501fe03f820585e2004c0afc2c90055005e0d8801680ff0bc400b801302be0064171802b078e154ca1c816102ce0574a3180f101de06c403f83d906821c0c10282cf198d08160af82cf0bca22f43f288bb102a22e445080ed0ae2283466184cb0b02143c2108151111a33020a8c8a10ae2132c287855309c21f5442b8881059a0d7443f407f8aa60b3c103401985e2004c01581b1059e0c6200bc2f1002615c40908019002e02bc1d18b25164213cc59340178032154c17880130ae200ac1e3807f05c6054462285e5287222ec0ae88152b520b1c09f801707522ad20a8c15f0bca22ec5a58b4f28422d4203fc3c70aa601fc5bf8b81018f146c075401985e2004c090802b0032562c48285e51176205459480af058e031a00cc2f1002604842c381b7021e006417183cd02a2147c2c3932f0bca22e47b38baa82a30bc4009802b078e154c28d95d9287222ec0ae88150e8a268428f95a90c4204fc96c8858821f0bc4009802b078e154c5a78a7b16a6147c356401985e2004c090802b0032562c48285e511762054594827b018f2c740e39582815f0bc40098121162900662a983c7003201fc5bf8a7b015e2e0c2b582c714da2dda057c5532bb222eca3b8b7880ff154c2c3816703f64cbca1c4019878e057c087401380fe02bc08d90b903be055c37695ab1b92004c2c380c7003206c417b80fd040a05e40a886391f1a471c3e5867b01261c6c4c086528033004c2c385e1002601fc057811b003214cc58e40c78236055c036852510ca0bdc1029588815f031c16a80ae818f0fe4057855307c200640098bd517a61ce406343f9802601fc0368019015e0b5418bcbd32a7a2f2428d83f884f72c942a995d9118a135c58d40af803201fc00980af0362129c5e583a3062e303421c851b04f50c5e253851b1f321162057c0190026148c05781a3964a154caec8b2723a222ea057c01900262c52037c06d17a62f2c5e4851b133e51045eb401980fe0064057811b040a0bdc07e90b903be055c3768dc90362004c0d1817905ca53d41b98f8d0b0e1f2c083806e840b055c3768dc9020208149de82b906fa53d20d1d37b10ca0df417293dd03450bde053945485d323f4483912d0fd216da0d0c8150b4d02be03f82e9015e0c5c03682d50aa60e641de857505e2055c26a82f71d921af429e877b0342174c47e453dabb2338a17bc55307320ef42ba88b91176231489688150fd6164c0cd82f72b0e338c1ad8c3e862f02bc16a80af05e201fc18b8399077a0ba42ba84d50aa617042b685930336068417bc3bd0aea169c0ea82f714450c5e174807f003206c40ab85870ede15a41d886f3116e4dec3e683dd09f613e446685f30a6e150c266955d062e26043d8934b066619e44f38457116a040462b40af85d201fc00c81b10aea14f4171806d07aa154c2fa80af0b1e168403188fd120e3d9c3f484b31b520e0c2f38d7a815f01fc00c81b105d214f4171806d07aa17d445c88bb1ece44c42f380ae8beb154c2c387cf02ae30d466382070c52483428d90fe8a7b01fc00c81b10aea0c642a985f50a7a163c2d084b308720e0caec8d768beb161c00c81b100fe22dc3e6937b0de60ec42b482e902ae13ec27c8f99119a150c266808f2aba180483945d98336066403281310296201c3e881671509174e2d38e1a8343055c40e89090342553a2e0c2d7187d16de0cc85a7a25a1da40cd8e6b03a90ba603f80190362055c2c380a705d203f42d382d50aea15b475e859281fb0b8c1019465252653f401680fd04d611da2d3c5530aea0c6429e818302ba168403188fd225a06641e195d91ab51686aec8d8a8a7b22ec29e913100c6166e0b38d5c8633331c0fd8cb285d306c40ab86f3116e4dec4178319215a37243e6837d05ce0b940ef8981014a0ba463a456da25a219c2a9895719c6047c65e453d8aea22e445d912d2262164c0cc83c31aba22c465940198b0e004c03f8019023606dc299d0b903be055c3768dc906320ea41e794f505ce0b9423641ddabb22d3a00cc53d003214cc03f81570b0e15b42cd87ff0f9e0ea42d0931f00a60b8ca32929303b916862a985a083f7146c0fd45a1abb22dfc7028821226222c45d4459b8026161c2cd456d8a7a15d42a9824b0b1914f600985870bc222ec89888b9225a006429985750026161c29e85a111d202bc2b681b6815f161c3e28a4b015d168629e88b9225a22ec2998e05226222c45c0459b949606da2b6c3a91bbd14f645c912d003214cc2ba8587168e0ea4525853d1bbe1f1229ec8b9225a38145a2453380fe004c2c385230a4b53c40db452380fe1bcc0ab8019063220bc8568dc906fa))) (q (q (ReplayFast.packedGroup 6 0x2bac6b981491a6d0c665e5827118090c16040824b060a164416a84b517990c5e5f68c07294a043c60689b918150c561de857508ba154ca1d858d287222ec0328815223e56549f68145028202c416a8a1707a10c1645d881527da0bbe16a8bce85b7020412542698d3208aa125c00b02d508e62e6959482d70b545e3415b818a23aa09bc15b030e405a051d50f07aa24c401640818352020202cc41501460d1c02c40858f661b944d881cf0be613ea040c1a70b0e002c0408085049604dc3564059882a13ec8998058826f41cc34a9193022a42f4766873101ce04dc0b7816b2ba600b411c934b0f9e15a420a84fb09ee1744212953484730f7c3b881850f6608e438d871f076a13ec20e89f2847308e441f8e32849706a41254255830a16141a283df04aa1ba441481ce84ab06142b384af099e0f7c45188c91115092e0429363034e1ab211cc83f0b29081e7b19196840b27145c141a38706339a08dcb8d08e62e02042c0850ae2069c0d4808f0ae2069c005811b110e0aac5468b431682068c7668b4482372dac5c28473059e2de47668b5a811f2e641558b52810b046c0d480850aa6069c047820517162ddc28d87091d9a27da102c553077e0b3c53d8b611d9a2dfa047c1a70409021604080850352002c08d8571034e023c1028453034e02041038b47171a1984aff81d30966507a103c553059e081c109c46f0d420692103c1a717023b345b1420595222e3a08dc1a70352081408d8553034657645d58473171508160d381a90016023e0478b68834722e446291290fd61fd44e28b8e82bf40fc875850521b5046e18d81a70102002c0d4811b0d5902160c28583068a1dbc3729117119229cc0d1906f06e60dfc40691e513ae057c333847f09f6129494b8181129210a4a9a89c70109068e372817b1bd9057e8f2847b13ad046e0c28583068a06a41ed8731217a05ac177811b076a4afc6f6934717b1046e85e8731022a114c2c18567030a1dbc37288c909f6264420c95d308fa26ca057c6e501520e4c20684c5205a19b44fe4081834e02bc04080af034e0b545a5410fa7da205445d851d0a4e2262057c1a70016414c45d8815015e06a452f40af834e414c45d881500164fb4047c2d5168502060d48b86803306a45c74017896a305a008c0112b8646bc0744013830e133c257400b8aa60bc4009801700160484047401783620ea400b94cd07520bc4009802b0102002c00b85710242006405794f5164e0b6c1d285bb165102be1788013015e145c0058121164102be17880130016048401586991651023e0e0802a81030bc4009802b0102002c09082068103002c057407f9b1e47ec6ae400b8aa6002a037c3051741002e178801302be0bc4009802b078e005c037800b107a1c840ae943900fe0b3c1a98e23023501fe1d48dd0801701bc00582f1002600ac00b807f011e161c3e582cf01020d4a047c06f00fe0bc4009802b0ae2163445c9129059e36b4665407f85c6002c00b83a929ea01fc2f29053062a0fb466c407f879a0ea417188b911763d9c2d68ce680df01bc00582f1002600ac00b807f011e043c0ab86ed059e37b40b1410f8a2e15c41a98cd9106632da047c3c72872059c1678cb280ff085400b406f80fe002c1788017002600ac2c387cb00de02063768f8d023501fe0d8821280df0f1c1b48255011d002e2a98205001501261368d5680170bc4009800b003200ac024806d059e0d4a024c00b002e01244378f9906d10126178800b0a2e006400b873502c601245298a17001e3332024c00b00de006400b86e705e2004c2b881210092163c2598369023620bc17b80a705ca05e431c8081088d002e17880130ae2163445d8815117200ac1e3943902ce01bc00c80170dce0ec403f886f011e0b8c39d9383272204fc0a6800b223e332a047c699197d01fe17880130ae2163445d8815117244b401583c72872059c00c80170e6a01fc512873b027e447c34c83fe80ff32d4504800f1bc501be178801308ea006600b82390a6a14b428987c10d3e1b9c3b787610ece18cc96a8749011e19e42e3864d14521cca00bc06f00320bc400981210056005c03f81a303620b1c605407f802e0bc4009812100de00642a9802b2bb222ec89882c700fe018c606407f83620bc4009812100de00640d1801785e2004c090806f0032154c5ea8bd32bb222ec898907d0d7a006403782f1002604845ea8bd32bb222ec898801702ae28b46f68bcc80df154c00b86f300320bc40ab80130ae20484037807f0a3613ec20682ab182901fe178801900260484015807f038101be178801700da00640098121062e01ba03fc2f10026048400c801700da15c42c688b9225236c44cf838c8033154c17880130496146c03f80190056005c1348319021e0b1c1ae43198a360c621aec439132635da18cc2c71b1509a617880130496146c03f801900560f1c00b815709aa15c46718cc70632565c35e82e91bda28d4668424b8aa60bc400985710b1a22ec40a802b078e50e40b088b928c603c4077807f0032005c26a824b058e565c2d395a92b922aec134424b878e0bc4acb85a7031e0644513826880ff06c400c801705e2004c03f824b00550c6667183a705d241f2125c51b0aa6092c087c3c709aa15c41d18ba905d222c203fc55303620bc400985710b1a22ec89888150056) (ReplayFast.packedGroup 6 0xa24100ce051aa906fe3c780918aa603542ba858d1176205445c912d053e00ec005809107fe4df47a480cb141a340465240cb917244b49be88bb102a154c1d18aeb2b92032c1004091804e00ec06a85530aea163445d881511720a7c0058091037e3292048c8bb102a154c04842018262068a0f4c6e525c106fe1cf88eb2bae05140a08ccb034744b43b583cb1cd608aa0bac1730305036e25a88871f7622e4896850726f9035601d802701022f2c2a9817501aa301444a834681ab036c5ee80d5181e146c605875d1326303206ac5531336035448740db88ae159c25e8453015210344c98add17b240b42208c0d01b6199c17788ef02f905d6040803b0aa62f2c01383190bca052e45d80d5902a024642095c8809302a42068add17b2110406a89e101f60bba01dc03b0092009c16a809101521304058814a82d7154c2ba814b096a221c16788b9194644b47dd85070b25052e1678c9880cb159c25e84530b0236fc37d922b0d1e02a42068064812302a420684c508822b7421380d50816133c177403b809215d401d802709aa161c0a5855305aa02440ba816b1c4241cc3818201197a1b3c65a416b85aa05aa0bac2d50a3605ac8c987b3015213040588cd082d7146c1cc8575015213040588cd119aa47ec65a8c61186e0d54424850704e902c62a98575110e02c445d40918aea002c65384b5110e551445c88bb225a2054048859282970a7c024803b004e052c3c784bd05aa002c0b581a3037e02a4206899315ba11041178cbc82d7264c657414b85aa12f43c78553053e0ef4005851b029605ac0df80af048e02a4206824b15b905ae0578ce4829702bc656404981020704024855305aa02045e68571110e22ec05484c10163205411c40498076009c16a82db0aa602043c78bd70ae601241098bd48093146c0578bd2807700ec0f48553077a15d42c694391176057416a82cf05ae20546178539223d00ee01d80270aa601242ba858d118a1fac45d8815077a50e40ae88b928760a7c26a82d5029602444c489c52bb60b5c88f9595028a050405884db1446289c47b8a08816344b414f832328120da2024c553001602040b582d5179a12d42c888bb118a205489887eb146a27145ea8bc90ad20f540248b0705ae2ebca37820308ee14a449182bd02ea0cfa024c9c517920efcad18fcd05ae19fc38189f5175d00ee013804905f6117426a8553007501965ec844911de542a01dc575287600ec2c680651176205416a8091223e56541678145028202c44fd83d085f701240f4c0810381012601380490aa607a2177d349084e2522125c441045f109c4b841e988ba13540a5c5750b1a23143f588bb102a0ef4a1c815d28760b5404889c505ae447caca8145016221dc3fd8005141251bc4db409180ca002c501911f2b2a00e4098814b0162202a024c553004e012404082d50d421e3cad28bd68093154c2c888c50fd622ec40a85670102002c3c784bd04960e5488f9595018a4ac4465809105f608bc16a8bd6804f009c040804905de0dec2ba81e919860aac6b941e98102009c02482ef06f615d4005831503d2205445d835c86f72f2c1648bdc862b0bbc013855301020c52177c049004e154c04082ef06f6330c68295390832204c40e9129121225ec45883f88833002c69c88eb018a162a1fcc9b91b010dee28b82ef8aa6002c177837b19860ed61648d0486f715d42c688bb102a002c9f68ca506370b240d74049804e0204024831b0a2e301c6618b031ae50d7644382d0868f2f2c60280cf0cc50c6e02480270aa6020400583190aea163445d8815068e0c6c6614347804e154c0408049062b0c642ba858d1176205400581e986360d1a024c0270aa602040058457062a0d746038d390f1e12f46c180a92a72012463081e906f60e96409838da25a44a452d937c86f723acaeb80c5027e060c0b9816d10d90d7628b8315853e009c2a9808100160bbc2ba858d117222ec896881506ba34e45558cc311d6575c065814106290d7601385530016020417785750b1a22ec40a88b9225a0a7c9f68ca514c22bacae48143028e0c56115878f14dd0c1663f808a85df301c53b8317102a50dc45d8dda837f0e644e281bf10cd03e61a480f8804f009c182855305de0b541cc8575062a333450b8887096a22e445d9545059e44b440a835d0b250c562ba93ed10262054896886911760b3c16b8593138a221c64c8c3702ba51bc65a42ef873215d400582d5194e0bbc4434305804e0c1418a82d5071a0dec66d878f07270b3c64d437b8732154c25e83931026064416b80c506f630e21c9d12d2252164c28395a0871b0e642a993ed294a043c4098815225a44a443488bb0b2651ec4e2815d06aa15d42c782cf0d42505c1b4878f194226e464f4369988232fca378ca286bb063c6488190862b0c1400582d50a2e32a2177c8b9117644b440a8593031e057409f843105dd0c161cc8553077a15d400594390b1a057445d8815031e04fc0c180a7062a0bbe16a82d71861009e013808100160c140b5835d05de02049f694a5102a21a44e282d50fc62f5447b8bc886bb0d744f78bcf055630421aed3ed102a22ec16a8bcd18aa2f5a182c305004f009c040851705dd009e040824b004e07060e08dea804f02042a9878f05aa2f3c5eb802727d90d4e18d8cc3068f4fb4652431b9b52)) (q (ReplayFast.packedGroup 6 0x32a134cded2692133437c416b8602154c031801f02d612e456e8383018a572440a88bb2bb22ea20b5c01f0ace0c04037855300c615d40138a6d15ba0314ae48813102a22ec2c6851b071a2eaa065c5530aea163c45d88151b52032c6cc4063804e007c0a580628157237c54c406380de007c01394f1060205ac134806305f602aa134c01f00de009ca78830102d615d4044808e82d7154c2ba8bad055602ac5cb8add018a0e344098a7882971eec4d2406f803e02040378301164e02240b5406f803e15a40138a6d004e007ca78830101022c94adf82ab163e154c0a595d8803f007c03783011695071e2ba85530b1a22e48968268828715d45458855074e15344868dad1bea3d249be8143028e136c106406f803e01bc0e38317873e0d4a0e3c027001606c45a1406f8102007c1808b14803f002c040802706020c5c00f8b210aa62e745b6857505562e4424a8ba1038e1cf45cf401f862e0c0401380810016007c5908575173e154c03188fd120e224c2c6912d071a381452b8ea916f5007e013831706020204590857505562e4400f87c10c5a1d94391871f00dd0c5e0058301062e0c8c1a3833e86a7145c18d433f9a5a2dca191c00b01020c0418b8b270633529458c431786020c8c18b8319073a161c087932f06350c66013808100162dc428e8319038e0c5218bc32306020204005831686470c04013800b01020c8c19f83478a2e0e7418d433f8aea1f041558b6b003e18b43b2871f0a2e0c62191c72b15890c6e2a6814905dd0c660558b74862f2c640878b24862b2c6415e8b6a860306c401340cb932e032a17dc38d11f90bbe2ba87550b190b7ea59932485b727c461542bd8aea153c48c4289896a239444342718796518c2838e36849702543d64247a81223f211cc35506922ed208bc573022d08be5bc80d5166907a62b881e884570eec5f341e98a36173a0e0c60320a5045e1df811682db256c05141099a7a07ec69540db9b02043c6c5408b9b1e360ca528d40810b360c0878d8c80b334e46a08d3d07962652013c0270102042402c808b020603fc005810706f615d40768a45078e066c410881506a62524898855328c6056406d84b51982018c28d8d79010a35da02cc0590212009c04081c103d215d40b68b47171a1b44aff416d8102009c084805902da07020f4c081004e042402c81c102da2c720e0c00b037207046528cc9294a330a0e0c0ed0382041c5c68b69294a2e1a0e0c57503820ed49f694a51026342c8968ef4838315d469c8d3f035e215477a41b997da301ca528c0c80b3042401381b900b205b45a34059837215ac22985530212009c076800b074601644dc81c1002607145b48b8b0f16146caec8b7728c622ec1e3881516b206448398801018a1f6c20d848e838b12f424441c1804e042404081c080b3009c07681b908a6154c0848081038205b45c791fb07962ddc0ac8a7b09662e2c02c8e3883832c74083837a8373042401380ed0102002c0dc8bcb194a330c9f6810f1026331c89689b91e92332a0dcc109004e03b4040800b0372070458e8b8714be043c4098b8b225a26e450341c18016020401381090aa603b40dc8107038226e418b8575038a204c40a912d1176066c2c683c7145d07162a9817527da0f1c6bf851b28c50706a1b837b037e066c4108815059205d20dfc3cb078e34320dccb69020e0c6a0bac1af27da34120b6c4bd01fe040c2448949081a133c8cb41098102161c08481b682d7320458f4109804e03b4084816d020e15d41de819b104244b443382d5102a154caa2943b0b661adc9f695db02ea06e40b584b519a105ae40a911f027e02140b541b9896a33320b6c2d5020e0ef42ba80ed033644b443388210b661adcaed817502da0b3c64f4175859e32820b6c57501da0ef40cd8821102a154caa281070b664fb488f813f09660e4c24484cf03d1058e0b682de8213009c040810703810356a0b867f1439022e5a38b1d0aea0aac5c24065921e06e202cc8910f0e2aba013c0810b0e009c0db4049821e299201dc2dd06e23812013c04900b203542ba803b004e002c06d855300ca28346608ca5192e12d444386cf073e0f1c0ac88b911763324077912d102a06640c8818f019a04fc00280850fde55ac28d83c7198212d40ac80f1011602a42608fd6810b07141b9808481b701946608c97151a332a032c57505560b24681404980b2009c03284bd009102be077883a815715d42a9858d0d32032a048c0fb13c247ba02cc0910aa603542ba803b004e002c0558059015e330465288870d9e22ec6648815048e146cab540af80b215d4155851b1aee02a483991930e421ecc6aa8d7907861c4c03140598aa615d402c8cc101b6332a02cc553053e15d400582ab1af6032c2c784b30a3647ec6bb8d55074a02a42a98aeb2b9204fc0628a3b02ea574c02c816d005902ae04880d50076009c3c780ab015e02a420684c5088208bc22a40af932601fa055c5670b0e02bc3e68109015210342628449205a0c0431d946f0e5e02aa084c51b021102460df80910aa603542ba858d117a1f9445d88150076002c1158cc1194a1b3c66482472ad6058c8398dd70e0608e461a42478512058a115c5530aea163445e87e5117644c445c912d04e2018c69b8d79045635dc7028d5520e6375c3818c6d047318a41ac87508457) (ReplayFast.packedGroup 6 0x5a400f80eb034e154c21483af03a200961d782650a8200cc012805c8133007c07593e9073205a400f80eb034e02a42a98bc303da034c0a1953f01320da419341ed97ee2be45f541d183a2047c60187391801074643388692252458c1bd9361180105a60b481a703a21cf460641d1803e03ac9f48169034e07440878c0683a3007c07581a702d2303ca1b826500d630141d980a90b0e15a43e691890cde19a44dd8887117244a49b08bf907aa370c1088bb7057623d4116416981d6007c9f48169021e007c07581a704ca02a42a981d103da0f540b184c10647041c09682b9041e19920f6c39f14fa38546168af9180107466108739183d05a600f80eb27d2007c0758357034e02a42a981438982041c5e1812d14fa05a2075c1b103da07442ba80eb003e0c8c55b81431b160e9cb03863f1aee037456e953682870c8c07581431b1a07440f683c7098215d42a9801f0e7e35dc44384b5117222ec0ac912d102a03b40cc8dbf02ba38146ad832f08120ed46bf414381d60c8c55b81ed03a2007c5468d7701ba1cfc56e8d8b028635fa191c2cf03d90c6e1cf8d7f2a720c6a17dc5751aa2353c1c685ae83db13040e880eb0152007c0d782fb1a26090c0f642fb81ba1cfc56e8d27294a346a121c3bd078107b60d88d0883a306c407581a7073906f61cf88bb1c3a2312075c1b10aa607b41b895d9117620540de81af078e146ca1c816102ba518c07780f101da03ac0fd801f075e13042ba81d10152161c09680c501ba5654121813f05f61f3c191859a85f7154caec88bb102a0314aca80ed1b7e22f43f2888f1172146c0d7801f072e10246aa8a851aae12d4226815105f61c1c38687dd07fa11c2204c3d908110e5e197937b096243d462f80771f6d0dc60f681bd035e07441e384c10152154c00f851b03f657640759463287222ec07680f101de058440a812d018a0374aca8d3714c2042469f84b5065e34e417d82cd0faa1f5c42b839683db06c40de81af003e069c0e880a90aa616cc5f683af2bb222ec40a913103da0b345db8dcb1b720c7c31886df125a1a120dec1bd03a20dc41e38418883b154c177875f2871106626080a908310f062ba8553096a221c1e081588833154c28d95d928c60f0645d80ed102a056c0964371878206c41b843c1815208aa1b8c10f003e34140fd873d19ea0cbc685432991fa241c89687e9033618ac475422b877a10c20dec1b1021e07440d3839f0aa6007c28d822b2bb21cfc45c88bb117a231442888150fca1fac47595d7028a050420c8371180e301419780c9089a2fe41a682dd0e1e0f043a8874f0652189c35f81bc88332f745f0832f08310dc61dd81e88457154c0d395d90e7a08ac60641d183620742182c4b517bd07462c387cd083a11640d781bf032a02a42a9801f0a3629ecaec9463287222ec46280f101de058440a87eb06e211545618d4103a222dc2608d7b1b0612d417d83051fb1116620e81bf0b0e1f342a9801f0a3611bc53d873d1b1e13040e890ed096a35ea20ec459035e069c2a982cf083911be1cf855303d11166237847708b20f2423a4477834e2bf223ac1a717b911be1cf855314f607a422cc1a7181d11562a9851b14f603ac6c7443186ae175a214cbf50e722fda20ec1af12ce303a0d0c1a110d1106e1e183bd1ab50fe60d38bf283db007c0d383f9059e07b41068157018a2ab45764419823e0b3c5ed43ff859e2f821fcc553181a447caca82cb027e03145568bc0845723143f588bb2262454c11595da87a312d427f42838ae6154c14142df8ae6154c16f43b5a7da34f21d2c5730aa6007c0d3858f118a1fac45d8815181601bcaca911f004230a416b80c5027e2f0c5df8bff155a0d245f9437186e216ca1cec9cd18150e4e6148f3f17e50dee6168f3f17ed0dc657e95da86d31e3458042a387921dac1514353a3ea52ea152c0d305490d1e3908a8f0d121a3c4d6931b060d0cfe267813d02c60df48da4333873615442ba85dc864320f457f817306421e3455642f5820e037417a432f876615a43ec89a307663672155c77107ba0aac778832f18fa1954337855b005e44fa191c2e325de0a4218ac3d52855079e1d481e68603155c27440278c12009a080c3951611025e080809685f7155427042bd8aee500a009c567002506fe1de81be8557036451e4251830e0942134c1850f41099e0d78cee80c709cc031413b82761242103c0d704cd00ae178802a81a7034c32341dd878222a20b5c3dd0b5102062b588ee80df154c237405b8af6290a013c3850665007e04080630602007c58a857500b6018c03783011691007e0318027003e01bc04094f10ad229b41808b1516a605ac1e5855314f626620b5c0630602009c00f856914da020458a94f10aa615d42c788b9225205aa065c40d2bae23ac09f80c504d237b42f8820680df032c2ba806f0602154c00f856700c62d44055c383081a12cc2c788bb102a44c405540cb80de007c040806301122f52037c081004e007c2b38a6d29e20c042a980630016077445c88bb22522054065806f2bba023c658406f803e009ca78806e82d72d4caee8b4e81972f1c047c84111d501be1808b4f00c7023c180800b010201bc0b580630196146c15e83150e7a2e5a065cba908722e52047c301004e007c0b5806f00c615a453685530aea023c1e58a7b1332))))) (q (q (q (ReplayFast.packedGroup 6 0x71a04bc017003e03ac0838097137e007c006810701521304091808b01620b5c0874097803e03ac00b8099003e003408380d30aea154c05484c1025a031406d9595102644b42c9815d147625242138097110e0b5c49e40eb803e005c1de85750aa603ac06e873f097a0424054813112ae0b12098c0a902460b3cad94109803e0264075c01701d602a409181090a2e0b3c6874123877a0e6420e40eb802e03ac0068123026216cc0a78143059e38ec67b414f859e345a0a1c581068d04c619982cf1a29048e00b8109896a0422087c51718f104262ba855301b6163a075c0eb0212003405484b3077a007c04585d7096a0b3c0d78355188d042600f800d0766479433480eb096607fc06980a900b7016c0aa814f12920a94213817b09564a0458640eb801a007c0ff83990aea154caa2858f117222ec89688150b26565488f8131007244b42c982cf0346296426d40db917222ec89688150b26085c88f408b83b6261c8bb81d9083d02162c080dd097a159ca9380130c1619ac0e2809324561a3c4ea8951070e50c202dc3b323ca1b942b484fb09f2105426782a50121009605484c5081a14c4571848b205a1b642de4017803e009400b84bd05e9005e00f81a7004a4fa400b9437181e041c2a98c050152130409680c5110e22e445d9129102a08344758191181a2fb41b28bc305c24ff200bc01f004a041c4df8085004a15c42a980a9020e130409680c52b2a205445d88690732069c2c7808b002e414c02d408b8aa6163c054801f27d22f0c0a1808b138a0d3c06c82e1110e2ee2045c4b517f5021600f80990ae2161c00f800d004a041c9f481a70aa602a4260812d018a565440a88bb0b1e02143e5801703a6022c4ce80d9910e2fba045c4b50d36069460c40858aa602a408384c1025a0314aca88132252007c9f481a7001a0ecc5e1814323ca29f414790b9130e4d5411c867f04fe2fda012c01f034e009439f808501b2301c606801f08c206e2042c01f004a036439f81a7010a022a06cc01f004a026606e8adc804b00940d38bdd180a026460683a711e5026600f81a7001a07fc5468c0e810b0ffca5285b2804b15c40d3802507320b3cb038bde804b069c045801f034e021400681ff0ae200941678bde804b0b3c25a8025035d02160d3808501170b3c5f34085801a007c0d385530dca15a42b8808b102a22ec042408b898202a42a99595223e031409f812d09f613e420a84cf054902162c782cf060901ae2b3845701ba205489891631df22a6414684cf11be119c9de91be80b7581c6084059917623140de88150fd64fb44e28d68804b2bf41cc85530b1e22e445d88c5102a1fac88f93ed07c62f8461082f3054500362a9801f015203ac04c857500b2003426093e9020e04b40d880c501ba016c01282e126aa19fc33a9595102644a4a0b806a80b7007c26080eb0152041c09680dd0362016404c805b083602146bb83c11a790216054809900b2007c26080eb020e04b406e81b127d2016c06d841b001a15d42a985d7010a0d242c682fb1a89016e00f84c101d602a4083812d01b206c40698059013209941ea82b9041e00b40b1805b063634f202dc01f01a6130407580a9020e04b406c826507aa0ae4107802d02c603140d893e9001a016404c85532b2a204c0958f5100b63542035c2d7191d016e02d8d8b294a35fa02dc3bd06aa175a006c1b1003e03ac9f4805b003e03ac132806b0766016404c80a90b0e1f342608107025a0314045800d24e20b849428108801b130406d810f1a7a35140068d50821f154c475881510d2271418d40db9ab6358c1218d3081170ecc2b491890f2219bc33486dd1c5e1742042c099117244b42ba819902ba22ec40a80a923d6447a02dc01f178603aa02cc1b1003e03ac9f48059013215d400f80eb0152016c04284c1020e04b406e877d01160262042c099003e03ac0548553077a08ac2eb835106b602141708c69066631aa045c5530925021669987391a69016e02c8099003e03ac13280a907aa370c012805b010a058c04584b30645022e2ba85530b1e0a0c45d8d4122be363a042c08b010a34e428e82de810b154c5d980da80b7154c1de822b0bae0d6c62e873918b5016600f80eb27d2007c075826500d60ecc0548587010a043c3e6805900b649c494282e10982041c084d35511ea093202dc09901d602a4260810702120ef42eb80b1159501660878085013215d400f80eb0152154c6e181ad10fa03b402c8399077a175ca1d819b06b6016c113410f810a007c1d9809901d602a42c3856907ee1f348c486691376048c08483bd0bae0d441ad8aa718a1021600f80eb04ca01ac04c80a9021e08ac0b48d73010a0f2c26083c082d3007c07583b30b0e15a43e691890f2219bc33486dd137613040838e2e8247099405483d51b8621f410891b302462acc15d40998362007c07593e9003e03ac0d3809902d207441fc8393004a243c16d41d18132069c0b48c29181630ac2b98399294a30744c99607182905a600f80eb034e0264615826500d6305404c80eb096a0e9204cc01f01d64fa400f80eb034e02640e88c0d02d22fb41d780a9181e07b45fc9361045b458c48741ed834e370c5db89350a81074600f80eb034e05a404c8bed0b0e0aac0d69437181e2fe49b0891311260fdc2218c068133007c07593e90132) (q (ReplayFast.packedGroup 6 0x14e1d781d7115627b46e34027875e014c09382e3263e4a4c0f1400d802e007c0148027001a3a1458c40278ae200340848553029e00a4013858716e6255c7028e2116cd042600b801f0052042433983b30b7e053c006826516e2154caec88bb102a449caca4109829e00a4006801f0dc615c45b58b71110e23143f582d7023e2cbc0848b66829f005c006802716d1050e1d793e515fd00a600b800d0242050a006c14b029e055400f8e85004e00342b880290d9e05a412a8173859e2d6a0b4c027001a07041678b5c82ab009c006801f005207fc7428a00829f052c013800d003e00a40ff814f04aa016a0a7c027001a007c01481ff0ae20322091c6cf163d03265c686cf1709016e5c681c1170d00a600b801f0286048c01485210246007c013805b1716154c014810f118a1fac4e2805b0191048e02d8b9d0e5629a2064c32f16fd016e00b801f0052016c06483950296154c0f4832f1d0a2a1a064c05b029600a40648521003d0326013851b00b6052c0148553021e007c45c88bb117a20543f2832f16ee1c3c1a6874f0d8e009c5c2855311d60324aeb8141028a048c7428b588247214428d8027089a048c16e870f03ba1afc3a7405b802e146c2f288c50fd6053c00f95db0776052c742805a829f009c2a982f12bb222ec40a81308297005c0a14109936a04220a1c027239d04c652f8b8682470cbc5bb41138ae2154409140298052009c2f340298226009c00680290e7a0b3c5b041238da2163a089c029004e0034063c73d171500a6013800d175200a401383570a36161c3e790b0807b142442f4029804e00345c64027802e007c01e8e85007a007c1d5945f20e61a54063859703d6009c014410f8ae257644cc858e821352f41018360818f09941d583d30ee2160472090730d2a044c2cb85cb154a0f9c4e595090ce2183201ec01f007a1edc2e1403d835200f406381af03821cf400b8b6102962d72063c03d002e007c06381091632043c10a8b24821f154455e95d88213005c0e080db02962c82063c017003e15c41e380c7009204243dd8f15029618145b38b6d10aa3812084c3a7002e15c4b038965172a18fc0448c44818f10dc0e0873d074e15c4b038017172a02245ce40498aa2031a01ec01716c6007c00b8b270aa601245b9803d042a2ea201ec017003e01245b983c712da0eac13983d307c257640fd851b117222ec45e8b8128c650e440a889b0fca0b8c07680ef01e205740b08341067a1c0c084813f02ae06345cf84cb09ce054401e88d682130b8c2c0830f25de075c4af883713b22c3a024c437073e0f1c00b804917522e7caec81fb0a3622ec5c0946328720bbc40a816301da057409f88eb018a060c075c91f0135036e593873d164902c60d48b18815f2c145d5409997561e2c5c140978d1620fc19587608117154c2b88b2114a22b1202dcb611cee2d72012c3752b8900761a583c703e9005e0d8800d803e007408389bf003a041c0068097002e15d42a980250152130409680c50116036c02d87e68117005c04b801d003e00949f485750efa02a408384c1025a0314132828307aa022a012c01f003a041c9f4800d04ca025c00b85750aa62f0c05484c1025a03141c083cb0116016c2c680252b45022e00b83cb003a007c9f4800d04ca025c2ba85530b1e01cc012c8b9004a19fc1708e0a80b712d416840258aa622ec40a88eb04da34aa006c01f003a025c00b85750aa64fa408380a9098204b406280dd001a1ddc1d3820d1bea1df2006c01f003a041c05484c1025a037400693e9012e005c2ba8587004a1f2c3be8d79133a0f2c1e08d3e804b007c00e81070152130409680dd001a4fa404b801707662f0c8f2828f217200946bd8d411abe0f0c1e04025803e00745e181070152130409680dd012e005c2ba8109110e005c04b801f003a2f0c08380a9098204b406e8109001a0ecc8f286550dca031413285750aa622e445d912d225252cc40a84df031a0ad4144813f07f6248200ec097002e15d42a9801f00c6007422e80250116016c2c78099078e12f406e80af104244c41af40af81520b1204cc1af294a3412045c017012e02a4012801f003a1cfc25e80dd0aa6342cad883c70502518a02dc3a70ed215d445c88bb225a20540ba9263041a0f1c01c8e6b033202bc0cd4025803e007406e80250019007604b80170aea154c02d801d06ba163200ec01f001a016c00b8097015202c404c810f01d6160426080d301521c8449d8a8f0642022c344868f003a05cc772802d2ace0d8c4e88416803b0d0c51d801d0431043e0df8d8f1b060e9c28b841c8163016c00f80d3001a025c00b85750aa607fc04c8d7b110e22ec40a8a6f07021b9c39d82e31dda1e34798841f0495026602d8097002e026405884b520a635ca058c8b9117644a440a94170d0e05d202dc00d012e005c2ba8553003e02c402d877d028603ac2c780db074e043c410913104c5043e2ba9607040103ae45c88bb225a44c4ab48a2d0401016e0ff805a8163025c006801f0f2e016c05880eb01b504268fd8d5481d7005c1e58797001a15d42c382c30e0649ac41a815d121e38a451d40db896a35e2058c017012e026202dc4c101a602a41d991e50cd2016a04cc5750aa6163c45c912d26fa15d42a9858f1176205445c912928323eec0d78a390a0e575c4758161028a) (ReplayFast.packedGroup 6 0x7c00680ef021235c4702815881df179446287eb01dd042600c83ab0b62179207cc10900320f54010801f04ca0eac0d485e51176458c06382df164d031e0068bac80b301641df8839037a2ea202cc0c71719008602c80f9004200641e7801f04ca179416f88b922521fd40d48b1a8043008402c80f9003e0ecc2b985690aa6163445c88bb225220543fa8b772bae196c626813f0e061b948f284f90ec619a426689d081f3006402c8021003e0ecc13285530bca22ec40a88eb018a03e400f85530bca22ec40a95d7027e0ecc2b481110dca4794527866909f2256c26683068223007c00c85e5117209941d983d50ad200342c387cd0f22462436e892d0422521c08888391d9a2c92088c0191d9a2c7204cc7030cfe054202cc02100b200342f288c50fd603bca78809903522ca2077c00d040a03ba02cc0190aa6008400f83b304ca179445d881511d6031402c80f9a2f2574454a86691572129410886930b2d016600f805b003e0064766802a8043006400680590aa6048407c85730b1a22e445d88c5225220543f5839f11d64fb43fa80c50446007c4a993b70caa00848bc8d5681f301640068a5680b30164047811101f211cc4688b7a81f300642a988d10bca22e445d9129102a1fd44758d57018a03e400f41118032016408480eb875a003400f8265135641ac339943f26a61e6496c89850df9016600c8553029e15c42c688bb102a03ac00f8111072a0efc08b95a306aa19fc09894bd00b104c646881bd1905044600c814f0aa615c42c688bb102a03ac00f8265117244a40068131079e04441d594b322c605660d483ea8223205408880eb801a03ac535414f8aa6023c2b9858d117244a40a783bf0cb6568c381867f001a0564468898a82b300640a8c31504220f5400f8931076609940f5880f125a0a646f48294829f154c04785730b1a22ec40a812102620eb400c83cf2936006400f82650aa615cc2c688b9079e52cc0d48ad2824304242a9808f0ae6163445d88151172044600c81a928122b82084c0190b0e3d3207cc67322f103c600c959d235a5512032d1fb16ed00ae2b88019001a2e3c5948abf17320e542a780f92a8a2e0c16b80ed0bc62cfa00cc06501e200640158121002e04445ac847302122d5a088c0190056048400b88d116b903c60068019002e2d9200cc0650031016e0068587053900660158019024203c408882cf0eee005c2a9805b0da2265a088c0f100320f242a98a7b005604841678017003e2e345c594ab01ed0426a51817102c60444085894913fd03de00b88d1170d03c600b80f681df003400b8b8e81d7003400b877714ad00661678018811f00344688ba080cb06a40154019801a005c00c802b802e00aa031c5711642414c0e08a8b11762c643fa83af0b5a2c6a024c57500c900ae015800d165256fc58b8a8d1b5a2c7c489889300922c640059053164229740898b2680930034adf802b162e2ca46d689131126243c8988a8d163e414c5908049164e15441d089970966181a024c02b001a56fc58b8b291b5a244c449905316422a3458f83c9001a2ca400f94ab0aa629ec592402b80c600ac0058575011e055c02491fb151a36b434389131b9e209c449815d1e924bec07680eb040e27fa075c00b01d60ebcab88b79080e043a075c06d14ba2de2024c08f02ae00ac1e382f10aea00340758bad01de01247168baa81df003454b8b9881d7002c006806d14ba2e0c5cc8abf02ce212a047c00b04e600ac2ba808f23f62a346d68687121e244c6e78827112605740b28f4920a603bc5c8895516f603c41f78b9e811f00ac1e3800d12ea2e842a68517287205740b38b83011e03ac078c00b001a161c4f1906b092e1b7c3a288f91341023e006802b0a2e25d404780eb8c7e2eb2047c00d1732153401583c70a2e50e40b38b8302c20574a3180ef01e2414c45e87e51176205445c897500160bc416781090e8a2684381862102a2053c3e0871d1501018e031808f0aa600345b283cb035e29ec5b0801f01d62d8c1d081c11bea2d74420820c81d706bca55831716b9023e0318575078e03ac0478dad0d0e244c6e78827033603c44898893126e15d40b0905316da007c2a9880914f62dcca558b70811f03ac0318169011e15441d0876b078e15d46d686870da6243c6e7842302b1023e0068ac7121e244c40a889320a62e7c2a9808e82d3154c2ba8dad12261a1c6e7890f102a1dac4cb869909661404430844b003e05562b5867302b61232075c063001a2dd40758bad001a07040448ba081d7007c339800d062e2f645d040638aea03ac03181af0d9e2d6a031c57501d6052c2a8800d00c60554572894f1b5a373c487815987e209c20aac0eb0aea2a340a5c00d17321b3c5ba40f7859e0422075c575001a03ac5b2892f16b616243b583cb110e153c0ac84ff00e622e438887150d0244b41c6937d02ca05842859321089e03dc40187d50ff2197420080cd051103ae075814b029e0b3c0848ac929e2055454686990a2e2e420aad4f1001a2dd418b8ba0829f00345d58a8d172903ae00680eb16ca16240e140eb81d6007a0a5c00d175a2a345cb40eb8aa60f1c0fd851b0e6a00340878a7b28c622ec5ba8b8301da20541cf8191062e03145d0816301d61072084c00d171e2e145468b588053553458e400d801a00a40058e850295))) (q (ReplayFast.packedGroup 6 0x2c6a580ab125235b206dce3b1add03660058bf123f634ba058c439058e349a046c2d5001602c404680db01b206cc6d281a7184638ec1678d6b1c423482058c00b01b6036405881b319be369c16793e91a4502c604680db0366069c005835722a624243f582cf2b0e2f4461393e917c5023600580eb0016036407b800b036602340058cab077a15e42f582cf1a5e099c6e180b12a9203c207bc1b31a9503c61de855f0732561c42481a110cd036e06d8839034e002c0d98c2319ba38ec1678d6b1a42370c7a880b110ce561a06dc0db001603ae0d98d4881b7002c06c83bf036629c46a587090aee4eec2ef890f12262054413808d074e157c1df89411c6d036600581b3009503262068e390f0213d2063c0c7159e245c8598741221d031e35e88c3122e43f43a390b48163002c3fe8d851a760d6463840af80162dbc5c48357174500568388015234502ae00594a88093002c5b78049174902660058b5f059e2e22047c57d0a91022e2bc87690aae396203ec00b16dd01ce28a8c2680df0efc9dd4063801635646c2878b1811016e00582d5169901660058ba4809333b45cd402b80160b3c5af40278a8a02ba010c00b1a4a57746904019801617fa00bc5190601003e0058b5e801b2e24005c0590056003c00583af0032003411687f4801b003c0058059005601242b882a10a2e161c0068019009a1ddc3e585510e72099400b802107b6009c1d78b7f13922dea02cc0490aa600ac007800b0032099401083db004e01643fa890f102a5654062914f25fd01660158049077e003c2a98a7b00160064132801700420f6c01383af17022dfc3b786e71de23bb44b78731217a05bc3828b0a809300ac007800b00320134006858700921ddc3e58551001e002c00c8265002e00841ed80270ae201341d7800d16ee0f143fa8a7b15162e2c4e48b868093154c015800f00160064132801700420f6c013804d001a161c5c68b77092e0f1438b83d1170900ae0158587001a003c0058019009a1ddc3e5800f0016005c2b8800d0542145c28d8ba1133a2eaa015c017001a2eb400780490dce00340058019009a161c24b802b0aa615c400b8b99110e22ec16b88151b722cfa024c017001a2eb4015804907720e642a9800f0ae2002c00b801904ca01340068587092e0fdc0878d9f11762bdc40a834f032238d459f4049801e002c00c8265002e00841ed8027001a2e0a015c00f0016006400b804d001a2e3a013c3af10f638240b888cf0c1248ea010c00f002e002c00c804d239d007e3b78251004d003e00b802b001e01640108019003e0eac2b880490352458c9fd88bb00fa0362015c00f00920e9c2b8805900422da4037960709660e0c5b5400f801e154c02c804900422dcca788b7114f60f2c058400f809200ac28d8019003e09942a98059004224dc5b48b7300b62dac25a800f2b3a2c6433f83db234100ae0108059003e179401588b922521fd45b3855300322da45b983bf0cb6016c04c827e80b3008402c851716d9016601080490aa615cc2c688b922521fd45b3801f00323b3458c801907aa099416f4049804200ae0068b748043005c024802b004201640458517003e006404781a900e64fec03e806280e7154c28b8b9f164e0e340398adc811f154c2b8808f042601f407b408f803e00645cf811b17b22b74338866b01be035c0b6408b805601640458571003e006404793fb0352048a047c021005601642a98571003e00642c380c91e9a0422045c553003e022c0d48019172e151c593408b8aa62e345cb811b00320f5400f8265096a03c47668b2680fb159c2a985710155016603e80590aa615c4015800d14ae159c055407d8056031a02cc02b0ae2052c0634049809200ac0108019003e016428d8ba927f606a406d40598a3603e2024c0210a36012401580f900fa2ea402c811280fb154c087805901f1012662280208057005c01583ad00320f3ca4d807d0042146c0158019003e003407c8553009219cc8bc81a9018a23ac4099129071a0b6a024c02b0042146c00f801901f209941e781a9009101f6010851b0056006400f8265079e0944a7981a901f2012483580eb29221b74377820300fa11b2024c99905062c92015c017009200ac010808b003e146c28b8473011e154c5bd94ab021311cc2b9801916f2221c25a88b92b3a0e3433f919b1635023e2398b7e8117042401580490032007c07b85690dca022c134813b022d022e5bb91fb1639012600b804880e7204c0ad40498056008400f83b300e6044404780210a2e022c00f855300323b3422984b91642055440a80488117008428b8019003e09942a983d5172212d476680f10115044600f83b3011e3772039c0210a36007c0158109188a016c2b483bf003209941d9855307aa00342c387cd13321e448c480730dba314c496410983920082047c5690dca4794527866912b64c6c3b1862d125900ae00b80210a3600ac010851b0212006400f80f9022209a409d808f0ad21b9408bd0bd09f100ae0ca80f9003e023ca55802a8213042400c8ecd022300345944109804200340ca801f0a2e2e8402d802a81f300345d540ef8ba24c6a010c017004203e400c800d003e09942f288b9225203bc08883cf021252cc0ac41118bca22e489480ef0fea22ec08893b7098e2dda088c11b01df179445c9129225a) (q (ReplayFast.packedGroup 6 0x7de1e5857b0ed60a7c0eec3a7145a10f40e988fd007244b4735819915de066a0acc14b03ba1b040fa412f83624fa40838265034e034c0ac812f00e615e40ed4159814e027c0bf8181067d04be039804b03b603e409d8a2d07961c4a06ec6a509321a84354910a81a3197c0a840b582ea05640b885eb02dd02a606880dd097a02a40d8812d00e602d2068c0d301ba04bc08384bd036203440a6caad04fd04be25e812d02fe027caab852f23de10bca8d40d181a6054c0a6809f054a04b205ac0dd15ba040c02580f9074e157c083814f034e076c06e80ff01da04bc05a80d1052e04ec32a8e56825f069c0ed8107029e0f1c02580f901ba12f42458655154203b470c40d1834e076c3c7814f078e012c07c80b51df2208470c40b583da012c07c83a70abe053c1e3876904e611740e791bf025e00ec2bc84cb1c32075c410882502de205442f8845031e064405a814701a21fec22887d10c8a09840fb82ac853b0b9c7884219812a029c10c41658156012c931843d102a207412f88691212138c16b82cf02ca054405082e1041e27140e140ab8096088c16a86ff035e2054434958705ae0b3c0b6822d01420b8405542998dfe088a14ac1c70513498c40e890914590a0e702820685030f644c094068017002c75c427f80161a0a138c00b08d5012e005804a84db002c573426980162852033c00b00cd099e00594d284c7002ca90425f80163a32129c00b1db1093600588748497002c4ae424380162df211cc00b193908b60058d228457002c25b42278016368a111c00b1b29085e0058d92842b002c5c94213801633ea107c00b1ac1081e0058d58840b002c6b64201801635ba0fdc00b173507d60058c1a83db002c6be41e98016366a0f1c00b182507860058bfc83bb002c5f841db801630220ecc00b184507460058b22839f002c55841c98016361a0e3c00b1ae907160058d848387002c6a141c1801634ea0dfc00b1a9506f60058b4c8373002c65c41af8016337a0d6c00b17a106960058cc48343002c66e4195801627920c6c00b189105de0058c3a82eb002c5de4171801631920b7c00b18e105b60058c8882d3002c6454165801631ea0adc00b167105660058c8682ab002c5d14151801634420a7c00b1a0d052e0058c248277002c6c441318016309a095c00b1b2d04960058da68247002c6d2412180162e9a08dc00b1a49045e0ab86f309f1044e73d8f610a0a3cba050c0a10bc6519440040a1a97a044c10181d9052e4a342f480a104a5044e2f181130516080c12780b902325262089d4bd0bc6080c13281070172006ca5a92392932231c0ec928d0bd2094a088c26529c24562084cb8d01f3002c0d98d8681ef15943df859e81b71dcc3ba84a4803b18cc3dc8737097e383c0e7860f0a960df41b9837f076e0f7c1e980f701b603e400e81b3171900760d98b1d16ee00a400e85790592059c4108b6916222d1a07cc0db059603da06dc1b30c661ee40e783d30c72036c59940f78c7218cc3dc81cf07a602340d98b2d05ae2d6206dc633011a18e416781b3165902363dc808d07ba4bc2046c933284902160eb83af229e166498f406380162e245be834916dd00ee0058073034e341c046803b00160b24662403b8016341c6048d3b0076018c1e3800b1a76012c6c38d850af2157c8a98903113a22b46be816301a6027c26083288077002c6838c090af234ec06d8d590016059c1e385790096361c3b4839f2a56381401d95f31afa2084411825f028a0214898885305fe4ba46ba40db8016341c1e3800b01a624ec04f804b1b0e52946be80850e2628b46ba408d801601cc0d38c091a0e15e40258d870abe34ec1cf8d890d0e36b4a8c86d30f06243c6ba8cc50caa44c467695271af901ce005808d0366012c03981a701b6352c61280f71c7635b207bc00b00960b3c69181e10669036e00581a700e606cc04680db01ee2fc469782d515be0b3c7028cab2762099c41080a71156076c89891631df228b483e828d277a07646a186bd1c1a115c2528093297600b207bc0db0366069c03980f727d2002c72e80f9069214aa07cc00b05aa02cc5e840f7834e06cc06d80d9001609cc72e80eb01660b3ca7640b38abe02ca075c00b1381036e00580730366036c16a82cf19564fa413340db801601cc04681a70366012c71080d900161604547868f0d12012c7108eb90e42036ca5280eb06aa0b3c68c8c49135a4c6c05381db131903ae2af827301670e6c3b49587254e19dc034886710d2195c32f881524c6051417c885d016603443fd82cf0fa5036e005804b1c42270206cc00b02ed01ce00581b3009601cc6a58da7072a0efc0d38c25059e03ac691812506aa322416a8dc319bd01ce00581b3034e01cc6a682d501b20b3c65582671b860b5c62c4073801606cc04681a72a4203e4a4f94a505aa03dc08380730af2036ca0b879d0cfe0424069919906e639248b193b10692208405385c51aca06644a48ebc8213002c38b8cb880e7002c03940f78016548407b857901b60b3c3ce871719f503e6005804b0f96002ca90839b293e0b5407c810707aa04240878ce11b8611aa087c00b024a03541aa812b187504260058c2717a215dc3cf867f233103e6005952101ee15e4160800b0f3a1c0c3b086bd20fa1c4c053865881ef002c613914917c5036e00580da81d7) (ReplayFast.packedGroup 6 0x1340de86bb1161016e3db91fb024100ae3bb876902aa0eac1d481bd00fa040c16e834d0d8a240c4848863109e0dba006c02b0132016c0d4800d0732012405581550242018e2bb814280b70454a42402b835200341cc80490156019c0d4800d00b60034742802a8093043c0d4816504860494087800d00920484031847300f9018e006806902b60ebc0e4800f00c601640eb8dc7080626ba034c2d70019018e0c283db075e0994727876f0dce3bc4776896f00c60b5c0ad406384ca0ebc0eb89b5014a371a029c39921a624ac35e86550e0a1db409f819305350126121800d07720e640ff805900a601a41f188692262095479d804880a70164121800d00c60d3c0ad82cf0866003c0628053015e074a0b2c165001a043c766802a82cb06a40874125837a043c0d482d50019043e0db810f03a205bc0908125049604ea092c1b703a205bc09083cb02ca085400783cf090e049402c416f83c206da0b2c16f02ca003c0e481e18f76099a0e4c2cf001905960b7945f036d014e02981d702c9070e9f691650efd05be0e8824b024206dc0b7800f0276043e087805882df06dc09081d1079e05bc289804d00b206f41d388b107da23f4934824282df06dc09081d102de53cc02c81c327f619840de416f836e048412181d104ce01f41cf83cf0f8249a402c88fd27f6040c0de413b8abe1b4c0b74069801a1ddc0578068815302a40e441018396040442689c480cf003409080670aee04ea0eec3dd130209f20ecc5b911b1073e31483590e9907162b2804a8387091c49541c1846608dc850408f8ac6114c04740cf819e08520dfc433131e01620a6c1c103da52940e4409983520262092c3a7029a04920d1c2cf03e505be34394191b9e4cd41f8890e824b15ec3b5812482db40b431d4165875e0b9c36d831082b327ac853415187b238f20a7c5030a0a41120a6c57b2a31052e3968019223903be07784a4829306cc005411b82364eea0a1c70902770efc7c041318aca37fa097c05d05ae0b4c0d2412982520694167823882530b2416a814e824b197c0ee4123835e012c0de411f85c608d49ec411b914e0af2087c7c104cd040e458805881d7049c98f40d397b2134a068c4bb0ac625fc0fe40b58b6a4c22003c00707e60e2c1bc802f0caa44e2057c0590cbe0852055c155001a02ac1a88242815702bc006815506b6056c17187f7036e0f5c2028f950416003c16381bd075e075c3b68f35263e1af4470813f1dd20162054c1c70872069204ac04b0f9d01760b782d502ed008610b81c50162068200ac05902aa482c0fd400b8156069c0d880a9002a16049f48021016a04fc0a1805d0016025406980d1021d0256025809481a73814167821281a3208440a8e31018a053202ec1db040e017455140b5809602d414a80f8816b012c0058165012b03ac0a54021834e00549f480d1001602ac1d781b10152012c1cc8021120e24243f487eb07c6025409f80b5263e079408f40b5a7d202ac1d78253014e075c9ed8dcb20e20a9c30b91a302062ab4187812905ce27542554095a4c60a62010c021034e00549f480d10016160405583af0362034c025811b20fa24ac35e86551dda048c18e8c5706fa0e141c382e7016a025454993c50c02184c7e1412387320ebc41888690eda094c1f1411b8296089c2f58204804303441cc81a7002a02ac1d781b10152034c02582e307b22a4c39287270236088c113811f029600842ae92ef123a21a208fc7cf0521046e1d7907d12561af432a8311161e14ea068c01527d202ac1d781a70362012c0ed80f9038a053c1e3805d104203441ec8a930af21c9c0cc815d2afa0864389939920fa27a40f640d1836202ac02e8821034e027e14181da80bb012c79d80f8802b02ac1d782f1034e06c402580d1002a073c0ed80f9027607142af83a70af60174103936d0e16243c4898e37102a44c44139399062501761e5805c802b034405581a701a6012c1cc80150296049411388f1040a008443391291ea247dc116402185c60ebc025947b06b6027c0b64015834e02ac0688263075e00540ec81310042078402ec2e31062243c9dd4015815603441d780d300ba005408d81230042080417182cb02d2027e05381d727b6082410d402189b2047a00ac0d1015601741d7802105c60054129801904e9005606982e5013e0b8c1c28dcb27b6453c1b5861702521a5c00a40219062243c41094171e920aa4010405d81560ebc08382e11c92094c02e854081a304bc05581a70152012c068814b04460494167822d03e60b841c7816d069e0812068c12f034e098c05581b10152052406880eb83c603ac32f82e1071e09b40344149825e02ac167827105c2046a068c2cf01560ebc0548165027e0a74786855f05e2052432a80d1065a041c8ac838f130604a49aa41498af61da41cc94eb03a623f41748039225a39ac222412f834e06c4054804b03b603e40e3813b02570e9c3b483cb0af6197ca8c81dc821f0b3c0a840ab836202ac01d40eb81d6076a055c1b100964fa408381a7015209cc055810f0cbe01cc0e4410f8096078c0e3822303860e6409583cb0166527c1a4810f041d02ae0d8804b27d20a7c0d380a90156078c0e3822303860e64095892b087a074c47e81450282068a055c1b100964fa40d380a9025e09a40ac81f7039207a40df81490155)))) (q (q (ReplayFast.packedGroup 6 0x15bc02a8a3a813b188c2fd84a500ae23542158099085e01fc096801120e2020c1fa853f08f202f4016849b01ba17ec02b841f023a027474a92fa80ff0044838809900ae2354215862301060fd42fd80090afa01fc3f0841f01ba12b429f864b094a0bac22d802d013a3a5419c89c3050e07c204ec2eb0bf6015c20f81cd2ae601540f892e7066e0a1a03fc0090afa17ec02b924311aa10ac2cf80110132188c04183f500fe0274252928109861ef43d1849b095e47d426880c7139e032a04ec07f001215f42fd80572486235421785c70c92513c05580d280ff00242be85fb00ae490c01988d50856167c0089071013200d4311808307ea107c03f809d0ca2193ca2784ef099e00b406180c5017e02c48aa89f8817f07e407340b199a6031c5ca80f31751027625284cd1f6901fe3248641037603bc26692ea80230264019805711aa10ac01a85fb085e080c04e80bf083e01fc0088009248615f471240118bf6015c20f81a7025a0474147801105ed01fe2fd8057006610ac04c809d017e00d4217807f025a0474147842b085e04b40d3841f04060044a2a407f806617ec02b842b0132027405f83f5001215f403f828f01c901fe04c933d001215f42fd8057248600cc46a842b0132027405f841f006a080c3118083005a133c2a4864b094a0bb40678373076e56348f183dd05fa07c44a4813d09f205744ac89ad0162380c410882322c6214c5c08bad00fe22cc5b940cfa3320afc465837705f902fe46a842f010612140968a33001200b42be80f509a219043f0409d806617ec02b83f5013a10bc06781f100ce490c2be80bf0306036424d813681b3235421781830afa126c27840bf806617ec02b83f511aa00d4101809d019e07c403392430356020c05f40cf806617ec02b88d5085e00d41fa80990406027415a82b10856020c6e583090306033c0d3812d0022120c05f40cf91aa020c0049243035602fe24f849b29c605e2058cb1d164a2c645938a7d1c2902be2688982813b10ac06e4099813217ec02b803311aa0adc05782af013a4e3c9b98623094a200408384d1011e0022057c099013a4e3c019805711aa10bc240849d0156200204cc09d0066015c1fa88d5271e0264057842f0106127405880ff026a00b2058c03300ae23541fa809d271e02bc24e84a1094641c407680830162008c085940f09a61ac45688763018e2eac5928b610d0e4cd2058c19d001102be21584810946037204cc09d271e00cc02b88d508560fd405784a30132120406e40af80ae235404e9071015e0cc474a938f006610ac04183f5005a02e405f856f0162232c514830b0ec6031c9fc80cb969e09ec5b040b181720a1c93c856301fe002204ec03300ae2354067809d085e060c01985fb00ae2354311840d019e10ac04183f5033e032c004849d226e133427584cf094a128c0bc8e7f02fa06d419d856f051a1d8c0639155169e2e2c0588b948197015c04180cb020e41c2067c5610012041c02b85610012020c83880cb82c6387a057c2b3066e41c2055c1390269029626884a312950276276849c813304e424e40938dba389a048c16d089101f6048898301f501ee025800880eb07142b2800880d30f8402587cb01b2029c1f4804b0f1e41cc33d90050125019e005800880b7159c2af83a7102a44c454c8191125614fc03d40598a32157c1d386c3273a132c4818907113a1fa4272819107f61372026c1b50019012689495dc8057380ca3a8e18802b2e1c4a68b68801f02b45ec84b9081a40b432a802f046100360d88009801a099c004800d801a06da004c00d009200ac1218009001e013400a807c809b0024007802b048600340e8804905c64a4c1d4811f009a06f41e687ff024e03ac97783f3257e01644ed807505a6056a02cc04d05c60ea409087c511d223840ad81e726d208447e1401583a215e41e681551cee07ec00a81210f8a51e4aee8709075a15a40ad8911122638dc1ac86290fca209c07687510e9a4df428286bd0f2a195404e802f00b249140334059a61a42d485281d9093e2b6200ac15503a21edc02c86c522a623f4481912d0fca05ac0ad8ead039d00260158243001a07440248155078e002403e80150f6e0164a52915303f623f40b1912d0af238640768059120e1fa410680c50abe01f400681d10092032c38980cf0136247c0de4015801a0744004807d02421a1c6e7815d002a04fc0c180ad00d100562bd8dad121e20549f681fb073e063c0c5855d018a2b7410a40098056090c17183a9053e00340e8804900b600243db85810132005409f8edd103e0b2423481bc813300340e88059078e055c26a855f05e221cc35e907d0af20ba2004c00d03a200ac121805b009204843e286870012373c40a809900da07ea04cc3cd05c6057419e83410c4215640c7813f25b221ca02dc2e307520f341d383a300b206f43db812100122054166888502b607ec2ac831e805700340e8802b00b60162015c049005605543b483a7013201f4362915311fa240c4839359109e1fa412d825d280a08340de81cb018a4b3a04cc00d03a254a4015820d018a01a40df82c9037901a6166815a80cf0b4c0de402b809200340e8805b00b20e9c3b4800f07860554015806700fa0b741a686c522a623f4481890710ba213c3f48303041a072c0628279135e06f2033c059001e) (q (ReplayFast.packedGroup 6 0x2404a875920e5013e033812880170024005804f00ba029c004405d801a04ba027c04f00d2003403d810b0f9608a431c810b0096040c02e816901e253040ba404f8012002c0068009012a01ec04f8637049e01ac01d8073119650a405a80a9009e2062035c00d00d2002404a809f01fa01aa04fc22900b901a6004800b001a01a4094406b801209fc46e812880d3003400c8103001201a49f480d9013e03a40d081a506a206e2034c00d020601ec00480d9013e01a403981db040e0534702806b1041027e08188b111fa44b416a809e80d3003400c800927d2040c1ee81a501d203ac31b862f00d23a240ee40d9803201ec00480f927d20362078c10302ea06540c6813b02d102d603d80b500f63e7498c88e70c9a07744768018806f088411f803681a72a7c985401981e20064004807b0f921cb4005812f01a619ec12f800281a70064004872d097a43e406986a90c6e4442078c009001603c4053812e81e30024005812f130e045ca3e807b0f9608a407841178012002c08781050492396c6fe90f4821f130400440f1820605d40b891fb02d1036616a812281a70064396807b0d421a9c0a5916d000502462068325089217a404840c1818202e48c740b1a3ea109c92c40ab97d20262046c00b025d015e1de8b3d01662cba029cb7b16ce070c5c040498092015c5c24049823e2c7c046804916d6014c5cb80ab172a23c45bc80b106b62cd44748172816302340248b6b00a62e5c05589611729014e08f8b1f011a15ec1cc80b116f23cb449580530d3a4cfa029c04916d6047c58f808d01622de413b8b4907323cb42af834f26f22cd44098052816302c45ca808d023e2c7c0248b6b01a63cec1c7836716b5034e08f8b1f011a2d24aa9940906d902c6046811f163e01245b588f101b22de41ad8b3511d21444aa9408d973202340248b6b07b202c45cb82d51692144416b8b34811b2e6408f8b1f16f202342f58b94811b01245b5811f163e00240558b9705aa15e40b38b49059e034c5ad813f1e1a023206cc11f163e0364518404981e2012473b8b9080930024078811f163e015c5c283bd1c2a2e5c520886700922e643da886a81e3015c5c28b9501e22e5c08f8b1f0012043c5cc873716f254ac5c882d527ae2d22087c11f01e22e5c5c28b9500121efc58f810f05b209d45c887032911043e08f8b1f170a0b3c5ad835506922cd45bc94c3021d03c65ca80f11732015c5c2810f170a047c58f83cb04e60b3c059949f16b60d541a4822e81e3047c58f80090e6e2de471d81b5170900ae00480f10356045c5948b75276e0d544108b3f005629fa08bc3e105aa2d4c2888b3f071e045a078c39b07c619dc07888690d9a2dd42d683af152103c60048a9104e606ac5948579016603c2067c2d5013102761dc8a4c8133026402b8b4681332d3c00483e102322d0c0678b512a66026408f8b150af20ef408d8b45000a02745a580f120fa055c1ad86bd1ca22cac8568dc9099a077c14086ac81332d4c04c811f162902665a7806f1226209c4878815019e2d442ef83bf0e1215dc08c89270abe066404c8e36819f04645a183e1169e00241d8811d168a0b8c5158b530e12047c58a806d169609d4067835b02ba2cac41586ac823f06ac004411d969e04645a1811b162a04745a9806f09ae245208ec3df0161046e2f58b4e82332d3c00481ab162a0ef470a883916a2381c5a94117943e2e3a08ac2d700a9012e004804b0212052416a81ae821f0b545a440bf8de602fa085c0090096002c710812880d7157c1d391311bf222c40e3806b0349041e7629586820b111c00884488207069c00440ff8f6a12ec2b187ed0fb61b5c14840ef82be2bcc2838503206d02be400808f015e277a072c26b04ca0382000c0010fe6225c11540d98092219a05bc9dd016e428c28690ae816f14140ac403581b200d2045cb21036607d2002c5790abe0ef41cd87692732482404584cb0a3223f4483814701ca44b473587e91c06066c10680b7000a118c9ad40eb83720d3c0bb40e9834a06e456f81ac802b00243da80eb170a005456a8a2b04762c7200ac51901d213541d8801481d703ac1d883b316d2227c5a340eb8012132c28c810514560f7c5bb85d5163903a635e86c90d862da405f810881cb1f0c10e40d981b21e1488340d98a0a140c824405596660b345ac402180aa0082069c3bd2be5033e1df811a80e70f8403940cb8ad2045a049c5690125030e08c8a18817f04c403d40b19caa01ea055d40100f502762af82e881330e9c0ea40818c36020203fc0db0d69015e0da800880ab053c820850d21f900d687390df0a0e40ea019c6130619008681c90dd0a0e4382008c0570bf6020c217842b01320044838807f025a027420f802102c61992010c09d00aa00cc02b88d508560264217807f025a004483888cb004228a413780e88043004483888cb05c617ec02b809d083e015404c803311aa10ac217807f025a00d404183f502c60bdc03681b3005a0cdc74a826f0722471c39480c700410276019805711aa10ac04c842f00fe04b404183f50816121406e80ab093e4a7a02ac03300ae235421580990bf6188c217807f025a0044838808307ea129404e80550816120c2688549093e121406e405580ae17ec20f8055119616acab940558bf6015c20f84cd00660a140fc828b039a) (ReplayFast.packedGroup 6 0x2a4402c4027813e03640548059077e0254013808b05aa2c5401780f720d619cc59286bd0d9500be054805901e20b5458a83e1164e1f1c1678b17005e1fd408d890e805f02a458d838f0631009e054805901e20b540138099024202345a8402780b6009c076802f01be0364054809524561a4c3468453095201a421389cf000e010c03389ed081e04ea017c0d9012a48ac3468453095201a400680812ba2019c2088427139d009e05480d900b2016c01383e123f6025403480fd1c6e19fc34e922b021e00bc0868051001a0204708892501ea10444008425014901460548703018a037c0518146804f0364054809501ee41ac339813b01d617dc028806501da200471b8251004d019606c809508a601a491584a90162260a02dc0d90152016416a809508a602bc07b809920d619cc09d80eb0bee035c099867f252a4cd46e786fd01da05742548427085e1e340c14059813e02a40268059171e016c5c58b1d2bba499c48880ed114a03640548095009a016c02c80f10f8e2e3c5c587090aee114c91584a9084213f45c38bd90cce01da02dc0f101520134046810900b202cc5c740598152013402c8065170d0166054805b009a04145c580ff00b20422032c05b009a03fc044810880b701340548143012a02a45bb83c300ca2e3c03480f9022e04245c585f902ce380c5c3805b10410196054804d028602a403240b38152027c0908b1c815f02a40578687162e04845b1402b815204140158bac815f02a457d85770f3e243c08d8a00815703641f2830e8073506401c408f85aa02ca043c0b5019101060c3804080bf025402f408380d212ba040c0950c15010e0c3804280ef02540404073815201cc1e583bd171d01ce0548b1d077e2ca2030c673158100ce0548ba116ea295c73b8127175500665e2810f08a6025406c84a901e2110420880330032061c8a38801200d00660548095021e03c40198ab30c22110400c8411081e114c06c84a900d2023c0578061013e541426991f50d724a5407c87a700ee01cc07580d1249601e418e803480e702a4473807307220ebc50540779fba3f9c2818fd4806b02a4505803480e702a48e99137006a4f6c5054033821e184404a844101e20064208840f00d2045c3ac863900e603ac8a3803280e7043c229809501b212a432a8697005e02ba030c10f012a03c422387592601017608e86ac80ab02a45ae82cf170d011e0548b16804302a4010813700a9010e3b984d1011d0106034805d095d00fe05d8d46806f087c0558020804b02a40268021843e0452008c025004210b421780111f850096008821f00ee172410f80770042004421a803680430094087810b012a01a410f803324ee182c0068021088e4c3430881170822036c057869680430254034821f004a00cc93b800d0c16043c085801108a610ec0bf803f044a008412080b6807f01840894033812a027c054810f021600cc22080c32a0204c430882448067025404f80a9021e042c02892cd0066111c038840f24961a4c12280ae806702a40858095259a0144034809f021e03642f6861111ea036c1188117011e02bc94a950509a5009608580f1012a01a410f8189030e18f432a927702760144016807900e2111c2f680330d4e03ba00cc40f01b5004610f814d002210b410f8011029a4b4441b83d50106025406c806902764ac42f48019047a023c0398033226a24c407b875b004a117c46480df12890096a8584a314e9004610f8011029a4b4441b83d50106025422980d900d2117437b8087085e04ec9588047008a02a40c0817f029601cc072802510e2010409c814f008608dc43c90ab203a40cc01f90b2829f4174830901520b61d0c126404184660904834902b203201048424011829a004403b414d8216403c0874077827601dc006414b80d24d2427d8197099a14dc544802d0be203044e9922a804b00941a08931101e0e248fe4149964a01240d18baa825f134c09740aba28202aa0a3c1d31701050e04f8b1c827b0d6c98740fd8aee4cd45938b1d12c603f209dc069012a4c1209cc1c120ad04de1678b2c826b2d548fc8b6282630114034810b260a01c492585e9000e02ba097c0690312455a04ecb25164e10f40e1809d027e2c644578b1a812344b406283a70ed20ef47358039167e2d4c0158433170627145ba40398072384a02bc2d700ae2c4a004c091001103060608008815f02bc00440ff81fe002202cc059001104b69e680088253485c004408f811e0022068c0d10011049e52a8008803b007400440f781ee0022092d4250011048e2d2800882431b54004411f94ce002208ec7a90011046e6e680088233284c00441178afe0022087c9df0011042e5078008820b1cdc00441039c1e002207ecdd3001103e6307800881e3176c00440eb83fa0022074c619001103662be8008816b158400440a983660022053c7b50011027e0d58008812b12ec004408d8f7e002203dc7b9001101ce2cf800880d7167400440698ac60022033c0090afa260c4d3835280bb13444ea404f80ca2e3a025c0090976158c33687f0807712fc00440198bd21852006d18d0011002e3d287a3103d00260058009001a019c09780a704ae096408781048017006400481b1001600ec025827f0a2204a2005c0190016080c00481b10119006600481b10032013c8c9804f0032))) (q (q (ReplayFast.packedGroup 6 0x2a40568005021200040248a2d120e1fa447e912d013e2c7462180290af2028451b8712801302a40028109171600040248a2d12061f9444e8009001604fc0ab8017170d002e0548005021200040248a2d120e1fa432f81d31886031455640098152000402480050212197c3b88b330c7a002401b8b76801302a40028b8b0e1e333a003c0a9000a01345c7800903fe001a004c0a9009a001408483a7013e2c740548005009a04145bb807b0002012446988fd25d21af400e8766800f02a4026805c800b02a40038075000a00240058bab014e040a004c00700ea002405480cf01520004003800b000a1e5c3b7809f164a05241678b6123f62dfc2a094c3027a2cea006c0750205002e0038075001302340814007813e02a4000804900122c9c27188fd120e44a43f480071652560c167804705ae1fd40074007815200040248009164e138c48487eb000a001c00589c51631002e0548005001200040248b2709c6241c3f4865f164a560c0e982cf008e0ebc06281110249002605483bd000201242ae8399000a00244338869225a2054898818f2b2a138c0068ba9005607ba004c0a90002012416a958705ae00245a88a01167a02845c0834916e645d406295291c61002605480010092138c47e912d1c0a02a400080490cbe074c06284e311fa0a2409582cf05ae0b541de8005001200ac0488b3116ae2d1403d81250866025c0294009815200048908b7f167602845b0400781522c6c0828b24800b027c005839900c602a40048011000a1cd41ad8007162645d406740098152002c008829f000a1cd4000804911e2068c09582d506b60d5c04c802f22ea002400f8b3c801702a439a83e10016000402482d5013200140398b2900260ecc008826512ea0a7c16b8293167e075c5ba8a4106ae21a445f88150dfe05042bc80a90002012406683991092136c0834013815200040248bad00660a2416b8b75027e2ab459f40118152002c002873507c2000402482d501320b3c523802116ca23c40d18b5706ae02145aa400da25244b43b58e6b0071002e05480050e6a0b5404c800b076603a409180a702320dfc09686bd001a02a4167829316ae04045aa400d81521cd416a80990016048c1bf83b3023200141f0914f0041002e054800b164e0034054873505aa02643b885eb17021504500400d8152002c50080a900162dcc59383570e6a0b5404c805701522dcc1ab800101422b7c5c0400b81521cd4000804905aa02642ae8771000a138c48487eb05ae2a0c167800b001a003c40d8b6701422cba007c0a900022c4c0508b1a801b02a41678b1710362d52005c0a9001215042888b2c801302a4598917516ad0016054800101ce03140248005001a00241cc855d117e56541a8881d121237e4005800f013e007c523400f8152027c58d400d81520ef400083e101ce00141d780c500920e642ae88bf2b2a0b5c16783511026207489489091bf200345ab8b81023201bc5c1400d8152000407381eb075e52d400d82e3271a038c4b580bd108e003459e80a116c5003606c80a9000207ac1d780750ede01b400f854900aa2cb45b284c903ae20d43a087aa800b02a400080e7018a0124002800d077a157445f9595059e0d441ab881316ce2d5489480d5014203a45ba400d815203140008049001222fc003c0a906ae027c58c4005818a001c00280098152000407380c507c201241db8009024603cc005c0a9013e2c9a004c09f00e5001e1de800585ae02a40008049165e0d5c45f4001804e1174008809501e20024002813b01d6103c2088007161e035c005802d0136109c085810f003201e43d1800101dd002e0218041094a109408740078152009c04a805900d2045c0674005815201640348027012a045c067809f001a01640138009084a27b4338866b000e195404a80f900d2045c00580a9000a2e7c5d48e7716e500160548a0b0cfa0e643bc89090fd6298c0548273013a070c0028b70801703640138427008603c43b8800f002615040a884690015004e0bc8182801f03640548453004e002403483e5008610942138095022e00440a9878d24b2273c060807f23ea10b43b680c7167500360548671004e043c020810b00b200240038095088210444b98bc50c4a01a408b8ab30d2a03c43d1867f0032195407c801108ba000407786ab006205ec46d84692262282c1678134800f02a40138009012a03e4034811701e2114c3b8800f0216043caf280710f461a543d380070106004c33889ed00821ac435c803f001a10444b58391075e05fc01a4013aa16494421f400f815203640138009012a03e43b88427084a10bc0068045001e239c0708023025d003e06b89ed008600b2004cbd901b202a40138013012a03e4034811708a6016456e804b00a202e404d82d50012003c04c405181b22b7404a8453245612a46df89d5084e20b492c83448097103404a85f10bd2506c27d402781e2009c02c83e100a21f1c078809508a62b740258bd9081a01840438781012613ec2d1807c80a303c4013808d00a202a4008802701122cf2028c0ad00bd00ce0548bad0abe206c0478bab069200ac5c1402f81522c645b394c3165d009e06c80a9004e2e8402c802f00222cfc04a845300d20e642ac8033075e0f940eb876d01561af409f818f1dd2205c5d6889d01ee452c5d5402f8152) (ReplayFast.packedGroup 4 0x15740958109011a2e2c38492672776243c4888913102a229441384fd26fa2e1c0ae816101962da4aeb88eb028a04fc26d82cd291a2cca001c0a9000e15dc004806b009a1e5c3b5800500020124264809f163a01cc2ae804f025604240468b8b0e12499c9dd80ed121e244440a885f114a310c8f7842501f6108498084fd170e1334036892d16d2000c23288ea801302a40268005000e0004024809f163a04ac0068108800f01340548007000a2e3c05480051716002400a811f170e2d6405f8b69013e2c74164878b168e03a45bb4009815200140848001009228b447e912d0cbe0024007809f0cf6074c01480c502c6002c00980a9000a027c01d802902c62c742248011082a36fc0768801146e3862005c0010012003c00580d2801302a40028b8b001214645c3400f815200140848001009228b447e912d0cbe027c0e98029018a058c0078013815a026c59995d30049004606c81630076111c2248427082610540a8802d0936128c554400f815200140848001009228b447e912d0076027c01481630cbe074c06289070fd2310c14b800f01ba111c213849b0946112455491be801f03640548005021200040248a2d11fa44b404f802907b2483c2f7800b0c750026054800502122e2c0008049145a240c3f2800916d21b143a98b330017)) (q (ReplayFast.packedGroup 1 0x27c58e855d025604240468b8b24ce5774076890f122604a4413844b007a4df2001c0a90006001c2bb8009000a01344a387970002012404f8b1d00e6) (ReplayFast.packedGroup 0 0x2a40038577001201ac026876b000a000402480030842)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43775 : (runProg 6 (evenMask 217) (s43775,get4 s43775 0) p43775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h43 h56 h64 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s43775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7019 u108 108),(R u1 Z3 1)⟩,⟨Z960,Z4316,Z960,Z960⟩,⟨Z1731,Z5256,Z1731,Z1731⟩,⟨(R u49 Z2577 49),Z6066,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3644,(R (R Z7551 u64 64) u108 108),(R u65 Z129 65)⟩,⟨(R u24 Z1111 24),Z4466,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1967,Z5389,Z1967,Z1967⟩,⟨(R u56 Z2789 56),Z6284,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z332,Z3875,(R Z7824 u108 108),Z332⟩,⟨Z1327,Z4722,Z1327,Z1327⟩,⟨(R u43 Z2193 43),Z5531,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z2998,Z6538,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4192,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1491 93),(R Z4847 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5736,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3195,Z6662,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,Z7285,(R u65 Z27 65)⟩,⟨(R u24 Z990 24),Z4351,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z6126 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3716,(R Z7691 u92 92),(R u76 Z181 76)⟩,⟨(R u24 Z1151 24),Z4508,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2021 103),Z5429,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6384,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z386,(R Z3984 u8 8),Z386,Z386⟩,⟨Z1370,(R Z4777 u8 8),Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z5578,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,(R Z6567 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z757 80),Z4228,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),(R Z4888 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z5852,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z6696,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7377 u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z1007 24),Z4388,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5326,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2687 49),Z6182,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7733,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z4548,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u100 Z2063 100) 103),Z5455,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨Z2953,(R Z6422 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z465 14),(R Z4002 u8 8),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1409 u92 92),(R Z4799 u8 8),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z5607,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3062,(R Z6599 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4261,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5206,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z5994,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3303,(R Z6811 u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7519 u92 92),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),Z4425,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1930,Z5354,Z1930,Z1930⟩,⟨(R u56 Z2749 56),Z6228,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z294 u78 78),Z3842,Z7785,(R Z294 u78 78)⟩,⟨(R u29 Z1261 29),Z4619,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2152,Z5502,Z2152,Z2152⟩,⟨Z2982,(R Z6502 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z525 43),(R Z4031 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1438 u12 12),(R Z4823 u8 8),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2356 109),Z5675,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6632 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z925,Z4287,Z925,Z925⟩,⟨Z1606,Z5228,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R (R Z6868 u64 64) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,(R Z7106 u64 64),(R u1 Z11 1)⟩,⟨Z970,Z4321,Z970,Z970⟩,⟨(R Z1736 u36 36),Z5263,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z6078,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3661,Z7564,(R (R Z162 u8 8) u12 12)⟩,⟨Z1131,Z4478,Z1131,Z1131⟩,⟨Z1972,Z5410,Z1972,Z1972⟩,⟨(R u103 Z2827 103),(R Z6358 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z340,Z3879,(R (R Z7831 u64 64) u108 108),Z340⟩,⟨Z1350,Z4727,Z1350,Z1350⟩,⟨(R u43 Z2204 43),Z5539,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u43 Z3005 43),Z6546,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4198,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z4854 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2456 u64 64),Z5746,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3201,(R Z6671 u64 64),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7313 u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z995 24),Z4362,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1810 103),Z5310,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u56 Z2646 56),(R Z6142 u108 108),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3724,(R (R Z7704 u64 64) u92 92),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u24 Z1158 24),Z4519,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2025 103),Z5436,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6394,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u80 Z394 80),(R Z3990 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1382,(R Z4783 u8 8),Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z5586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3046 u107 107),(R Z6574 u108 108),(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4243,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1527 93),(R Z4901 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z5954,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3258,(R Z6707 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7395,(R u65 Z64 65)⟩,⟨Z1019,Z4403,Z1019,Z1019⟩,⟨(R (R u100 Z1870 100) u108 108),Z5335,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2708 113),Z6196,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3767,Z7744,(R u14 Z256 14)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4552,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2083,Z5462,Z2083,Z2083⟩,⟨Z2962,Z6430,Z2962,Z2962⟩⟩,⟨⟨(R u14 Z478 14),(R Z4006 u8 8),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1414,(R Z4804 u8 8),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z5644,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3072,Z6606,Z3072,Z3072⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4265,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5210,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6000,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3313,(R Z6831 u92 92),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z7525,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z5361,Z1937,Z1937⟩,⟨Z2769,(R Z6250 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u78 78),Z3848,(R Z7798 u108 108),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z4663,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z5510,Z2159,Z2159⟩,⟨Z2986,(R Z6510 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z533 u12 12),(R Z4039 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1472 29),(R Z4827 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),Z5691,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6640 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z930,Z4295,Z930,Z930⟩,⟨(R (R Z1654 u88 88) u92 92),Z5234,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2549 113),(R Z6027 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,Z6903,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R Z7169 u64 64),(R u65 Z19 65)⟩,⟨Z980,Z4334,Z980,Z980⟩,⟨(R u100 Z1751 100),Z5278,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3675,(R Z7585 u92 92),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1141,Z4493,Z1141,Z1141⟩,⟨Z1976,Z5417,Z1976,Z1976⟩,⟨Z2831,Z6366,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z344 103),Z3883,(R Z7842 u64 64),(R u103 Z344 103)⟩,⟨(R Z1355 u92 92),Z4732,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2211 43),Z5554,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3011 43),Z6554,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4206,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1499 93),(R Z4869 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5800,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3207,Z6678,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R (R Z7346 u92 92) u108 108),(R u1 Z36 1)⟩,⟨Z999,Z4368,Z999,Z999⟩,⟨(R u100 Z1850 100),Z5314,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2664 100),Z6150,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u1 Z195 1)⟩,⟨Z1187,Z4533,Z1187,Z1187⟩,⟨(R u103 Z2029 103),Z5442,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2927 113),(R Z6406 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3994 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z4787 u8 8),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z5595,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u107 107),Z6582,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4248,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1533 93),Z5194,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2504 49),Z5974,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3263,Z6793,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7495,(R u65 Z68 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4412,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1894 u39 39),Z5340,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),(R Z6208 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R (R Z7753 u64 64) u108 108),(R Z270 u8 8)⟩,⟨(R u24 Z1212 24),Z4602,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z5478,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2968,Z6442,Z2968,Z2968⟩⟩,⟨⟨Z495,(R Z4015 u8 8),Z495,Z495⟩,⟨Z1420,(R Z4811 u8 8),Z1420,Z1420⟩,⟨(R u45 Z2332 45),Z5651,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),Z6614,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z906,Z4270,Z906,Z906⟩,⟨(R u93 Z1582 93),Z5217,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6007,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R Z6838 u64 64) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7539 u108 108),(R u65 Z115 65)⟩,⟨Z1091,Z4449,Z1091,Z1091⟩,⟨Z1947,Z5368,Z1947,Z1947⟩,⟨Z2779,Z6258,Z2779,Z2779⟩⟩,⟨⟨Z317,Z3856,Z7804,Z317⟩,⟨Z1307,Z4671,Z1307,Z1307⟩,⟨Z2180,Z5518,Z2180,Z2180⟩,⟨Z2990,(R Z6518 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z544 76),(R Z4043 u8 8),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4835 u8 8),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5707,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6648 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,Z4306,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6035,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R Z6958 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7209,(R u65 Z23 65)⟩,⟨Z985,Z4342,Z985,Z985⟩,⟨Z1755,Z5284,Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R Z6098 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3707,Z7625,(R u76 Z175 76)⟩,⟨(R Z1145 u88 88),Z4503,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2013 103),Z5422,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2841 56),(R Z6374 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z380,Z3923,(R Z7848 u64 64),Z380⟩,⟨(R Z1359 u92 92),(R Z4771 u8 8),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2245 43),Z5567,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3021,Z6562,Z3021,Z3021⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4219,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4875 u8 8),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2476 80),Z5815,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3232 u64 64),(R Z6686 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7364,(R u1 Z40 1)⟩,⟨Z1003,Z4377,Z1003,Z1003⟩,⟨(R u100 Z1857 100),Z5320,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2674 100),Z6162,(R u100 Z2674 100),(R u100 Z2674 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7725 u92 92),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z4543,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z5449,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u113 Z2939 113),Z6414,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3998 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z4794 u8 8),Z1404,Z1404⟩,⟨(R u109 Z2319 109),Z5601,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3055,Z6590,Z3055,Z3055⟩⟩,⟨⟨Z830,Z4254,Z830,Z830⟩,⟨(R u29 Z1554 29),Z5199,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z5986 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3296,Z6800,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z87,Z3585,(R Z7514 u92 92),Z87⟩,⟨(R (R Z1041 u88 88) u92 92),Z4417,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5347,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2737 56),Z6216,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z285,Z3823,Z7771,Z285⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4612,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨Z2975,(R Z6494 u92 92),Z2975,Z2975⟩⟩,⟨⟨Z505,(R Z4023 u8 8),Z505,Z505⟩,⟨Z1428,(R Z4815 u8 8),Z1428,Z1428⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5658,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3083,Z6624,Z3083,Z3083⟩⟩,⟨⟨Z921,Z4279,Z921,Z921⟩,⟨(R u93 Z1592 93),Z5222,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6014,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R Z6862 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7543,(R u65 Z125 65)⟩,⟨Z1101,Z4459,Z1101,Z1101⟩,⟨Z1957,Z5383,Z1957,Z1957⟩,⟨(R Z2783 u120 120),Z6270,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3866,(R Z7817 u64 64),(R (R Z324 u8 8) u39 39)⟩,⟨Z1317,Z4702,Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z5525,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,(R Z6526 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z564 u107 107),(R Z4047 u8 8),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1487 93),(R Z4840 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5723,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3180 u64 64),Z6654,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z953,Z4312,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5247,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6050,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R (R Z7021 u64 64) u108 108),(R u1 Z4 1)⟩,⟨Z967,Z4317,Z967,Z967⟩,⟨(R Z1733 u36 36),Z5257,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6070,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3645,Z7553,(R u65 Z130 65)⟩,⟨Z1114,Z4468,Z1114,Z1114⟩,⟨Z1968,Z5401,Z1968,Z1968⟩,⟨(R u56 Z2791 56),Z6286,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u103 Z333 103),Z3876,(R Z7825 u108 108),(R u103 Z333 103)⟩,⟨Z1329,Z4723,Z1329,Z1329⟩,⟨(R u43 Z2197 43),Z5533,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨Z2999,Z6540,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4194,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1492 93),(R Z4848 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5737,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3197,Z6664,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7291 u64 64),(R u65 Z28 65)⟩,⟨Z991,Z4357,Z991,Z991⟩,⟨(R (R Z1788 u36 36) u39 39),Z5304,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2617 113),Z6130,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3718,(R (R Z7698 u92 92) u108 108),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 Z1152 24),Z4510,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2022 103),Z5430,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2852 56),Z6386,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z388 80),(R Z3986 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1376,(R Z4779 u8 8),Z1376,Z1376⟩,⟨(R u45 Z2298 45),Z5579,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3034,(R Z6568 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z758 80),Z4234,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4895 u8 8),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2492 49),Z5866,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,(R Z6698 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7380 u108 108),(R u1 Z45 1)⟩,⟨(R u24 Z1008 24),Z4394,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1867 100),Z5328,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2688 49),Z6184,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3763,(R Z7734 u108 108),Z244⟩,⟨Z1200,Z4549,Z1200,Z1200⟩,⟨(R u100 Z2067 100),Z5457,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2958,(R Z6424 u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z466 14),(R Z4003 u8 8),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1410 u92 92),(R Z4800 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z5620,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3066,(R Z6600 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4262,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5207,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z5995,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3306,Z6812,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R Z7520 u92 92),(R u1 Z92 1)⟩,⟨Z1065,Z4426,Z1065,Z1065⟩,⟨Z1931,Z5356,Z1931,Z1931⟩,⟨(R u56 Z2750 56),Z6238,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z295 u78 78),Z3843,(R Z7786 u64 64),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z4620,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5506,Z2156,Z2156⟩,⟨Z2983,(R Z6504 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z529,(R Z4032 u8 8),Z529,Z529⟩,⟨(R Z1439 u12 12),(R Z4824 u8 8),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2357 109),Z5677,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6634 u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z926,Z4288,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5230,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6022,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3331,(R Z6873 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R (R Z7127 u64 64) u92 92),(R u1 Z14 1)⟩,⟨Z971,Z4322,Z971,Z971⟩,⟨Z1737,Z5265,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6080,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3668,(R Z7565 u64 64),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1138,Z4479,Z1138,Z1138⟩,⟨Z1973,Z5411,Z1973,Z1973⟩,⟨Z2828,(R Z6360 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z341 103),Z3880,Z7833,(R u103 Z341 103)⟩,⟨Z1351,Z4728,Z1351,Z1351⟩,⟨(R u43 Z2205 43),Z5540,(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨Z3006,Z6548,Z3006,Z3006⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4199,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),(R Z4856 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),Z5750,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3202,(R Z6672 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7314,(R u65 Z32 65)⟩,⟨(R u24 Z996 24),Z4364,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1845 100),Z5311,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2652 u36 36),(R Z6144 u108 108),(R Z2652 u36 36),(R Z2652 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3726,(R (R Z7712 u92 92) u108 108),(R u100 Z186 100)⟩,⟨Z1160,Z4525,Z1160,Z1160⟩,⟨(R u103 Z2026 103),Z5438,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6396,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u80 Z397 80),(R Z3991 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1383,(R Z4784 u8 8),Z1383,Z1383⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5587,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3047,(R Z6576 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4244,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1528 93),(R Z4902 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),Z5958,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3259,(R Z6708 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R Z7490 u92 92),(R u65 Z65 65)⟩,⟨Z1025,Z4409,Z1025,Z1025⟩,⟨Z1871,Z5337,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6198,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3771,Z7745,(R u14 Z264 14)⟩,⟨(R u24 Z1206 24),Z4594,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z5463,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z2964,Z6432,Z2964,Z2964⟩⟩,⟨⟨(R Z483 u12 12),(R Z4007 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1415,(R Z4806 u8 8),Z1415,Z1415⟩,⟨Z2329,Z5645,Z2329,Z2329⟩,⟨(R Z3073 u64 64),Z6608,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z883,Z4266,Z883,Z883⟩,⟨(R u29 Z1569 29),Z5211,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z6002 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u120 120),(R (R Z6832 u92 92) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,Z7531,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4435,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5362,Z1940,Z1940⟩,⟨Z2770,(R Z6252 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z299 u78 78),Z3849,(R Z7801 u108 108),(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),Z4666,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z5512,Z2170,Z2170⟩,⟨Z2987,(R Z6512 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z539 76),(R Z4040 u8 8),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),(R Z4829 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z5699,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6643 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z931,Z4302,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5235,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6028 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R Z6910 u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7202,(R u65 Z20 65)⟩,⟨Z981,Z4335,Z981,Z981⟩,⟨(R u100 Z1752 100),Z5280,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2603 113),Z6088,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3677,(R (R Z7587 u64 64) u92 92),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R Z1142 u88 88),Z4494,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2009 103),Z5418,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),Z6368,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,Z7844,(R u103 Z345 103)⟩,⟨(R Z1356 u92 92),(R Z4768 u8 8),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2212 43),Z5556,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3012,Z6556,Z3012,Z3012⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4207,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1500,(R Z4871 u8 8),Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),Z5808,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3208,Z6680,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z7347 u92 92),(R u1 Z37 1)⟩,⟨(R u24 Z1000 24),Z4369,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1851 100),Z5315,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2668 100),Z6154,(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R Z7720 u92 92),(R u1 Z200 1)⟩,⟨Z1191,Z4534,Z1191,Z1191⟩,⟨Z2030,Z5443,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z6408 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3995 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z4788 u8 8),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z5596,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3051 u107 107),Z6584,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4250,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1535 93),Z5195,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z5976,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3291,(R Z6795 u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,Z7496,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z4413,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5341,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,Z6210,Z2731,Z2731⟩⟩,⟨⟨Z276,Z3799,Z7761,Z276⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4603,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2133 u107 107),Z5479,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2970,Z6444,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z499 76),(R Z4016 u8 8),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1422,(R Z4812 u8 8),Z1422,Z1422⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5652,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3078 u64 64),Z6616,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z907,Z4271,Z907,Z907⟩,⟨(R u93 Z1583 93),Z5219,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6008,Z2522,Z2522⟩,⟨Z3318,(R Z6849 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7540,(R u65 Z116 65)⟩,⟨Z1095,Z4450,Z1095,Z1095⟩,⟨Z1948,Z5370,Z1948,Z1948⟩,⟨Z2780,Z6262,Z2780,Z2780⟩⟩,⟨⟨(R Z321 u8 8),Z3857,Z7808,(R Z321 u8 8)⟩,⟨Z1310,Z4672,Z1310,Z1310⟩,⟨Z2182,Z5519,Z2182,Z2182⟩,⟨Z2991,(R Z6520 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z546 76),(R Z4044 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),(R Z4836 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z5718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6650 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4308,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5244,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6038,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,(R (R Z6991 u64 64) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7216 u92 92),(R u65 Z24 65)⟩,⟨Z986,Z4343,Z986,Z986⟩,⟨Z1756,Z5293,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6106,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3708,(R Z7629 u64 64),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1146,Z4504,Z1146,Z1146⟩,⟨(R u103 Z2015 103),Z5424,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2843 56),Z6378,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 Z381 80),Z3947,Z7849,(R u80 Z381 80)⟩,⟨Z1360,(R Z4772 u8 8),Z1360,Z1360⟩,⟨(R u43 Z2248 43),Z5569,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3026,Z6563,Z3026,Z3026⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4220,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),(R Z4884 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),Z5845,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3233 u64 64),(R Z6688 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7367,(R u1 Z41 1)⟩,⟨Z1004,Z4378,Z1004,Z1004⟩,⟨(R u100 Z1860 100),Z5322,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2676 u120 120),Z6172,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R Z7729 u64 64) u92 92),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z4545,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2058 103),Z5451,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,Z6416,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),(R Z3999 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z4796 u8 8),Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z5603,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,Z6594,Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5201,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z5988 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3297,Z6801,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z88,Z3586,(R (R Z7515 u92 92) u108 108),Z88⟩,⟨Z1042,Z4418,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5350,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2742,Z6218,Z2742,Z2742⟩⟩,⟨⟨Z286,Z3827,Z7774,Z286⟩,⟨Z1254,Z4615,Z1254,Z1254⟩,⟨Z2146,Z5493,Z2146,Z2146⟩,⟨Z2976,(R Z6496 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z510 u78 78),(R Z4024 u8 8),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1431,(R Z4817 u8 8),Z1431,Z1431⟩,⟨(R u45 Z2337 45),Z5660,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3089,(R Z6626 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z922,Z4280,Z922,Z922⟩,⟨(R u93 Z1593 93),Z5223,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6016,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3323,(R Z6863 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7544,(R u65 Z126 65)⟩,⟨Z1105,Z4462,Z1105,Z1105⟩,⟨Z1962,Z5385,Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6272,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3868,(R Z7820 u108 108),(R (R Z325 u8 8) u39 39)⟩,⟨Z1321,Z4703,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z5527,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2995,(R Z6528 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4048 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1488 93),(R Z4842 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z5724,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3181 u64 64),Z6656,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z954,Z4313,Z954,Z954⟩,⟨Z1712,Z5249,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z6058 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,Z7012,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,Z7029,(R u1 Z7 1)⟩,⟨Z968,Z4318,Z968,Z968⟩,⟨(R Z1734 u36 36),Z5259,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),(R Z6074 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z139,Z3649,Z7554,Z139⟩,⟨Z1127,Z4469,Z1127,Z1127⟩,⟨Z1969,Z5402,Z1969,Z1969⟩,⟨(R u56 Z2792 56),Z6350,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z334,Z3877,(R (R Z7826 u64 64) u108 108),Z334⟩,⟨Z1341,Z4724,Z1341,Z1341⟩,⟨(R u43 Z2198 43),Z5535,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3000,(R Z6542 u108 108),Z3000,Z3000⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4195,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z4850 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z5744,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3198,Z6666,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,Z7311,(R u65 Z29 65)⟩,⟨Z992,Z4358,Z992,Z992⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5305,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2628,Z6134,Z2628,Z2628⟩⟩,⟨⟨(R u100 Z183 100),Z3719,(R Z7699 u92 92),(R u100 Z183 100)⟩,⟨(R u24 Z1154 24),Z4512,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2023 103),Z5432,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6390,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u80 Z390 80),(R Z3988 u8 8),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1380,(R Z4781 u8 8),Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z5580,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z6570,Z3038,Z3038⟩⟩,⟨⟨Z776,Z4235,Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z4896 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z5867,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3245,Z6702,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7386,(R u65 Z62 65)⟩,⟨Z1009,Z4401,Z1009,Z1009⟩,⟨(R (R u100 Z1868 100) u108 108),Z5329,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2693 49),(R Z6192 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z247,Z3764,(R Z7741 u108 108),Z247⟩,⟨(R u24 Z1202 24),Z4550,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 Z2069 100),Z5459,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2959,Z6426,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z476 14),(R Z4004 u8 8),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1411 u92 92),(R Z4801 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z5622,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R Z6602 u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4263,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5208,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z5996,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u120 120),Z6813,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R (R Z7521 u64 64) u92 92),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4427,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,Z5358,Z1934,Z1934⟩,⟨Z2754,Z6242,Z2754,Z2754⟩⟩,⟨⟨Z296,Z3845,Z7789,Z296⟩,⟨(R u93 Z1286 93),Z4654,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z5507,Z2157,Z2157⟩,⟨Z2984,(R (R Z6506 u92 92) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u43 Z530 43),(R Z4037 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1468 29),(R Z4825 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z5688,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6636 u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z927,Z4293,Z927,Z927⟩,⟨(R u80 Z1642 80),Z5232,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),Z6024,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,Z6876,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,(R (R Z7157 u64 64) u108 108),(R u1 Z16 1)⟩,⟨Z972,Z4325,Z972,Z972⟩,⟨(R u100 Z1749 100),Z5266,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),Z6082,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3671,(R Z7582 u92 92),(R (R Z164 u8 8) u36 36)⟩,⟨Z1139,Z4486,Z1139,Z1139⟩,⟨Z1974,Z5415,Z1974,Z1974⟩,⟨(R u103 Z2829 103),Z6362,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),Z3881,Z7835,(R u103 Z342 103)⟩,⟨Z1353,Z4730,Z1353,Z1353⟩,⟨(R u43 Z2209 43),Z5541,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u43 Z3007 43),Z6550,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4202,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),(R Z4857 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5751,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3205,Z6674,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7318,(R u65 Z34 65)⟩,⟨Z997,Z4366,Z997,Z997⟩,⟨(R u100 Z1847 100),Z5312,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2662 100),Z6146,(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3732,(R (R Z7715 u92 92) u108 108),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1174,Z4527,Z1174,Z1174⟩,⟨(R u103 Z2027 103),Z5440,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),(R Z6398 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z3992 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1384,(R Z4785 u8 8),Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z5589,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u107 107),Z6578,(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨(R u80 Z812 80),Z4246,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1530 93),(R Z4903 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2500 49),Z5962,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3260,(R Z6710 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7493,(R u65 Z66 65)⟩,⟨Z1031,Z4410,Z1031,Z1031⟩,⟨(R u45 Z1879 45),Z5338,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z6202,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3773,Z7746,(R u14 Z265 14)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4595,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2115 109),Z5474,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),(R Z4008 u8 8),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1417,(R Z4808 u8 8),Z1417,Z1417⟩,⟨(R u45 Z2330 45),Z5646,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3074 u64 64),Z6610,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z894,Z4267,Z894,Z894⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R Z6004 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3315 u120 120),(R Z6833 u92 92),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z7532 u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z4442,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z5364,Z1943,Z1943⟩,⟨Z2777,Z6254,Z2777,Z2777⟩⟩,⟨⟨Z300,Z3852,(R (R Z7802 u64 64) u108 108),Z300⟩,⟨(R u93 Z1299 93),Z4667,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5514,Z2171,Z2171⟩,⟨Z2988,(R Z6514 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z541 76),(R Z4041 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1476 29),(R Z4831 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2381 u78 78),Z5700,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6644 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z932,Z4303,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z6030,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,Z6946,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7204 u92 92),(R u65 Z21 65)⟩,⟨Z983,Z4336,Z983,Z983⟩,⟨(R u100 Z1753 100),Z5282,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),Z6090,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3679,(R (R Z7617 u64 64) u108 108),(R u76 Z172 76)⟩,⟨(R Z1143 u88 88),Z4495,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2010 103),Z5419,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2833 103),Z6370,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,Z7846,(R u103 Z346 103)⟩,⟨(R Z1357 u92 92),(R Z4769 u8 8),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2215 43),Z5557,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R u43 Z3016 43),Z6558,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z724,Z4211,Z724,Z724⟩,⟨(R u29 Z1501 29),(R Z4873 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),Z5809,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3209,Z6682,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7351 u92 92),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),Z4370,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1854 100),Z5316,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2669,Z6156,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R Z7721 u92 92),(R u1 Z201 1)⟩,⟨Z1192,Z4535,Z1192,Z1192⟩,⟨(R u56 Z2044 56),Z5445,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z6410,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3996 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R Z4790 u8 8),Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z5597,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,Z6586,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4251,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1552 u78 78),Z5196,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),Z5978,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3293,Z6798,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z7498,(R u65 Z70 65)⟩,⟨(R Z1039 u92 92),Z4414,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1905 109),Z5343,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6212,Z2734,Z2734⟩⟩,⟨⟨Z277,Z3800,(R Z7762 u64 64),Z277⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4604,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2136,Z5480,Z2136,Z2136⟩,⟨Z2971,(R Z6446 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u76 Z500 76),(R Z4021 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1424,(R Z4813 u8 8),Z1424,Z1424⟩,⟨(R u45 Z2334 45),Z5654,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3079,Z6618,Z3079,Z3079⟩⟩,⟨⟨Z908,Z4277,Z908,Z908⟩,⟨(R u93 Z1590 93),Z5220,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6010,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7541,(R u65 Z117 65)⟩,⟨(R u24 Z1096 24),Z4451,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1950,Z5371,Z1950,Z1950⟩,⟨(R Z2781 u120 120),(R Z6266 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3860,Z7810,(R (R Z322 u8 8) u39 39)⟩,⟨Z1311,Z4697,Z1311,Z1311⟩,⟨(R Z2183 u108 108),Z5521,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z6522 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z550,(R Z4045 u8 8),Z550,Z550⟩,⟨(R u93 Z1485 93),(R Z4837 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z5720,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6651 u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z941,Z4310,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5245,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6046,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,(R Z6994 u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7242 u92 92),(R u65 Z25 65)⟩,⟨Z988,Z4344,Z988,Z988⟩,⟨Z1758,Z5295,Z1758,Z1758⟩,⟨(R u113 Z2614 113),Z6114,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z179,Z3710,Z7630,Z179⟩,⟨(R Z1147 u88 88),Z4506,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),Z5426,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6380,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z383,(R Z3982 u8 8),(R Z7851 u64 64),Z383⟩,⟨Z1368,(R Z4773 u8 8),Z1368,Z1368⟩,⟨Z2254,Z5570,Z2254,Z2254⟩,⟨Z3029,Z6564,Z3029,Z3029⟩⟩,⟨⟨(R Z750 u13 13),Z4226,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),(R Z4886 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),Z5846,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3234 u64 64),Z6690,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R Z7370 u108 108),(R u1 Z42 1)⟩,⟨Z1005,Z4386,Z1005,Z1005⟩,⟨(R u100 Z1863 100),Z5324,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2681,Z6178,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7730 u92 92),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z4546,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2060 103),Z5452,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨Z455,(R Z4000 u8 8),Z455,Z455⟩,⟨(R Z1407 u92 92),(R Z4797 u8 8),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),Z5605,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3060,Z6596,Z3060,Z3060⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4258,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5203,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z5990,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3300,(R Z6805 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z7516 u92 92),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4422,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5351,Z1924,Z1924⟩,⟨(R u56 Z2746 56),Z6222,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z289,Z3829,(R Z7776 u108 108),Z289⟩,⟨(R u29 Z1255 29),Z4616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z5500,Z2150,Z2150⟩,⟨Z2978,(R Z6498 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4029 u8 8),Z512,Z512⟩,⟨(R Z1434 u12 12),(R Z4819 u8 8),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5661,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3099 u108 108),(R Z6627 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z923,Z4285,Z923,Z923⟩,⟨(R u93 Z1594 93),Z5224,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6018,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R Z6866 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7545 u64 64),(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),Z4463,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1963,Z5387,Z1963,Z1963⟩,⟨(R Z2786 u120 120),Z6274,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z329,Z3873,(R Z7821 u108 108),Z329⟩,⟨Z1322,Z4706,Z1322,Z1322⟩,⟨Z2187,Z5529,Z2187,Z2187⟩,⟨Z2996,Z6534,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z593 76),Z4190,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),(R Z4844 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5733,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3182 u64 64),Z6658,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z957,Z4314,Z957,Z957⟩,⟨Z1729,Z5253,Z1729,Z1729⟩,⟨Z2575,Z6062,Z2575,Z2575⟩,⟨Z3373,(R Z7015 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7087,(R u1 Z8 1)⟩,⟨Z969,Z4319,Z969,Z969⟩,⟨(R Z1735 u36 36),Z5261,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),(R Z6075 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z141,Z3651,Z7559,Z141⟩,⟨Z1128,Z4471,Z1128,Z1128⟩,⟨Z1971,Z5409,Z1971,Z1971⟩,⟨(R u56 Z2796 56),Z6352,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u103 Z336 103),Z3878,(R Z7830 u108 108),(R u103 Z336 103)⟩,⟨Z1342,Z4726,Z1342,Z1342⟩,⟨(R u43 Z2199 43),Z5537,(R u43 Z2199 43),(R u43 Z2199 43)⟩,⟨(R u43 Z3002 43),(R Z6544 u108 108),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4197,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z4852 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩,⟨Z3199,Z6668,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7312,(R u65 Z30 65)⟩,⟨(R u24 Z994 24),Z4361,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5306,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u56 Z2639 56),Z6138,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u76 Z184 76),Z3722,(R Z7703 u92 92),(R u76 Z184 76)⟩,⟨(R u24 Z1155 24),Z4518,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2024 103),Z5434,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6392,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z392,(R Z3989 u8 8),Z392,Z392⟩,⟨Z1381,(R Z4782 u8 8),Z1381,Z1381⟩,⟨(R u45 Z2302 45),Z5584,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,Z6572,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4242,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4897 u8 8),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2494 49),Z5868,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3246,Z6704,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7390,(R u65 Z63 65)⟩,⟨Z1018,Z4402,Z1018,Z1018⟩,⟨(R (R u100 Z1869 100) u108 108),Z5331,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2705,Z6194,Z2705,Z2705⟩⟩,⟨⟨(R u14 Z255 14),Z3765,Z7742,(R u14 Z255 14)⟩,⟨(R u24 Z1203 24),Z4551,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u100 Z2074 100),Z5461,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2961,Z6428,Z2961,Z2961⟩⟩,⟨⟨(R u14 Z477 14),(R Z4005 u8 8),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1412,(R Z4802 u8 8),Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z5635,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3068,(R Z6604 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4264,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5209,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z5998,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3312 u120 120),(R Z6817 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7523,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4428,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z5360,Z1936,Z1936⟩,⟨Z2768,Z6244,Z2768,Z2768⟩⟩,⟨⟨(R Z297 u78 78),Z3847,Z7794,(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),Z4655,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z5508,Z2158,Z2158⟩,⟨Z2985,(R (R Z6508 u92 92) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u43 Z531 43),(R Z4038 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1469 29),(R Z4826 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),Z5690,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6638 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z928,Z4294,Z928,Z928⟩,⟨(R u80 Z1648 80),Z5233,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2532 49),(R Z6026 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3335,Z6881,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z7165,(R u1 Z18 1)⟩,⟨Z979,Z4326,Z979,Z979⟩,⟨(R u100 Z1750 100),Z5267,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2591 49),Z6084,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3672,(R Z7583 u92 92),(R (R Z165 u12 12) u36 36)⟩,⟨Z1140,Z4487,Z1140,Z1140⟩,⟨Z1975,Z5416,Z1975,Z1975⟩,⟨(R u103 Z2830 103),Z6364,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z343,Z3882,Z7840,Z343⟩,⟨(R Z1354 u92 92),Z4731,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2210 43),Z5552,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3009 43),Z6552,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4203,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),(R Z4858 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5752,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3206,Z6676,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z7344 u92 92),Z35⟩,⟨Z998,Z4367,Z998,Z998⟩,⟨(R u100 Z1848 100),Z5313,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2663,Z6148,Z2663,Z2663⟩⟩,⟨⟨Z194,Z3733,(R (R Z7716 u92 92) u108 108),Z194⟩,⟨Z1186,Z4528,Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z5441,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2921 113),(R Z6400 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,(R Z3993 u8 8),Z406,Z406⟩,⟨Z1385,(R Z4786 u8 8),Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z5593,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u107 107),Z6580,(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨(R u80 Z813 80),Z4247,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1531 93),Z5193,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),Z5966,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3261,(R Z6772 u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R Z7494 u108 108),(R u65 Z67 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4411,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1880 45),Z5339,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),(R Z6206 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3793,(R Z7747 u64 64),(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4596,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2116 109),Z5476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2967,Z6436,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z489 76),(R Z4013 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1418,(R Z4810 u8 8),Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z5650,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3075 u64 64),Z6612,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z904,Z4269,Z904,Z904⟩,⟨(R u93 Z1581 93),Z5215,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6006,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3316 u120 120),(R Z6834 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7537,(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z4443,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1945,Z5366,Z1945,Z1945⟩,⟨Z2778,Z6256,Z2778,Z2778⟩⟩,⟨⟨Z314,Z3854,Z7803,Z314⟩,⟨Z1304,Z4670,Z1304,Z1304⟩,⟨Z2179,Z5516,Z2179,Z2179⟩,⟨Z2989,(R Z6516 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z543 76),(R Z4042 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),(R Z4833 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z5701,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6646 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z933,Z4304,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5238,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z6034,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,Z6951,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7207,(R u65 Z22 65)⟩,⟨Z984,Z4341,Z984,Z984⟩,⟨(R u100 Z1754 100),Z5283,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z173,Z3691,(R Z7622 u64 64),Z173⟩,⟨(R Z1144 u88 88),Z4502,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2011 103),Z5420,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2835 u120 120),Z6372,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z347,Z3922,(R Z7847 u64 64),Z347⟩,⟨Z1358,(R Z4770 u8 8),Z1358,Z1358⟩,⟨(R u43 Z2243 43),Z5558,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3018 43),Z6560,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4212,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R Z4874 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),Z5810,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3211,Z6684,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7362,(R u1 Z39 1)⟩,⟨(R u24 Z1002 24),Z4374,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1856 100),Z5318,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2670 100),Z6158,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R (R Z7722 u64 64) u92 92),(R u1 Z207 1)⟩,⟨Z1193,Z4541,Z1193,Z1193⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z5447,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨(R u113 Z2934 113),Z6412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3997 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z4792 u8 8),Z1403,Z1403⟩,⟨(R u109 Z2318 109),Z5599,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3054,Z6588,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4253,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1553,Z5197,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z5980,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3294,(R Z6799 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R Z7512 u92 92),(R u65 Z71 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4415,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5345,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),Z6214,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z283,Z3801,(R Z7769 u108 108),Z283⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4611,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2144,Z5491,Z2144,Z2144⟩,⟨Z2973,(R Z6448 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z501 76),(R Z4022 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1426,(R Z4814 u8 8),Z1426,Z1426⟩,⟨(R u45 Z2335 45),Z5656,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,Z6620,Z3080,Z3080⟩⟩,⟨⟨Z920,Z4278,Z920,Z920⟩,⟨(R u93 Z1591 93),Z5221,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z6856 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7542,(R u65 Z118 65)⟩,⟨(R u24 Z1099 24),Z4458,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1956,Z5372,Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R Z6268 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3861,(R Z7811 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1316,Z4699,Z1316,Z1316⟩,⟨(R Z2184 u108 108),Z5523,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2993,(R Z6524 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z555,(R Z4046 u8 8),Z555,Z555⟩,⟨(R u93 Z1486 93),(R Z4838 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5722,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,(R (R Z6652 u64 64) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z942,Z4311,Z942,Z942⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z6048,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R Z7000 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R (R Z7277 u64 64) u108 108),(R u65 Z26 65)⟩,⟨Z989,Z4350,Z989,Z989⟩,⟨Z1763,Z5296,Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6118,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3715,(R Z7689 u92 92),(R u100 Z180 100)⟩,⟨Z1148,Z4507,Z1148,Z1148⟩,⟨(R u103 Z2020 103),Z5428,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6382,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u80 Z384 80),(R Z3983 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1369,(R Z4775 u8 8),Z1369,Z1369⟩,⟨(R (R Z2268 u12 12) u36 36),Z5571,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3030,(R Z6566 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z755 80),Z4227,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4887 u8 8),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2482 u108 108),Z5851,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3235 u64 64),Z6694,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z7375,(R u1 Z43 1)⟩,⟨(R u24 Z1006 24),Z4387,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5325,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2682 49),Z6180,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R (R Z7731 u64 64) u92 92),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z4547,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5453,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2950,Z6420,Z2950,Z2950⟩⟩,⟨⟨Z459,(R Z4001 u8 8),Z459,Z459⟩,⟨(R Z1408 u92 92),(R Z4798 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z5606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3061,(R Z6598 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4260,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5205,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3302,(R Z6807 u92 92),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R Z7517 u92 92),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),Z4423,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1927,Z5352,Z1927,Z1927⟩,⟨(R u56 Z2748 56),Z6224,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z292,Z3830,(R Z7779 u108 108),Z292⟩,⟨(R u29 Z1260 29),Z4618,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2151,Z5501,Z2151,Z2151⟩,⟨Z2979,(R Z6500 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z524,(R Z4030 u8 8),Z524,Z524⟩,⟨(R Z1437 u12 12),(R Z4821 u8 8),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5662,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3100 u92 92),(R Z6630 u108 108),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z924,Z4286,Z924,Z924⟩,⟨(R u93 Z1595 93),Z5226,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),Z6019,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,(R Z6867 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R Z7550 u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z1108 24),Z4464,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1966,Z5388,Z1966,Z1966⟩,⟨Z2787,Z6278,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z330 103),Z3874,(R (R Z7822 u64 64) u108 108),(R u103 Z330 103)⟩,⟨Z1323,Z4707,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z5530,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,Z6536,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4191,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1490 93),(R Z4846 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z5735,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,Z6660,Z3183,Z3183⟩⟩,⟨⟨Z959,Z4315,Z959,Z959⟩,⟨Z1730,Z5255,Z1730,Z1730⟩,⟨(R u49 Z2576 49),Z6064,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R Z7017 u108 108),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43775 ok43775)
