import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 17181868148) (lf 57349)) (node (lf 990895282651873428) (lf 6420151563962208682000) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 810743593928343592) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 16845668388) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 878287699444989976) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 9371900831738748370960) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 123156845821996) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 1098979474550980664) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938911371) (lf 963877533244899358) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362444817) (lf 8265105198911463276568) (lf 4362444817) (lf 4362444817)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023657) (lf 114358336749576) (lf 2023657) (lf 2023657))) (node (node (lf 7822230220957885309060) (lf 864790088998453300) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 9371909845535072895004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 747682759690207244) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 107762206408726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3211625) (lf 7674728331454972461094) (lf 1204363)) (node (lf 352291) (lf 6715326490739862650896) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 900819985864507432) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 16846258284) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 10200834072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 86871619387416) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 100067235512366) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726417) (lf 140750642962500) (lf 7315726417) (lf 7315726417))) (node (node (lf 79724190736521) (lf 107215269134376) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 819740897712603164) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 116561655005256) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914994659388) (lf 7674728314962298044424) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87421443301511) (lf 900827140072210486) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 7822194193255813709854) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 10403037198) (lf 6510338079) (lf 6510338079)) (node (lf 3162411) (lf 1153049058022850582) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1153030369411907652) (lf 4630814725)) (node (lf 1026915284114751620) (lf 6420241635954756255760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 17046683688) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1130533259848810532) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888517) (lf 774708756574732316) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 7822194189957278826520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027415695) (lf 139649654702126) (lf 14027415695) (lf 14027415695)) (node (lf 13724904574675183108148) (lf 1130533262801600592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7748434236364146507923) (lf 810742494416699427) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 6715398554930970476572) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150809) (lf 1130480481410842632) (lf 14430150809) (lf 14430150809)) (node (lf 141304291655872) (lf 91268994875406) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 7896026205551489900678) (lf 1008911876090257472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 7379517371482252951582) (lf 1548443) (lf 1548443)) (node (lf 193520556818524) (lf 16845537300) (lf 193520556818524) (lf 193520556818524)) (node (lf 3350935) (lf 135251071254566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 878285499884830736) (lf 1153052362060709992) (lf 1543626759)) (node (lf 1035923583015338118) (lf 98965710602256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1130533259983028262) (lf 7315742763) (lf 7315742763))) (node (node (lf 17043571204107) (lf 783715955963707422) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664260750) (lf 8264952076524132401176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 1130538762775740532) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 900815587817930787) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 9371765730346996776988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761883) (lf 1130517864806744072) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 17181081620) (lf 3227913) (lf 3227913))) (node (node (lf 10268876937) (lf 17046986878) (lf 10268876937) (lf 10268876937)) (node (lf 4362575901) (lf 139648580960286) (lf 4362575901) (lf 4362575901)) (node (lf 843811) (lf 1130537656821645332) (lf 843811) (lf 843811)) (node (lf 3342663) (lf 127556637229126) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 8707610890496253411364) (lf 548875)) (node (lf 10551816850382935736334) (lf 83572547584016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 11677319208) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 16845832248) (lf 7047258181) (lf 7047258181))) (node (node (lf 79790579942186610048679940) (lf 83567380332568) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046897705) (lf 6420169582758764707864) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 891820488761327684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745353871) (lf 1144021518340046878) (lf 11745353871) (lf 11745353871)) (node (lf 532521) (lf 6346391615862070296604) (lf 532521) (lf 532521)) (node (lf 12544308438262509879364) (lf 9371909859828724056118) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105589) (lf 6125057697579801018376) (lf 2105589) (lf 2105589))) (node (node (lf 47830836387863) (lf 954862087988478004) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813353) (lf 810734797835272222) (lf 31339772813353) (lf 31339772813353)) (node (lf 794717) (lf 891797947766325260) (lf 794717) (lf 794717)) (node (lf 3359007) (lf 130851950936086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3482023) (lf 9076734924254977064998) (lf 1597587)) (node (lf 1400995) (lf 7822131135164449013776) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 12885426216) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 16510050422) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803498022609028) (lf 954852741401444376) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7315234853) (lf 810731499300388888) (lf 7315234853) (lf 7315234853)) (node (lf 15638012101) (lf 9371765740242601426990) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 1130531063107223622) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 548904) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 1008892084880736284) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 8265096218100487585864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563509310) (lf 8560181037701221892104) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782161559) (lf 1008906378532012067) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 7822203200455068467230) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 828747553117241358) (lf 1843423) (lf 1843423)) (node (lf 3424565) (lf 107763145932836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8560226107782356140102) (lf 13221568645)) (node (lf 30239724216359) (lf 7822194185559232315408) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 1144037459110920232) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 140748495478820) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 819740898585133084) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468971) (lf 6641611576436974796824) (lf 7449468971) (lf 7449468971)) (node (lf 16040845521) (lf 8265105211006091182126) (lf 16040845521) (lf 16040845521)) (node (lf 1103514964915290292) (lf 1130537660848177232) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 11543085091) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761433) (lf 10402988040) (lf 1761433) (lf 1761433)) (node (lf 3219847) (lf 135249460641806) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 13423370312) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 7379562407478526738462) (lf 1564827) (lf 1564827)) (node (lf 15101321425) (lf 1130504671472320532) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 114361557975096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 878301992559493136) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 100065222246416) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 7896026213243641315372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1130537658029604902) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 878300893987373086) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362461229) (lf 9371765728147973521432) (lf 4362461229) (lf 4362461229)) (node (lf 6510223377) (lf 123157382692916) (lf 6510223377) (lf 6510223377)) (node (lf 17114783927) (lf 7305577260705321746440) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525703317) (lf 11677319203) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 9371810766343270563868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 9002758786880050085908) (lf 3178765) (lf 3178765))) (node (node (lf 237595) (lf 1008922875703066708) (lf 237595) (lf 237595)) (node (lf 499765) (lf 8265105202209998159902) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 747682760361295894) (lf 1925349) (lf 1925349)) (node (lf 3195219) (lf 127557308317776) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 8707908128071660404772) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 6420169578360718196752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 819754091852234792) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 13288128539) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209030) (lf 810737553325326360) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154485291) (lf 7379400274593406222360) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 6715425586424339398702) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 1130517868833275972) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 107214061027368) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 7084261378811794538524) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 117660629778496) (lf 14295916693) (lf 14295916693)) (node (lf 2105577) (lf 7674593206973476683784) (lf 2105577) (lf 2105577))) (node (node (lf 47830836371463) (lf 1008905283517022260) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772715033) (lf 10603528222) (lf 31339772715033) (lf 31339772715033)) (node (lf 761885) (lf 1062934733606715404) (lf 761885) (lf 761885)) (node (lf 3522847) (lf 7674593214670058078230) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 810727101253877776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 1144019866924613672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 747687708499165220) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 1008889885857701912) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 10200875032) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 7896071250339426730030) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880275) (lf 1098987171132375110) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941237384) (lf 117658683621416) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025198314593337380) (lf 6715389547731715719196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650887) (lf 123159530176596) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099734106302) (lf 1153049057083326472) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100615985488007) (lf 1144014369366499382) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 6715425577628246376478) (lf 12953526425) (lf 12953526425)) (node (lf 17114587351) (lf 936833944174329870) (lf 17114587351) (lf 17114587351)) (node (lf 3178809) (lf 135250937036836) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 8707908152260916215888) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 6715398548333900709904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 95669054717996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 8264961099116549947444) (lf 14966907023) (lf 14966907023)) (node (lf 65428660084791) (lf 1130534363923857512) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46732801155093) (lf 954857689941966892) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1745097) (lf 1130494775062216712) (lf 1745097) (lf 1745097)) (node (lf 3318163) (lf 91269397528596) (lf 3318163) (lf 3318163))) (node (node (lf 1261038683667218452) (lf 14227767363) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056371) (lf 9371810767442782191646) (lf 2056371) (lf 2056371)) (node (lf 17248821469) (lf 936833944576983060) (lf 17248821469) (lf 17248821469)) (node (lf 3227973) (lf 135252279214136) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (node (lf 2751782921) (lf 105562780467216) (lf 2751782921) (lf 2751782921)) (node (lf 15503777927) (lf 7822284272944942678060) (lf 15503777927) (lf 15503777927)) (node (lf 892973) (lf 891813891691561016) (lf 892973) (lf 892973))) (node (node (lf 96216999387275) (lf 864777994370547742) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154452497) (lf 8265006119719660945432) (lf 3154452497) (lf 3154452497)) (node (lf 123159329702032) (lf 105565330604086) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310323383) (lf 7231799291609604079624) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626117) (lf 963865988708352046) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 116558702215196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 140747891343368) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 8560172037099036901396) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 1144030862041055299) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 810742494416699432) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 936833944711200790) (lf 1925351) (lf 1925351)) (node (lf 3424597) (lf 129757942218856) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 8560118003799113007142) (lf 1138823)) (node (lf 999903581552459918) (lf 7822122127965194256400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 954862082686615592) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 16846028880) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 819738699561877528) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 711652306692849688) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 8264952088618760306734) (lf 128107132035271) (lf 128107132035271)) (node (lf 909421) (lf 1071964473856475204) (lf 909421) (lf 909421))) (node (node (lf 1140957193) (lf 107214463729704) (lf 1140957193) (lf 1140957193)) (node (lf 16308936883) (lf 8264852999531353325596) (lf 16308936883) (lf 16308936883)) (node (lf 16443416725) (lf 8265096213702441074752) (lf 16443416725) (lf 16443416725)) (node (lf 1153056760913526968) (lf 7674674271766769500168) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 84023517546408279848181766) (lf 1144013269854871604) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953443865) (lf 1144001175226744862) (lf 35737953443865) (lf 35737953443865)) (node (lf 123160135106716) (lf 1130537656284774412) (lf 123160135106716) (lf 123160135106716)) (node (lf 3309861) (lf 8560226081394077073430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1153049060304551992) (lf 2483134469)) (node (lf 125906229502117) (lf 9664004112) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 1008916274136809512) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 891802896575283236) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559947) (lf 1144021517937393688) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763674276) (lf 6641602569237720039448) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1486246156182241290) (lf 9371846805035894243374) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7852679221) (lf 140750777180230) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013707411) (lf 123158389325864) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7822194192156302082076) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 139653010145376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 114358605185036) (lf 17249067233) (lf 17249067233))) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834534455200006170) (lf 7896017198347805163550) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17114587295) (lf 1130534357884059662) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 114360350015526) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 8781713142954398154832) (lf 1006706695)) (node (lf 100617059360903) (lf 7822203192758487072784) (lf 100617059360903) (lf 100617059360903)) (node (lf 954873085387358340) (lf 9371729710346070769708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282128667113555558440) (lf 1130517866820010022) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907479523466) (lf 89620801191966) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384938639) (lf 6715425574329711493144) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074081079438) (lf 8265006135112823734324) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13798732086116386258998) (lf 1130534364192292972) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 83418980840614172431630340) (lf 810743601377476654) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 7084369465202851627036) (lf 65424767508519) (lf 65424767508519)) (node (lf 1646745) (lf 1130511267736879112) (lf 1646745) (lf 1646745)) (node (lf 3514795) (lf 114359142055956) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 15033720928) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150015983770) (lf 8265042151815214858270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1130533258775068692) (lf 843877) (lf 843877)) (node (lf 3211591) (lf 127556503011396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 1144003925214478352) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 116557896908816) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 109962706092076) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906717868) (lf 1044936279022436408) (lf 15906717868) (lf 15906717868))) (node (node (lf 9731956871) (lf 13087522846) (lf 9731956871) (lf 9731956871)) (node (lf 385041) (lf 116558433779736) (lf 385041) (lf 385041)) (node (lf 14295916691) (lf 9371810780636921724982) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 91268592222216) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 1144009973803499566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 7896161312436369653788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 1130484879725854732) (lf 1728715) (lf 1728715)) (node (lf 3326231) (lf 1153055654958497812) (lf 3326231) (lf 3326231))) (node (node (lf 10478164998020038606868) (lf 1144031966183538774) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 954857684640038952) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 1071941933532561430) (lf 1990891) (lf 1990891)) (node (lf 3490135) (lf 17181802604) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 17181884534) (lf 90117)) (node (lf 990895282651873420) (lf 6641512492847125954576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 819750793317302312) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 11141341222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 22541666230281) (lf 711652308504789016) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 5829873772398985314328) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 139649520484396) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735143) (lf 1130537659237564472) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671480971) (lf 1008893184392585246) (lf 10671480971) (lf 10671480971)) (node (lf 532525) (lf 9371909843336049639448) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 127552476479496) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9371954881531346681884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1130494775330652172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 108861718052886) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3309929) (lf 7674737338654227218470) (lf 1335435)) (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 12214255656) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 15973179502) (lf 15906676933) (lf 15906676933))) (node (node (lf 900799099506311300) (lf 10939990040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020251149) (lf 7895918115857467949080) (lf 3020251149) (lf 3020251149)) (node (lf 14027399365) (lf 7822239238048180518958) (lf 14027399365) (lf 14027399365)) (node (lf 893033) (lf 936857584546742342) (lf 893033) (lf 893033))) (node (node (lf 114908697059469) (lf 109964249595944) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 864776894657396764) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 117661166649416) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914457788476) (lf 8560172030501967134728) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615985504407) (lf 954863187500105782) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 8264916051025648255006) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 16845488142) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 1153051257046138902) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 8560226106682844512324) (lf 9463472261)) (node (lf 1026919682161262724) (lf 6641602564839673528336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 1144030862041055272) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1071946881670430756) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 878296495806578716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 7895981166252251250712) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 7896161322331974303790) (lf 14966988999) (lf 14966988999)) (node (lf 16443662517) (lf 1071971070926241872) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843415) (lf 1130481580922486792) (lf 1843415) (lf 1843415)) (node (lf 3162371) (lf 114358739402766) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 1144021520621748288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 100066161770526) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 17181229094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 89619861667856) (lf 1153052362329145452) (lf 2617368583)) (node (lf 1035927981061849222) (lf 7822230214356251344912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504451858498) (lf 7084369473998944649260) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 878297595452440606) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176664227982) (lf 7084369463003828371480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 8265042163909842763828) (lf 6510223433) (lf 6510223433)) (node (lf 16577880247) (lf 78074452492296) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 900815593925050414) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 105563585773596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1044920334828765192) (lf 778323) (lf 778323)) (node (lf 3260681) (lf 9002749779680795328532) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 17046683715) (lf 12416393365) (lf 12416393365)) (node (lf 532541) (lf 7896161313535881281566) (lf 532541) (lf 532541)) (node (lf 942147) (lf 140754333892628) (lf 942147) (lf 942147)) (node (lf 3457353) (lf 134153707094086) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 8560118002699601379364) (lf 286739)) (node (lf 10551960965571011592206) (lf 9371630615761105649680) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 963865983540641832) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 13153894427) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760533807327459983364) (lf 107212584583192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046766601) (lf 6641530511643681980440) (lf 7046766601) (lf 7046766601)) (node (lf 12101424440460528091144) (lf 8265105209906579554348) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943791) (lf 1130512371275055172) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 94568939094056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 335889) (lf 6420178592157042720796) (lf 335889) (lf 335889)) (node (lf 12544200348022960848916) (lf 9371954895824997842998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007273) (lf 6789140484234552836104) (lf 2007273) (lf 2007273))) (node (node (lf 47832447000599) (lf 963869287243235380) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 819741997224230942) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 936833944040112140) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 134150485868566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 8707908129171172032550) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9371657637358869921808) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 954868679756480552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 16846340214) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 954846689523949592) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 819738698689347608) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 7379562416274619760686) (lf 13490495625) (lf 13490495625)) (node (lf 7986896979) (lf 1130533262130511942) (lf 7986896979) (lf 7986896979))) (node (node (lf 936828446616682632) (lf 1597480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1144000075715117084) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 8265105225299742343240) (lf 16577650899) (lf 16577650899)) (node (lf 1720444884026638398) (lf 1153030365385375752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985488019) (lf 1008906383028650038) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 7895990176750040891422) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114603743) (lf 882790748645785614) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 114360215797796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 9076734941847163109446) (lf 10000375941)) (node (lf 30239724199943) (lf 8264916043329066860560) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 828753601303609382) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 900827138327379996) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154436111) (lf 6715398552731947221016) (lf 3154436111) (lf 3154436111)) (node (lf 16040730767) (lf 9371954891426951331886) (lf 16040730767) (lf 16040730767)) (node (lf 2023543) (lf 140751448268880) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 11544059948) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 16845438984) (lf 15101239497) (lf 15101239497)) (node (lf 3227907) (lf 17181032462) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301641) (lf 1144024269602144328) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 105563719991326) (lf 2056383) (lf 2056383)) (node (lf 17248821471) (lf 882790749048438804) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 7822239221555506102288) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 8264961094718503436332) (lf 14430052551) (lf 14430052551)) (node (lf 1941613) (lf 140748629696550) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 819744752982736926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3154485265) (lf 105563317338136) (lf 3154485265) (lf 3154485265)) (node (lf 15101206729) (lf 139650057355316) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 7674512142180183867400) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 11677491246) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 9002839851673342902292) (lf 3244301) (lf 3244301))) (node (node (lf 253979) (lf 1008922871206674499) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 9371909846634584522782) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885)) (node (lf 3277139) (lf 134154378182736) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 8781695104366632828964) (lf 1204357)) (node (lf 855771350710796430) (lf 6641530507245635469328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 864790088797028392) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 13288824902) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869320014209028) (lf 810731500307120152) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 85772107743256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 1044942876092203076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140973577) (lf 98959536488483) (lf 1140973577) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 7379409283991684235292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832803989) (lf 123158187999296) (lf 14832803989) (lf 14832803989)) (node (lf 17248886969) (lf 8560036922513145774088) (lf 17248886969) (lf 17248886969))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 954849988058611742) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 1130533258238197772) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1153022669743390742) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 7674737348549831868472) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 819734300642836496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 13422362664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 828752501791981604) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 1008889885857480728) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 8265006131814288850990) (lf 15638012041) (lf 15638012041)) (node (lf 9224480056519836713138) (lf 1130537660177088582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358941221000) (lf 117660831105064) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025198314593337364) (lf 7084324429206577840156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 139652204838996) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099733975230) (lf 78074720927756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171532423) (lf 1144021519950659638) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 7084360459103108497438) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 1044920335231418382) (lf 14967038111) (lf 14967038111)) (node (lf 3211577) (lf 17181212708) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 8781695128555888640080) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 7084333429808762830864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 7822203208151649861676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 891803996086911014) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 954852741669879836) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 105565196386356) (lf 16040648847) (lf 16040648847)) (node (lf 69826975031351) (lf 1130537662458789992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004465157) (lf 963864884029186092) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 98966515908636) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 828747552714588168) (lf 1745049) (lf 1745049)) (node (lf 3326211) (lf 101165002326036) (lf 3326211) (lf 3326211))) (node (node (lf 1261038683667218440) (lf 14228676692) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1400987) (lf 109961766567966) (lf 1400987) (lf 1400987)) (node (lf 141302345474257) (lf 1130517865612050452) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260741) (lf 17181376568) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 963877532305375248) (lf 13355786375) (lf 13355786375)) (node (lf 7046766631) (lf 7822284257551779889168) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 7896071249239915102252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906717924) (lf 1130512370469748792) (lf 15906717924) (lf 15906717924))) (node (node (lf 9731956875) (lf 878307491057238046) (lf 9731956875) (lf 9731956875)) (node (lf 385065) (lf 9371810764144247308312) (lf 385065) (lf 385065)) (node (lf 1728595) (lf 7822284278442500816950) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 7674521149379438624776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 963865983540813870) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 117658213859356) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 140754333794312) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 7674737328758622568468) (lf 3277077) (lf 3277077))) (node (node (lf 1269899) (lf 1008923970718318659) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 864785690750451752) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1130517865746268182) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 135255500439656) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 8707691956389057855526) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9371648630159615164432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1008905279020367912) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 15570526312) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499205) (lf 878301993096364056) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 6420178589958019465240) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 9371756733043346669614) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944145) (lf 1130534361507938372) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361882121) (lf 100059182333987) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 9371657643955939688476) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 8560117987306438590472) (lf 2089211) (lf 2089211))) (node (node (lf 87421443301523) (lf 1144021519816441908) (lf 87421443301523) (lf 87421443301523)) (node (lf 11511056563710617616408) (lf 6420241643651337650206) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826911) (lf 140747891376140) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8707800033984021921814) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3309943) (lf 1153052358839484472) (lf 4630618117)) (node (lf 125906229436549) (lf 954842291477217296) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 14227767336) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1130512369127571492) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 711654507528044572) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062944631225090188) (lf 6715389545532692463640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 116559910174766) (lf 1663115) (lf 1663115)) (node (lf 7852564565) (lf 140754334302278) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 139648916504616) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 8264916049926136627228) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101255893) (lf 9371954912317672259668) (lf 15101255893) (lf 15101255893)) (node (lf 17249067201) (lf 127552744914956) (lf 17249067201) (lf 17249067201))) (node (node (lf 7895918115861830975622) (lf 12885450816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 8264952079822667284510) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1130538755930636302) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1153051260938453072) (lf 1543577607)) (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 98967589650476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 1044926383417786406) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907278172292) (lf 107212987236382) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 7084360455804573614104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978771065159822) (lf 9371810779537410097204) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13798700558169410289718) (lf 1130537662727225452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86321931657363) (lf 878300895061114926) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 100066027552796) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008923978503880856) (lf 891797947497889800) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 15033172035) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1071941933398343700) (lf 827459) (lf 827459)) (node (lf 3227975) (lf 135253084520516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 1144021517400522768) (lf 11208417415) (lf 11208417415)) (node (lf 3825541157) (lf 117657408552976) (lf 3825541157) (lf 3825541157)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233580) (lf 1130531062167699512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96217938927759) (lf 954852741804097566) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362444841) (lf 117657945423896) (lf 4362444841) (lf 4362444841)) (node (lf 16309215443) (lf 109963377180726) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 101164197019656) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822230220957885309074) (lf 1144021519413788718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 698140415009931276) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 90170020102166) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020038606860) (lf 1144037459110920259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 963864884028997672) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 1107970730551590934) (lf 1925315) (lf 1925315)) (node (lf 3359067) (lf 135255903092846) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 6789149506826970382372) (lf 548869)) (node (lf 8117414155484147122316) (lf 6715299469142098378768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 864786790262095912) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 16845684774) (lf 1876069) (lf 1876069))) (node (node (lf 40133852274697) (lf 878288798956634136) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 702645107438092312) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 7896161321232462676012) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 140749837656120) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938911367) (lf 1144003926154002462) (lf 96217938911367) (lf 96217938911367)) (node (lf 368657) (lf 9371954879332323426328) (lf 368657) (lf 368657)) (node (lf 64327135158293) (lf 139650191573046) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023609) (lf 135249057988616) (lf 2023609) (lf 2023609))) (node (node (lf 17044108140563) (lf 12080930868) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 774706000279437342) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 828747552983023628) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 114359276273686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3342697) (lf 8560226090190170095654) (lf 1597579)) (node (lf 1351843) (lf 7379409277394614468624) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 1008906378532012072) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 16846274670) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 10201096216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403964941) (lf 8264852997332330070040) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 7896026214343152943150) (lf 128107132035269) (lf 128107132035269)) (node (lf 893009) (lf 1130517868967493702) (lf 893009) (lf 893009))) (node (node (lf 114908697059465) (lf 327715) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 10469310492) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672326) (lf 123158724870216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089087) (lf 1153029265873731592) (lf 2089087) (lf 2089087))) (node (node (lf 118208171548823) (lf 954863182198366262) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 7084333437505344225310) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 91270471270436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 1153035866970128452) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 7084324422609508073488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1008923970718318632) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1130537657895387172) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652990688889487364) (lf 878297595318222876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 8264916047727113371672) (lf 3154468903) (lf 3154468903)) (node (lf 16040730823) (lf 8265096203806836424750) (lf 16040730823) (lf 16040730823)) (node (lf 16443547829) (lf 1130534362313244752) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 819749701120606252) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 95667980976156) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 1130484879457419272) (lf 15101255833) (lf 15101255833)) (node (lf 3187075) (lf 127552879132686) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 13422362659) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 1130493676355878932) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408193) (lf 107764488110136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 107212047712272) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 9371756716550672252944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 100067101294636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 810737553727979550) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 116560312827956) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 81372987424776) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657349) (lf 900815587818102830) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 1130531058946473992) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293449) (lf 6789149498030877360148) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 17047249022) (lf 12416393353) (lf 12416393353)) (node (lf 4094074925) (lf 8265096195010743402526) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 10403102742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244363) (lf 135253218738246) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 5829873768000938803216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 1008901980485435432) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 13154607172) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605864921497911300) (lf 774708756306296856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 6715317487938654404632) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077006856) (lf 9371909854331165917228) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718439) (lf 936856480001851419) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 107213926793256) (lf 1187857) (lf 1187857)) (node (lf 532497) (lf 6641539521041959993372) (lf 532497) (lf 532497)) (node (lf 12544308438262509879316) (lf 109964048269376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443580601) (lf 8560027915313891016712) (lf 16443580601) (lf 16443580601))) (node (node (lf 30238650327059) (lf 963877534721294388) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 864777994169024542) (lf 35737953558569) (lf 35737953558569)) (node (lf 761941) (lf 1044920335097200652) (lf 761941) (lf 761941)) (node (lf 3440927) (lf 135249997512726) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1153051258119880742) (lf 1089541)) (node (lf 1351717) (lf 774698303698042896) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 963875879145439272) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 2097307) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 963853888912908312) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 864774695634141208) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 105564793733166) (lf 15638077641) (lf 15638077641)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547))) (node (node (lf 936828446616682632) (lf 116559171977256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 9371954905720602493000) (lf 14430134423) (lf 14430134423)) (node (lf 14093884494345342271550) (lf 8560226073697495678984) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118208171532435) (lf 1008906378532118582) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 8264925058224903012382) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 891797947900542990) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 127554355527716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 1153035867104346182) (lf 11074117765)) (node (lf 56628540203047) (lf 9371720687753653223440) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 6715398563727063498796) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 1130504672680280102) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720901) (lf 10940022812) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 7084333434206809341976) (lf 7449468967) (lf 7449468967)) (node (lf 13624729743) (lf 7084369478396991160372) (lf 13624729743) (lf 13624729743)) (node (lf 69826975260759) (lf 1130533264412213352) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 9371729701549977747484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843413) (lf 738675560167014408) (lf 1843413) (lf 1843413)) (node (lf 3260675) (lf 82473304375316) (lf 3260675) (lf 3260675))) (node (node (lf 31337759285257) (lf 14227767331) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 141302345490641) (lf 891797948303196180) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178821) (lf 129754720993336) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 9371765723749927010320) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 9371765739143089799212) (lf 13490512007) (lf 13490512007)) (node (lf 893035) (lf 882806692436803640) (lf 893035) (lf 893035))) (node (node (lf 9961448974183116652550) (lf 819741998096760862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385069) (lf 7822284261949826400280) (lf 385069) (lf 385069)) (node (lf 14027399313) (lf 8265105214304626065460) (lf 14027399313) (lf 14027399313)) (node (lf 16577650871) (lf 8559955857719852957704) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235077) (lf 13087653934) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 7822320292945868685340) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383))) (node (node (lf 1286299) (lf 1008922877850550356) (lf 1286299) (lf 1286299)) (node (lf 499757) (lf 9371954882630858309662) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163)) (node (lf 3375445) (lf 135253889826896) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1153051257985663012) (lf 1335429)) (node (lf 999886538786652302) (lf 7084252365015470014480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 900818886352863272) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 16845946950) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 878300893584719896) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468587) (lf 8264843990133075312664) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 98967723868206) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 1130531062973005892) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361898505) (lf 98966985670696) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 86871887822876) (lf 12282405043) (lf 12282405043)) (node (lf 16443416773) (lf 139650862661696) (lf 16443416773) (lf 16443416773)) (node (lf 2105529) (lf 1153012773199069192) (lf 2105529) (lf 2105529))) (node (node (lf 84023517546408279848181778) (lf 1008913530995081268) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737953542169) (lf 963857187447570462) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1071941932861472780) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 7674728322658879438870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3162487) (lf 8560226100085774745656) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 864770297587630096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 954873077803057192) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 1130504672546062372) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 1144003925751349272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1143997876691861528) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 109962840309806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007157) (lf 1107994367903711259) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 123151745089571) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 7379472334386467536924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099197104318) (lf 82472767504396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782210711) (lf 900827140743299136) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 7379508364282998194206) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 1130531059349127182) (lf 2089183) (lf 2089183)) (node (lf 3277113) (lf 101166210285606) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 9076843033735778336848) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 7379481334988652527632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 7895990184446622285868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 963856087936163868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 8264925054926368129048) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065159878) (lf 7822284277342989189172) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 65427854778423) (lf 1130538761970434152) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 46731190509573) (lf 1008900885470511148) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796951) (lf 8264952078723155656732) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843401) (lf 1130504670667014152) (lf 1843401) (lf 1843401)) (node (lf 3416479) (lf 107762072190996) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 14362632278) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 7822320294045380313118) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 1044920335634071572) (lf 17248821457) (lf 17248821457)) (node (lf 3293509) (lf 108864805060676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 1008885487811190800) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 9371810759746200797200) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 8265006130714777223212) (lf 1646665) (lf 1646665)) (node (lf 130307833233580) (lf 936849887965347896) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461201) (lf 109961363914776) (lf 4362461201) (lf 4362461201)) (node (lf 5839167571) (lf 7896071254737473241142) (lf 5839167571) (lf 5839167571)) (node (lf 9372058511608756486326) (lf 8559964864919107715080) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136348821) (lf 963877534318641198) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 123155772080156) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 698136016963354636) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 8560226080294565445652) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 1008923977362178134) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 900814488306286632) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 1044920335768289302) (lf 1892547) (lf 1892547)) (node (lf 3408215) (lf 17181769832) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 9002839861568947552294) (lf 1335431)) (node (lf 303139) (lf 6420178585559972954128) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1144013269854748712) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 16846225512) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 864774695835664408) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 6641539518842936737816) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 7084369475098456277038) (lf 15638012103) (lf 15638012103)) (node (lf 909417) (lf 1098986071620747332) (lf 909417) (lf 909417))) (node (node (lf 5435957261) (lf 100066497314856) (lf 5435957261) (lf 5435957261)) (node (lf 16308953267) (lf 783712100156768284) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 8265105220901695832128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 1153022668803866632) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834835) (lf 864791188510081078) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511025036863824265240) (lf 7379472335485979164702) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338135) (lf 140754333827084) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 8781587010278994346006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3342711) (lf 7674737355146901635140) (lf 2483200005)) (node (lf 810742502000967812) (lf 1008885487810969616) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 14362001448) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1044925283906158628) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559941) (lf 878288799225069596) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 7084324427007554584600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027415751) (lf 117659421818926) (lf 14027415751) (lf 14027415751)) (node (lf 7852564533) (lf 1044949473161969744) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 139651063988264) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9371720694350722990108) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150857) (lf 9371954913417183887446) (lf 14430150857) (lf 14430150857)) (node (lf 141304358772929) (lf 135249326424076) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7896026205551489900690) (lf 13087801408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 9371756724247253647390) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 9932333076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506491) (lf 129753513033766) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 734170311808974864) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 819750800901554310) (lf 9371729694952907980816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 7822230229749414133804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 1130531060959739942) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774704907479523460) (lf 774708756708950046) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 7379508360984463310872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065127054) (lf 109963242962996) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13798732086115580952630) (lf 140754334613612) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 7822239228152575868956) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 1130512367248523272) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 15033983072) (lf 12416393367) (lf 12416393367)) (node (lf 4362575925) (lf 117658348077086) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 1130534358286712852) (lf 942183) (lf 942183)) (node (lf 3260743) (lf 17181474884) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 734172511369134104) (lf 13355901063) (lf 13355901063)) (node (lf 2751766537) (lf 123154966773776) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874311) (lf 116559775957036) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906668716) (lf 1130533261190987832) (lf 15906668716) (lf 15906668716))) (node (node (lf 10671497359) (lf 954849988058832926) (lf 10671497359) (lf 10671497359)) (node (lf 3020234769) (lf 123155503644696) (lf 3020234769) (lf 3020234769)) (node (lf 14430134419) (lf 7896107283534492270646) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 107761266884616) (lf 2105591) (lf 2105591))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 9371900838335818137628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 10403020812) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 91269531746326) (lf 3424537) (lf 3424537))) (node (node (lf 846763051944411276) (lf 5829855753602429288464) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 1008900880973791272) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925283) (lf 11006148635) (lf 1925283) (lf 1925283)) (node (lf 3391835) (lf 17181818990) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 8560036937906308562980) (lf 155655)) (node (lf 1302559) (lf 7084234350616960499728) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 900815587817930792) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 12349300792) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926016521) (lf 89620398538776) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541129) (lf 6346382606463792283672) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 8265096202707324796972) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 891820483057057819) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 1144001175226966046) (lf 10671480967) (lf 10671480967)) (node (lf 4362412049) (lf 711654505716105244) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 8265105215404137693238) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 17180983304) (lf 17248985321) (lf 17248985321))) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 783713199668396062) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 882790748511567884) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 127553416003606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3285391) (lf 9002947947960004640806) (lf 1335443)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 900825483422728232) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 16846323828) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803498022609030) (lf 13087473688) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020201997) (lf 9371657641756916432920) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 8264961095818015064110) (lf 114912455598217) (lf 114912455598217)) (node (lf 860241) (lf 1044943975603830854) (lf 860241) (lf 860241))) (node (node (lf 114908697043081) (lf 1335336) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 954848888546983964) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 139651399532616) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1720444884563640414) (lf 7674737322161552801800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834823) (lf 963877534855512118) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 95668115193886) (lf 12953526455) (lf 12953526455)) (node (lf 8523603999) (lf 747682759824424974) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 101166076067876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 1153049061109858372) (lf 11074084997)) (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1144031961552699432) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1130538757407031332) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154468879) (lf 9371720692151699734552) (lf 3154468879) (lf 3154468879)) (node (lf 14027382927) (lf 9371900848231422787630) (lf 14027382927) (lf 14027382927)) (node (lf 16443416757) (lf 1098992668690514000) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465171) (lf 864785697394393132) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 7822203199355556839452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761481) (lf 1130485978969063432) (lf 1761481) (lf 1761481)) (node (lf 3195139) (lf 130851414065166) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 13422362691) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 193520556802128) (lf 747682760227078164) (lf 193520556802128) (lf 193520556802128)) (node (lf 3506497) (lf 108863999754296) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 819744752043212816) (lf 2617434119) (lf 2617434119)) (node (lf 2751782949) (lf 7084369458605781860368) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1098969578946330662) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 810734798842003486) (lf 25840603750411) (lf 25840603750411)) (node (lf 3154485289) (lf 8264961083723387158552) (lf 3154485289) (lf 3154485289)) (node (lf 5436416017) (lf 117659824472116) (lf 5436416017) (lf 5436416017)) (node (lf 17114783959) (lf 7231790284410349322248) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339658901) (lf 900827139535339566) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 7896071240443822080028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 7674593213570546450452) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 963886879429279828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 9371900839435329765406) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581)) (node (lf 3342667) (lf 17181491270) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1153022670682914852) (lf 1106053)) (node (lf 10551960982613777399822) (lf 6346382602065745772560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 1144009971319816232) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 16845930564) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 878297595049787416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 7084252369413516525592) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9371954890327439704108) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 936856485035114564) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 95668450738216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 6715326497336932417564) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 116561118134336) (lf 14295916741) (lf 14295916741)) (node (lf 2007225) (lf 6789149491433807593480) (lf 2007225) (lf 2007225))) (node (node (lf 47830836371475) (lf 1008905279020367907) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558553) (lf 900806791724859422) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 1130531059214909452) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 17181098006) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3228021) (lf 7674728341350577111096) (lf 872488965)) (node (lf 29140078370853) (lf 783705503087001616) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 1008911876090232872) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 2097403) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 963877532842246168) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 900803493189976088) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399305) (lf 7822284274044454305838) (lf 14027399305) (lf 14027399305)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358941237388) (lf 116561319460904) (lf 114358941237388) (lf 114358941237388)) (node (lf 93089501971846011145191444) (lf 6641602571436743295004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967038103) (lf 117661971955796) (lf 14967038103) (lf 14967038103)) (node (lf 9445881521099734106334) (lf 1153035862943596552) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145171) (lf 1144014371850010678) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 9371729702649489375262) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 1130512367651176462) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 129753378816036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 1153049061244076102) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 6641611572038928285712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953868501719538221060) (lf 7084333445201925619756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781959) (lf 882796796832153638) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468943) (lf 95667712540696) (lf 7449468943) (lf 7449468943)) (node (lf 16040681615) (lf 100067638165556) (lf 16040681615) (lf 16040681615)) (node (lf 69826975260727) (lf 1071984265065775208) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239449) (lf 747682759421771784) (lf 15101239449) (lf 15101239449)) (node (lf 3293443) (lf 90169885884436) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 15101305041) (lf 1130512368053829652) (lf 15101305041) (lf 15101305041)) (node (lf 3195205) (lf 130854232637496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (node (lf 3825541159) (lf 7379562399781945344016) (lf 3825541159) (lf 3825541159)) (node (lf 14430036103) (lf 105564659515436) (lf 14430036103) (lf 14430036103)) (node (lf 893029) (lf 1130511270958104632) (lf 893029) (lf 893029))) (node (node (lf 87420906365067) (lf 878301993499017246) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362461225) (lf 7896071238244798824472) (lf 4362461225) (lf 4362461225)) (node (lf 15101206673) (lf 9371954894725486215220) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421687) (lf 82472499068936) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136316053) (lf 954858789453594670) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 8265042150715703230492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1130538755527983112) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 1144030864524427348) (lf 1302683) (lf 1302683)) (node (lf 499741) (lf 783720896249823272) (lf 499741) (lf 499741)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3391829) (lf 17181573200) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 7674674288259443916838) (lf 1597573)) (node (lf 999903581552459926) (lf 85771570872336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 12080021544) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 13959913552) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 819744752580083736) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 9371648634557661675544) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 7896017207143898185774) (lf 14027399367) (lf 14027399367)) (node (lf 7449976913) (lf 1130533261996294212) (lf 7449976913) (lf 7449976913))) (node (node (lf 5435957263) (lf 98960543219752) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 7895918118056491204636) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 7896161332227578953792) (lf 14295802005) (lf 14295802005)) (node (lf 1908921) (lf 7231952413996934955016) (lf 1908921) (lf 1908921))) (node (node (lf 84023517546404981246148614) (lf 1144013272338382900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 1008893184392364062) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832803997) (lf 1098963530625744908) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 8560172038198548529174) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3211639) (lf 8707908139066776682552) (lf 1409392645)) (node (lf 99517413499013) (lf 900799095143464976) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 963880277192015912) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 1143997876692082712) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 6420241640352802766872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 8265042160611307880494) (lf 1663051) (lf 1663051)) (node (lf 7852679253) (lf 1130538759688732742) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 123156241842216) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 94568469331996) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 139652339056726) (lf 135804116066455) (lf 135804116066455)) (node (lf 9408965512754617893054) (lf 107761535320076) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118209782145159) (lf 12885426211) (lf 118209782145159) (lf 118209782145159)) (node (lf 516123) (lf 98966650126366) (lf 516123) (lf 516123)) (node (lf 1826975) (lf 1071941932995690510) (lf 1826975) (lf 1826975)) (node (lf 3326265) (lf 107763280150566) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1153049061915164752) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 95667175669776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276696404162) (lf 8264925065921484406828) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047028777) (lf 936839992360697894) (lf 7047028777) (lf 7047028777))) (node (node (lf 774698310208405636) (lf 1144021518205829148) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458746023) (lf 9371729699350954491928) (lf 131404458746023) (lf 131404458746023)) (node (lf 999913480043151502) (lf 7896071253637961613364) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13798732086116386390102) (lf 140754334580840) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46732801187861) (lf 1144008874291871788) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 9371756723147742019612) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843353) (lf 882790748243132424) (lf 1843353) (lf 1843353)) (node (lf 3449251) (lf 108861583835156) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 14362001475) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 7896107270340352737310) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 114362363281476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 109960827043856) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 9371810775139363586092) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1130517868027969592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96216999387271) (lf 10603749406) (lf 96216999387271) (lf 96216999387271)) (node (lf 532527) (lf 7822320290746845429784) (lf 532527) (lf 532527)) (node (lf 102158438002440724053245970) (lf 8265006136212335362102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249001717) (lf 90169080578056) (lf 17249001717) (lf 17249001717))) (node (node (lf 6641530511650192507012) (lf 1008901984982138926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 139648446742556) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 698139315498287116) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 9003056024455457079316) (lf 3277079) (lf 3277079))) (node (node (lf 10478164980977407000588) (lf 1144031964036055126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 11543085096) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515)) (node (lf 3424599) (lf 135255768875116) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1153022670817132582) (lf 1597575)) (node (lf 319523) (lf 6641539514444890226704) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 864791188308672552) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 15838961772) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 878307490654584856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 7084261376612771282968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 7379517380278345973806) (lf 13490512009) (lf 13490512009)) (node (lf 909393) (lf 1107993268392067099) (lf 909393) (lf 909393))) (node (node (lf 5435957257) (lf 107214597963816) (lf 5435957257) (lf 5435957257)) (node (lf 8929043885775664726162) (lf 810733698323644444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 9371909865326282195008) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879251) (lf 878307492667850806) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 94568603549726) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 698140415144149006) (lf 8523620447) (lf 8523620447)) (node (lf 3326247) (lf 1153035863883120662) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 8560181070686570725444) (lf 4630683653)) (node (lf 1026919682631049378) (lf 1143993478645350416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 15033172008) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1062939682415673380) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 107212853018652) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 94568200896536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730827) (lf 123156980039726) (lf 16040730827) (lf 16040730827)) (node (lf 7852433461) (lf 1130531063778312272) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 6641611578635998052380) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761493) (lf 698134917183275016) (lf 1761493) (lf 1761493)) (node (lf 17248821441) (lf 17181016076) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026202252887867526) (lf 963875879145463872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 7084369466302363254814) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 10403086356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522875) (lf 130853024677926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 684626312694005776) (lf 1153051262549065832) (lf 4764803079)) (node (lf 1035927981531652258) (lf 7084360451406527102992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276495052932) (lf 8264952087519248678956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 1062940781927301158) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 98966247473176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770662473870) (lf 7822320306140008218676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114783987) (lf 1099009161364930670) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235091) (lf 878301994572759086) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 936833943771676680) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 135249863294996) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 17046683683) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 123155906297886) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 1098963531162615828) (lf 843843) (lf 843843)) (node (lf 3293511) (lf 114362497499206) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 702645109250031640) (lf 13356032135) (lf 13356032135)) (node (lf 7046766629) (lf 139647641436176) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453641) (lf 117659287601196) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 1071957876786708536) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 963857187447791646) (lf 11745239183) (lf 11745239183)) (node (lf 368681) (lf 139648178307096) (lf 368681) (lf 368681)) (node (lf 16309182611) (lf 116560447045686) (lf 16309182611) (lf 16309182611)) (node (lf 17249001657) (lf 108860778528776) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822230220957683957892) (lf 878301994975412276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 738675560435449868) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 101165136543766) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 684626310882066448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 1144008871808172072) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 11007123492) (lf 1990851) (lf 1990851)) (node (lf 3440987) (lf 135256305746036) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p27150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a630e84a8a33b16ac2eb519b81fe029a254c51709511ee642987b9077145e610f827122f146663e08778a32f1864858519583c201140505193844e43028c8c6ed06fd463e02280a488bb110c22e518d88ca462e07687710fb546262cb81fea30f0efc16d477590821dd212ac35704a90cf6221804f08b50cde19e833707b143be3228445093a43ba8c2c4450c32013c249845aa30718e4232518180be11928bfc5d9226145f6249865c906b210c40a85e48fab089c13145358a6a1f52049c6db105602464208834800302440008092a1cb10ec01a845283af075c87244a9888612a289ac63f22611f3e3c0878a8dbb0a741ec46d9a26a1f3a2eec6dd0bba1b62254c053095145ee10f863f04a912a6254845ca2f30b2c1295177884e16e410b477786ae0cac3cd8776a2eb145c0bc51738bf21a4a297c52f0a5a160a8b8c6592236207a892c2cd04a5448e222849522450d4621d806908f2148c8b88351032d420e313851522491f76221908286a30d443ee51718c7a148c233476590061d928b7c1db22db01bc05243818c9e01cc239437f86fe0f141c04777843e1dda8b5c41b21451dc641c8770a2d317fc2f990eea2cf004c00781b8a2cb003c0dd47778c6a019c12a4351904e1dda1a6c351077a0d32860c07f2181432e2d485d68383109486541bd8382006c0de5163a2c645947d682811f954596142828d1f4d458e7818efb05063bda800d0011f660cb47b0467d844a013411e4679872e0e241c98ae28bd319f42f48678a2c318cc32c4103820600aa8afc41d06f1457609b81baa2b715d426b48258f8220928acc62321610ab63198635204508c610e8039055a08c28abc17506954556058810a908f0ee44238844a2a7105c88551518ace15ac26a47bf90b60ee43e587bea29f0d9442b87af907e1eba10cc4230431080e0f68202a29b02c406a514b83e607b406a482d908620b28a4c229052e00aa898c05f22611f5e20b842e8e8b1d743a287d708c9451e31f8465887a1192418c8271061451618a83d8a207076c881514387820f4c15b514180a605e289fc2270c9a180a89ed0810eb944ee09f852d0a0144e6326807104c144de04687958f2a44d6421875ea267420440f5131887a119404687d710821d72897c48908fa3572896ce83064e3782895c06d09ad44a6284884b0fe320fc3f851278d22042c26b5125888612ac891c04908b9211e42987b88eab211c3aa9121900e170288fc3e10855114621d8450a23b1e4c88dc8410fad446688c8fbb04ce3eb288cc27f04e63e92610c3591841445e10e8230a22b01bc050511380da01cc26b46ad8e3a1ab279cc43b0c12120c22846ad8d5a160a3d8c21f00ce0d5c129879b873a1e6c42087b09e673ccc08e81111e853cce79981171e7103762dc84270e69036606c801101b9421620f9084a2231c6c2d886f30e65443e0f5840b030e0832886c80d101e1f1a10bc1ef042d441e2d59106a2170a5417051098b0e16f2883c71b0e7a441620d8734887316940f58189041610de29481818eae1e320bdc17b00260602054c439077610da053c0a9001e029a881c06f014d1d2602984588e8f00343a48746a203170c87fc72b21fb2144402477d907e1df287dc4250e6d43e630e8456a1ef187c32e50f58c1608c2879c22704c143b611390ec8f1311143c450f1844e194c13050ef8a6611ca876c36f04c543ae113864704c143a618a837aa1cf014c0be47b3a1b61eca872c137037d1cde38d87368f6b209c3da425d844e097222fc44308bd438e221822500aa00aa3a8c62308ad14d63a88832898712f426185350b0543866dc8db70b05437e315805508b5437640187d4a1b7210c3ca47f9870e2aa23c4c533092e11ca05ac1f301691abe3fc878886770cec31486af0d911e4626384c505c11d6e3c885c30eb62042867d0cf0f11436633f82e0a1af20142e142658e36099432686510e6d43563288262a1a7089c13250d1826e06e2834c59520d1433e429880482db05cc0b1802a82bf057c0b6802a8403165c10050cda176170a10cc5b703de042410c50cb8e3616d43488734a193089c3298264a18f0fd421a50c58fa21dae41c876aa17307b485c47d382b21f4c3b9c8270ee5430e42187cea183194c13150bf900a1fce42987f2a17b1e0440350bba0f6201a3fcc85310891fde40787f88eaf1d5c3fb50b987ea080a85bc7d510061e6285ac3f321391cc638d8730a1671f3c421882094ab0c3417b8a54a163198c33a50af8f5220fc42550ad852a0b72855c759109942a605b866b2139424e1f59092a14f214442250a587e610ba851c3ab20dd42861c183cd05c9427e114822b07b1427614a82bca137422c21550998f8a1e0642487808f431d143d08292a12f111c2248582a12b13d429450938b2219c43915091862a423e14a83f707b142360f4859103f1422e83d87c4a1130fe40b39066a10f1644390508583de068c10b50838c4e1172840c8410f351f263ad87c890271d1440985e4a0ff04dc015507d83de086283dc849108d41e63e1907790a61e2283ac8590f1f203c3c7485190a62142839c0b7057941c61de837aa0df0fc4217506d87ee0ae2835c85110a61f0a834c3fb04051d663ac8784840307b40b48200a0cf07b4100506583d2162c1f081f88b8f07ac2d08405041917162e3855d0b89) (q (ReplayFast.packedGroup 6 0x187c91ec047048146d625091b48f67485419487b2a47701640898088a40b07349028795000141fe03a907e84a718fc129431f8072046489b413982720c7a91cc033023244dc910523782320002229c50708a5144e03b8512a46b18d432c52338156093c918c0eb245f06343a3517d809a090230ec61d22f91176315845c8c2b09f430a832d01121e54119521780a2485a916c5b320f948ae09880d8a45318ac02a91f4868b014431483450485489e3fa8524a44b013c22c5223822644c2910c60b0071487e315805508bd487601791308cd319a414f521b8b0604ec280410f805e0164087445d80aa117290cc48f0679449628b87488a37014c28d44d1806a44c2266c4cd09a118ee31d9124a42f187c19f8242a42b0ca430a8232a4270c9c60a52118c2e1142907c639005e046c898520d862a0df23d9c7b30739482e89e82528927124c22d52098e861da406252078656072456c511583b6445201cc039054e445a902c03f064e08ca901c629048547de020847923ee08ca8e8d1d10145480618a841d06f947fe2f38240a3fb0fdc84e419f833e05028fdc2730596301a8fcc61f048147de86d882122c147d63ea90f304860b5c12051f38c56090a8f8c3f3085e47be1e382bc8e971dac3a551ed896219728f5c62b048147a6023823ca3cf16dc10b51e58c6a09e412951e38c7e01ac1668826a34318248d08cfca3c3159c26a42c1826e0b048ae451385b2206a288c5130a21477e1d2842ea3bb105421851db8b8247663d28806a31701948c182cf2315439e09b90e6a3af2154395429d853a180a8eac5770b02135a8e9c619220147462ac809ea39f17c433951cd883210d2862c60f015600ec15580c5218a11428e5c42107b147263c0906484ab0efc101406780ce09528e3c5bb0e8145c631984650c1245c28e2c5b920f9470e30486589e73181c32c4cfd80763ce2229c61308a52f5e5e08bd7030e33f25e0c18b03122f02006c7b500191f763ee80eca38315cc2eb51bf87ea419a8dec419042546ee20f8212a3730c5c0a051b78086028a40ec81d201609cc80247dd8ee21d2a28dc51b0fb946d60398802a36716e410d4e3b9c7238ec2c150a1883a42828d8c5b70429468e30c865c80c7018c165863504a545e63258472a0271a9c34f9012a0e341c4218484180ca2102413c827228d43d6311845a90a704dc40b48498ae215e426b4843818e00aa420d1470c7e0b2c413483f90aa41ec84948398b5a41f2414c59503fd209e3f0879f04a52076144826f200d206e32690f2903316dc213907c8ee71dcc0064817837606fc20f880f8b6e41f2406c65308e5200e32284729003162c2e04265844e09923ffc05923451ff6320865c8ff701748bc47cb843a43d20fcc1e903f108260f58208841f07ac1074235843a08d2119c21d046507ee0f481fa83ef07a40fb444f8876113a22ac43b08a908460f58210841b07ac106420b83d6082a12bc21f04ad093e10f824e88cf10f42334253843e094a128c21f04a111a621e84688f0f1f2c3c347bb901e1eea3e0c80f10191d4e3e087528f6f1f043db47678f821d9a3a7c8030e9d1f7e40187de8fc720a43f147a9907e1ea23d2c8490f490ee642483b88fcb214c3f247ab90a61eaa3d1c8270f451d3641c874c89ef210c27b474390821d0a2f2c81d0bc91fae40d85e48fd320642f247e7902e17922b2c7ff0ac91f963fd85648f7720042b247a58ffa159227bc7e909ed1e8e3f584f689731f9c25c474d8fca12e21dcc7bb07710c4e3d2831285271e8c149400d8e9a00323a5c74b00191d0e3a1800c8e9f1d3c00647538ea600328d7c5f90ce946260f69188a30701948c1516980fa45a28bdc06b22f508c63088230a277112489d514780d6451a3a4c4430e9146b620b90a4a20b1c6c882475188861d4287cc44321f143b603d90ec8f1301f43c451398c8e43da834c1ed20d105060f881408d671c74359429f84520a7a397c71b0e5d1cce38d87328e6b1c6c39a425f844e097a0fec1ed03f907fe0f681fe840b07b41024245844a0912121c225048508fe112823e84830894120445988861162239c44508e50c7e115831e8a031124280423d844a08f210ac1ef0429086e0f7821a842707bc109508787de421a22dc44308b5115e221845686ef01ec1bb50ef8b6a43ba29bc64f0a6d4446210911081bb1c6c06e50c980fe432286fc44321bd098601585f504c1118e319843d22e2118a848c19b00550b06077802a85770aec1df82c0893f15ac26d4381893e111429883808f7b159c2b584d68f0b188c19e42d7883a4242169c7850772203c3de426380e2089c89c864d05a60b5c131479f8f821e7a12ac27704a9098e131836b86d60f62255c049095645ba87dc5b121f51dde13b8776a1ab01c40524377844e0ddc86a51ab8dfa02a21a8c35b06a146a62bc853886e3089c1b8865104bd469e40387ef90921fba229c43b08a5095610f863504a9043e087808ca34b18cc23250c1844e4302892c21f224943061b790c0a34718d48bc51a1a1664582880c6630ce520964128766a1df1a4487d481580fa43ba288c5110b05134626885828a6f111403e853708e51de620384dd8b3e4402005c6370cbe1b6c41b883d10861f0440a87790bca002c0cb44d989b215cc26e519f8c26141c360476d90821db28c7c1e1231d) (ReplayFast.packedGroup 6 0x364630c84ad0cb934fe2c085770c82191426a4c118be219ea3cbc6470cb90c9e1938359182107760f883c9079e07bc0dd81c303ba0dea308c28b261100e601c8e1e845b047452340c381560444062403987820f4c15e8e5f260600e46a480c3009238340248045008e0aac11686110d4a3742308c3c1079e12bc2628c791b9a11e46ea870b069e399a116c145095e131463c822d0463384c23c8e1a828b08b40248047008a05140f68b3717ee4c042898231157e05340a78c5b0d8e31f2118c0991e66291a116c049008e0114385814583da2cdc1e0856f079e15f41a7851d18b6055c63e40c39a7e012402380451b221a8c6c680c30e0e366a061cd771afe361c1e0856f079e15f46cb834f0a3a4c7201cc0391af9022608f84cb1b1500e69818e5f007208b430880890d46132c6d9408980be10f408c82ab005a02ac3518ddf1d2601540298e3d1baa087413e82310f261e5c3cc87430ed61d9406181450111377e08c847b2189184626286a31d4d08fe24484d31d4d08b608c82ab01020f041e982bd0266291a01cc2ab2606397c01683c107a60af41e7823f045a184413e870b0072377c02f831f08f611fc7478ec700a60d3c6e8832d18b5377e08c82ab01020f041e982bd148e04b42698e6c807308fc13e861100721e643b293031cbe00b42628ddf063e043c02f84cb1b59377e1e0870b04fa184401c87990eca0464155802d07a60af4736805f08f602247428e9d00a6377c38b81cd1d013a1638b83c1045a0f3c1a48e850652316a742c7111d0939b63888eb89ccf15bc0f6857d0a3a316c59b8c7d0d7e055c6ef4dc78db2023211fce6d055602041e083d3057a08fc9838bf6847f0aac72f83c107a60af40f8856f0afa07cc87180510c3e44e4925823f0a3a2fdc1388e4f1b8e399c2838c7ca4970aac725827117ed44e615591389cdb0aac1e083d3057a39b489cc28717ed39b6981864102320f041e982bd03e207cc28987d5263e438c9259139074611d46d490c51cd94c7e38b8e32a63b141c1968c5ca637011c6ff531986de459a98bc4c71d854c562d092e8a61707cc0f7930aa6071a647114e3f8a620df2130c22704c1364671f93031b2138fe15382ab1c7d4c4698882cf0596398a988c5810aee15bc2be8da7059a4382986ce4f059636aa982c1f103e64c4272fce5f07820f4c15e9305262a4c346c0826704e635fc8fc8d8ca62b4c54986c2ab26194c5698a8d7f05524c3298ac1f103e60894495802aa62744f40465311848208942f6802aa61f1014215530d83e207cc4a5894f00554c1e983826704fa353a983ce3104e23532980d30104fe09cc71853019c7a099c72d4e5f87820f4c15e930503e207cc6c88e5f260200ac1128e3f054e099c485530187820f4c15e8d9126024c1c71f530b824a042a982c1f103e6089c01585ed260a364498382411c7d4c263199130a60f0a9c4a75305a60a0aa44a753058bda4c14155894ea60b09046bf5303855235fa980c5ed048148a6329807f245108fe1a0823ea5ff162484d8722a5fb08a411382daa5f7162c93752f9835a06cc01552f7883e16cc0da8216a5eb16742cf8d1ea5e7107c0d18212834b16cc0d28214a5e316cc0d28216a5df107c0d88212a5db162c05f52eb8b1602fc85e85c0a5d3083c973d0cf0b814b96428907708264b1c107867f01be137a8d4c5af2352137a05fc3eb017e07ea821c59f0b422f42796d0431e5a11ec82452e3816e037c09752e18a56160a96fc6e9084242be2da8732866b42bc19a42e38dce16c439942df85c60f1c16f52dd82d24622962c3f925894b6e37390eea5b31a443a052d78b2a422296ac8570e514b4e20b82dca5a3194412f52cf87624ada966c3f1075610ca965c07704b94ace959884aa5931a14963c4130b4e1caa962c16703f94a1e0a19286a587105c85151738be645ca960c13b0d631ac4280519d8e7a467286cc0df21b14afe2ca927ea57b0eb421951058b6a441295dc3f524e50cc68578330a5731cec0e052b787ea10ca95ac3110d7e0cca954c5950e7216ac95452b38fe21432079c4bb01e51fae3a787eaa563101c39451df882a477a957c29501fe0b6a956c3e90d7e1c82955c7f70a514a461fd80d103fa056c0b2809522924a42954c4ef0bad4a8e06792a2a54f0a5407f8691084a0b82952c6850e554a8e064802a81e703cc05a52a1862a0d2a94fc6cb03060dfa199c3e906661c8294ec7af0f194a6e326825ea5330fec94c44f989f2050294cc59524ad4a5e1d8842ea52303440fe929105794a5620d873b07e64a4e1d88432a5230adc0b2928f8c4a090a946c3ef0b2219ac391528b82ce0d2a944c3f324c54a1e35a834aa50b09241b1528381a207f2940c3b1015149fe27790caa4fb050c1a6416f82de0d2a93dc7c10b7949e607f9152a4ef106c39d8434a4eb16b48425273882a0e9c219525b8846496a938d075041d49be0a681f8866742bc199526d879a0ae2935c3c7057149a620d873d0869499e0ba9066a4cb1fc42845263882e10d2930c41705c1497e2ca91bea4bb1b4c394525b81f620e292cc64704bd1fde3fb8858a4af03441015255853219ca929c05321e941be20a839f20dd4946028823ca49f060c926c6cb06f9492e30f823ea493165485c52478b2a080a922c415074a10ca921c617007149060ea915ca47f))) (q (q (ReplayFast.packedGroup 6 0x11415b8e3d1baa0a9c0a24775845a00e435391d31b191d9e015844509ad08b63ba822d1d861a7475e422d8112026c113858103e215dc0f9822d008e34fa116c08901361dd43b383d307820f2415b913921e20b846b180ff045934fe01589c5888a13523b3c2a10ece1e646b182a720251dd62c0808901360f4c2bb83c90c8e43cc3ea82e10eea13523cccd8b054e3eaa3bac3c9079e46d4250919b0db30ea40d492428137022401c83d3079227143cc809b05ba44e460493010c3234fc250865c8137026c36c877499bb16042bb856f0afa36241538e3a8f33026c36c8e171ae233743cc4d718eea35c46edce5b0d3a398a6b8c2cd0d4e3b3a3ccce03059a388a3bac4d31c25026e1e083d3138a0adc70b8089007235c404d9311232e4c046ed82a71c623ae43cc90dd0eea33f4986477580921dd2718cdb30596396a6edce310596369204dc3d30782271415b8039013617bc2fe86768137385c6b883c907a60b6c1e089c5056e022401c87fb0136376c9808bef054e38dc2418e3c9bb716042bb8dda8ff707c40f98443009200aa04dce171ae204741e483d305b61b641e089c5056e022401c858103e215dc0f987fb0056026c9808ddba32e136a04dc09b180d35c61e983c1138a0adc70b80390b0215dc26d91971ac71a9c6c646d988c20f041e989c5056e385c04480390db244e466e8d711ac611f423b8e929ac74c0408e8d631866026e04d8a389ac74c046b14d71a60201246b1cdff054e1dd266ec0390cc60f041e989c5056e3a1236cc4610b0215dc35386d91b19271670b81f303e20894044804700561fec0f981f1044a011c01590e31c1a11dc4e4892b1c0609cc2598e1a8ff71114709477583e207cc485890d00551d9e02393048c3b118489c40bb84e244d2044c03901121d9c30e80bb0c32440489c46d9a32e1352227ce431cfe485c6ed40bb83e207b40f981ef1b1a358c75e8ea7005e492c23f843d00be1b641538e3d044a438c25a8e9316d627144e480bb005601446ea844f0ebe02340458271050e07140e38e5b0eea39e2227d0c30e8e052422746d99b1a358c75e8ea72496017c23f802f03e207b40f987fb1c7a089487184b51d262dac63c89c90056014411b8dd519ba05340ab808b0db2113a3fdc05f08fe00bc13e917f063d18760448e1b0072474c38b87110c3a1fec3b38d711d42121476547fb893a1fea799c2b70bd11fee3b387fb1e66357a3fdc7670aee160426d87fb249648441438e06a4871bb41be5211a1e203fc51b461d8ff6194c30e4f338d3e35a23fdc7fb0c8a12747994d538e2e354a386c619079e15f433186030e1a1c0c35950b7811a44f431d4f33a34600e240dd243216e48423fdc76701120f4c0f883c103e636346b18ebd1cb60464138869f1d9e1fec74990e3056e38f41538f3314591fee34f8ecf00ba09c408c802f090a02343af875d2186420422885d90ff6206a98ec129145d494e1438e788eeb4c646fa47678112386c3b387111ae11d9e3b387750b0215dc929864509bd494e3b3877500721864929918aa60736047318e53218a369a929c4990cb91d9e01c8767230311d476fc619239e19726c3c02f006a361a3b3c4c703e607c41e083d31dbe0adc87187751c1a384c6be803500be04648c087e10ece023414387171c0d460671184c71c2618e48c052379c1a11ec709518b8b0215dc26f4e3384fa0a1c71950d389da042a76fc5e900712fc61d1834a8eeb00e4331877517e23a1630c86749b2f00cc0178d7e97e3022470d481b89a636ca3bac0390cc60f041e982b70a2b1894339408980720f4c0f883c103e6022428a87750f12438c15b91588f1313143c4848709023a123c4cd5b08f2355a3bac0390a2a198c04483d303e20f040f986150c46438c15b867a8c2b185424384891d1d18566af84831aad145628a80890f12122498e4515811211d401c83d307821dd415b8789090e120440d8d7f1b0e3624019862324a6115c2638d770a2a462c6ba8d9700b218540e281c72605206e14583c1079e1a747218e99054e188c92984571bb6145476f834f065a2fc23bac0890eea1e2634e8d688eeb07cc0f890e3090e184634e8e9881133524145931f0c220224017811910361dd498492208eeb206c6a4931f0c2202240f981f1044a1114015805102320a2c1e983c9098e1e4491b875d21021dd424b869d1b6e01643ff8e630ca620343c4851f1b6e376c6fc87ff026a071c731819706a6434a983c05900b61e246cf5237805e48dc087808d038a016c72f8d9ea4431a74756481b9a924c7c308808902320a2c91084cb098a36b40558059021e1d74840876d0ffe03b472982c3103548866a4931f0c22022408c9220811307cc0f890e31b0e1a746ca80350111184698f8d490d3a4c1c6bf8d95006602262628d8901121842990d1591b0d0226044918aa60f1a7498f8d49051600bc08c9307098a388a98fc6a71c2d4c7634e8ec2a60f4c2414585810aee15bc2be8e3b24721a7402e80591d5a394c2898daca607397c6bd524b823e04646c55221805e18428c6c08d00be384a8c5c113023235d289cc5810aee1352862c0ab0222462a799c4d302593b1e032918c9d7309fc9104e85898a3a22740c05f08cd39b60f881ed00a205e2733c663227d397e0f881ef0a6606ea6efc6310cb1366e31184a308b5) (ReplayFast.packedGroup 6 0x2343ca87ca81b30004045811f01b21d7c8c640d9823e022c70f858103da15dc2b7857d03e6436c06d82a1056a1f2c0c78e3a8003387c3318001009a003c04582a1019e036486d87cb1bfd036606c87d9234a384a06cc1f303de017c02e80591ca636b416c810a80030134025804f011607b40f780d9021a08743af808d0002017c02e805b038a3a246e68e391ca637b43049205263239c210ec08b1c3e436c10e8dcb1c6e182c1198677065a188474e421da186022c304818f1b9a38e490284531ce21c3c75840eb813603ac086808b03da488402f86330d3a452c06c802d009a0a8472187cb223a1192075c09b01d648840c7c08b2611043e15080da81db0ad47d540eb9c3e00b4019869d03da07cc72180bb856a036a04dc03901d601dc05d8ddb011600e407580770176387c04d80ed021e063c017869d1b29063e01c80570112022c046875d21024794166808b0c6a02248988eac821f00e402b80891b1a396c767802f216d03b601c800f0ee603b43b88ea681db120415340bb81d6132c01c80eb00ee026c04480ed021e3a9c6c68e5b005e02ea087c08b013603ac0768e1f0cc6022408786332262361c3118672821f026c3538ea281db08fc75e84811d4503ae04d803900ae022404580eb043a3a9c6d68d8901560a9c087875d0eda03b41678ead031e387a153c475090e437c744421d8072015c044808b043a1204319921d0c6612040458d750e8a11b210ece1f1b66363401c800f0ee2431476780eb031f189488040eb813600e402b80890116387c1e983c903de450c6cb8773011a1d7c3ae90db22361f6c21e876105860b6c12c82e100f603ac71e8d8d1b6637d410e831f054e02ac3a385d9170a063c23340eb887a022401c80570116365c046875d0eda446c8a1863308ce13446d28d7f1bce02ac075818f0326246c3a144d1811200e402b808b0c66387c91c84d126411f6e7538cdd0f9638e23b9d1430072003c3b984810ee31dc423f8ebc8ee73a9c2438e8922b248823b8c48108f6366c749476f9b4a460c721476181020224045931d22860224040812905da28b2236c10f1af90dc68668722868342ec391409b807201e403f80890102022c04d8e3126220d0403c846d098a04b451b4341a62212242628e57059636c204dc3c9007201e41e9807f05b60224040931c8117387c04d913717ea0d046a9803900fe026c89b83411aa600e45fa807701150d06145827d1c79022e89b85810aee137c331809b079e15f45fa864d0ee643b4145827d1d4e36cc6fa8e3d087a017c08986251aa600e46c6801f001e00bc055913f04860cfc1a08dd50d66071c09a8371058603b43b787710e8e1f6c3b085e11d72022c74987fb88ea437a3b9c28b24a5026e30c91011a9a354c01c809b1a921dcc3fd807700fe462a3b9c7031be2026c6a68d531a9200e403d87fb0ee600e403e85810aee01d426f4e3387460ebc0de4df19c66026c6a486470ff61c4c6f84e339a9a354c01c800f0c32090c04d8d491c661c4c3b983a31be20f4c1e4807705c2097a719c6191a9a354c01c800f0486007c04d8d49044a0f4c1e483cf0afa0df43fd807704be0b8433186030d861aca3fdc2710ff5354e02691349a9b026c7198d4d013609ec6a94e3384fa38cc3898e489a7f014c69f45358a6a467a89bc09b1a9144d631282b50481026e89a809b0c8e12cc8d1409b9c06026c1378e06a26b026c70382891c35026e0f2809aa22f048401c409b8136444e0078043007108c66b182310ce5438e0bc834e846307c40f982309ac707c40f985fb0bfa00aa04dcd632226026a3b3c06d23a9026e8718d63014a027c04d81210ece12cc98047678b0207c42bb81f3044e1d9a889c5810aee444a871cd630b0215dc3128241056a438a878c5810aee438e88980389ac7438c093803900e21c5c6b150e3895e029a809c7170695093e13882cb03960d5c91d913d049d3b2e3fe84de9d870f4c1e081ed03e6035406c804d05713ae623d84649d43049c8db4e8583e207cc113807f005539fe30b8041226e445a73cc2cb14ad39d62d3820e847f11fc11f4e4b9d8618ec72b4dfb8b220fbc3914df184e239aa6e8c1930da637ea6c5d079085535c603f90f09ac7386c1398e029a7f07c40f6917497eb09c41458e5a903716042bb84da8ff70a1c725479988fe483a3b9c01d003e1904386415986f209bc1ab8c02828b1dcc0ac4089807235f408881191b4201b46a440398072022404d822d028914f6020881a846317b42f7802a845b188c02484a708b505160a2822d044a089c9808926845b1e641e083d3011214f402382b7045a051404d931b1afa383415384af17ea08c4262869d1c451e66044853d008e08b413f8dfe8a7b07cc0f8802b0a7a00e23bac2311c1914f62fd85ed0ce508b670d81458136022401c858107a615dc1e486190962197432086470c8a0b7498584de813700e411681450136474c75e409b8112026c11387fb028a3a3c6c5822d0c9a00e40f881f30a261f546d881110eea189402382430056111475184790a7a0a241d18e748a7b07c40f681ef117e236c4328923013a222c3cc892f0a7a06ec49981891be11e66281814f1cda37423bac14507a60f0415b87991f5609fc5fb41458d4e00e404d8089044e08b48e985130eea0f4c0f883c103e64754222802b008e)) (q (ReplayFast.packedGroup 6 0x181e3038dde8eef0fe4945477387ce49ba3b8c4410f4513de22084f68627088c189429384420a4a3b7c2210f411d3621f874c897310fc25c476d83921dda305c5a70c1516062068580843b0fbc10e41dd8b6a077205dc07301751d9e03e8e5e8ec716349564453807e114a3b0c06f24811d1e1fd92568e8b165c933406384e6018a397c419107108061fa820089a316dc268470d888a3a12372c05523d518ee03f880c8c7310649784621a1be1e1415b461da0ce080c058816c8c2b05cc1024175862a05d45f84611859e4b1a305c4130e5117861f785910f0241ec0fc9287210d17662c6814f07de07e22c0c5a324b915f62d584210e6515de2d3907710a208341ad872889a3108c084821a894b167c2e0449d81a24b1224cc1870b8d124e374837c88db16744004465836a46ea21bc4370419117e1fc8200828b02ac01b8144889f16940c4820c825703f409543698b42170c26e88050cfe41dc8a980df041d0d9e2db831f81fa41f215ac5c1054f43f439442538b72109c399424fa21a170a119c1a3083e0de2118c3f724da0d2210ec59103f5077634686e50e5d063e20d8d0c821f1a1c30140ed81da0bdc17c8a6e81db295465540eb884e46ca06cc6211ccd03561b483b506cd02ee24d8ea0813718941598240811301f429981dc806711d432e402fa29600e2000c033000201cc88982311c3d00b60c38de4800300046a49113005a00bc04480390b0215dc26b80ff229502260f785810aee07cc26b9117021500be3b3802da226026c017802d1c3e0f4c1e4822d011200e4038806d05b602ec0368da0817701c43ba91fb1c05026e0168e1a805f00cc257911321e200bc8a5408b80d603b2017c5810aee048426b402d800200b42598d48805b387c30c87971c3e18643fe8e1f01160f4c2bb83c9079e15f416e802d006601b403793112346190c38b873706f614e40174089824e452a019c0011a9100b604580011c3e00e43c280330086036401640339c3e18646b18672805f07bc5c38c0f18163744601402d9ab6357c6b48d571a9e11dc8f140019c3e000401784750c321ff404d91391c3e00b4017809b000203ac91b402f805a387c000808b07a607c40f683c903e600bc07580bb006611147428499098e0b6c262931112c600ac02b807d0112452c06d810d05420ad4153408987920f4c16d931112c225941e78089011a1d7c3ae90810eda035431d8d811b4e37a473582530e260de464f40d58b0215dc2b7857d1b2a398c87092331bf100be01780338066384a017c02d005e358c0008e1f01031864339402f805e000470f9185088a00b4742808b07a60f2402b807905b603546a9808081ab007432284450c320352040c21d01021a7c7478e4b006a4c4a040c1ed03e6390c74c810f1cfd00be040808b006600e404480571c3e000430c8d89005e02343ae908123aa01dc729863b22023ab2040c08b005a00e40448057003e387c000861901020f4c1e486451d0a01f403c849305b604b46c3808d0ebe0c7c0c78d811af635d41278d84831f0f3c1e4837903de063c7278de91b4e10ec055886d144e48bc534418f8466063c73c8d9e863f00e400e801f1c3e1c3440d42339cf236a20c7c3c9079e0e141ab837914d103563318693031e180a019c0010066035401780311aee12a46c3403381aa00cc6ff8d531c3d02ee019803503da07cc0758d87017638da06ac05f005a00040458e1f03da07cc11980d5063e03ac8a5812301b6043415082b5011a1d7488d876f1cfe36ac8c18e98863f035430e421d823e0872153ce0d1cfe37fa119ce1f0002474c1194253815648c2119c05f0116022404687630f6a1d7488d90810ebe00e421e802d1c3e000430c858107a615dc1e4856f0afa08cc17082530c8e01ec89885d90bc218e46ca90e11bf20c7c055876f0e8e090c09a825f0642113c1a981cb0739094e23093032622094a119c05f011202343ae9081007201dc711863b1c05063e2bb83c9079e15f436f87330e0e1aca075c4a521e900b670f8001013600b406a85810aee13543238d9081ab387c8e98000805b03ac04d8e1f0002022c8e9800f0072013c7278e5308f600b473180d50c72488c6d340eb8136387c000808b2302474c07540ed8c7e209a075c247005a003c06a80eb1b5a478c6db40eb80ba044c046875d2102446c31d91471d5903662568ede81ab0f4c1e482dd007207cc0f791390246042a04dc0011c3e191424e91a28003020470f809b000211d43c28e1b090e18543c486108003386c04d8e1f03da07cc00086a701b200b401a803301aa036c07686232431036607586a7000203642628e5700ba022c26284d31b62044c98987fe81b303ac35380010116063c98880d900b208cc11fc113011908ce3ae908123ca376a075c6a7000203ac119811301b108ce26984c5043b044c6d840eb811600042228e8501360134353808103da03ac3af90db043a134c2628fab0f960a84915421d87a60f240c782e11ae1063e06f80d881d7194c046805901d6134c06cc69d01b103ae02c93071b6103662c085770ade15f498b90e081ab354c71b40018136387c0758001005a00d4019803103da07cc06d82b51c6e370c311851708bd00060f681f30002036408680d481b30364000818f0116387c0f681f31d46452c09180db1b5a0a8415a80591c72) (ReplayFast.packedGroup 6 0x427415c804d2497187c1215243808e090a920d07710a2388c1e68e02a4730a5485488550f16380a81dc685207548ce3c0907b211a0cac8434d698c8e35a2918c32d210d48be1f3858f02ae07e2915c7c52443100421550a987de16443c0907b2151380e2098e0292c7102c4b150a9843a42a4391521d8f0207e27b2c32d1ec947ce02a91f28f531e0c3d4832ea4331ea43c64ae7a43233441cb8ae6a4330e441c48ae0a4234844668839319ed48461c4838d19b110c620b8430a41f21343ac8772a40b004c00d809ea1e343c47e551fb809a012c1a351f789be11ac27851eb801e05e28f2c019001e035a8eac5a7082608322bbc4130aed39d62098e74a38b0fe46bd5181a302011c1a351bb8306490a6bdc16722e24b1227dc4fb075a35ea784c42b20f239aa6bdcf0909f713ec6bd4f099e1246de1f887d6a3670e447bf51a98bd23fe28cdc6b524f935ee6bd919b18e946860c5818717d1466e17e8c2ea31b05c411d834ca31738ec3955185a53a0d828c1d2c70826169c9385181868e4564120517f8da61cb2362c3150d8a1b0c48d46dd8e3e1b72345c68b0d1e180a0d8c1b1035600aa876c66900f60b6a1aec40d0b4e182c1ae820c8cd343b417040b3816619a28bec77d03a127664ec89dd005545d62d186d30b0213d40c592aaa2e345648be83469c47169c209907710a2388a8acc3470c520d2a8abc6cb0a71392620f837a92cb16dc72447eb862a2592126c78d0efa073a125c24d04961faa8a6c5b30435452e39d92cca117422c843513d881210446854f138b6e4212787c41921453c2627d913c9d433c3c78482831e25353e7508d4f1df5450e0f38549038544f689e82eb05e22ff289ecc0d05fa315a89cd099085544de2788fee886f169421b50fb8b1e43ea89ad155001e453288ec1a12361445e2c783e121f7053c0fc50f184da3ed2876c68f0faa0b6a758c017005205e271bc419086535362d38413062a0dec84a86cb030638da27dc4fb061a3ac420b8d4ca1c315cc86cc0cb0169353e1458271203113ee75884fb0836353a74ec10323611b861f7908c89f70c3474e8d12863313ec37086c306313a767588419082a0c2c74e50b784923f0a718c4130b4e38c49634eb1861a3ac46894f2788f23c9a758c3ad1d613a162098e849bf30fbc6fc4eb1a35a3ac284ac31506f13ac61868eb119660bc41868eb1185d395e1f78e56a123085c03a907c9d630eb4758508f87ee05c406981fca0eb211442885809def040c1094ecf9aaa0a246b24ebd8ace15ac26f47d985061f6275cc46b0b5e1352758c30d07ee10bc65983f7085e0bc46174ead90aa16020eec06d013e0044085410f8b6a077408787349d4f16942098581032638c26afc40f1abd3a8e751828104ea3e92751cef904d23bda750cea104ee09d47814ea19f760a3477c4e9d981a30945cb8c490812357a19cc33907b119460d18651046538f62db82171c7a41f2328c37d0ca243cc03b82129d331ca42f088549d270c54374837a9bb70fbc6ed4e85852a0b6c85680df0cfe3a1473a4231847208c2747c0710fa93a2683a87949abf1a146af8e85a0ea4b1a73fc6e904a539e62d1879486cb061c1b24e718306085a735c5a7221d398e03d91a89cbf19ac7614e43862a37b416b871d1c85396e200838f0855395e84690870de3050c3784e5387c61c82727c0a71e0d392e37987369c930f1418b810320f9390e18a82d7083a1c7c48d4e3d8336040a6cdc4270b72366a71dca5510b538e623584d89c6f182c718d0750419388e305924f0419387e1158d7c9bd3101c6f44e03a58e436473a4dffa15608726fcd07b0f02164410e8723016e19ac8fe43778d220dda6edd07b0f020fdc2c885e1043a1c8c1e68dda9beb16148444df18e3e0a641ec4ded87ee08e436283489abf169c6af4de9908a213c2bb8a549bcf06848484ddf80da028a6edc0b70cd60af26eac78b1ba31e04846410784721b141a64103820e040a6e6c5910e45372e207820e9b8741ec3914db183e20c5c84741058b220fbc6d881f8820304140804db7846e05ac1a64db384923ed26d8d0ab210d36b62dc90849b5716642c14da982c205c401544d1834613426d3c3f922ad369620184051759367e97c82169b37099403b91c49b2f02dc10e4d9580f643ca6c8c1c10dfa43ba6c6c3cd077e0f4c14e4b019602064c5524d89879a0efc1a44101820200aa683c15d00551ace5738d0703122f1a18cc3190d6514d629a84529b0f0d241a58051048136163388c809b0316445ba4377884a327c14a810909a20ddc1724d7f8dce43ea6bec31700551bc635a834e8ddf1bc43774d7b860e0c045fe4d7785ba35a41704d63a0ce358c101429da13e0a741ec4d75880a10045e34d6980ee1f526b1c04b01ad357e072820e857f0afc1a749c5888e27126adcd8b221d355e01081be9a9f0c346a6c30b185d3376038825c993f16e4213873697eb0cfc15d46ef8dde180a30ec5970c392fc637490ee94ab1f242154965883e0f623a2c3f90e89258e0c985a5041925868498591215602fa48dc6030dc6096c1bd48278ce23fe215fc3cd057d1bae35b88348dc71b8c3758602903716bc26d480d893a4a423ffc3e325fd1f6e13f92388fb3185c8fb47b588fa46823d1c47922e105d636381748f43189c22b479588224a923c4c59d2129)))) (q (q (q (ReplayFast.packedGroup 6 0x101422743cd8bc208741e69072a23f101488f52e78b5e137a6e5c0e51b954aee03e84729aaf355c2e14f0b8ca6180a08bc5a10efe1e0483b8807041e045c2e14ee39e163b8c08f8f42857f0afc22c52af8bce11ca93dd27b10b10a9e15385c2a50b0bd41808c58a4df0f141dd8348a47b008400980d6a39708948e552198aea15fc26a51f7810a074a3f5c1ef0fd53b3e7678287051639ea488c92112220bd443251d787c207ea8e5c229057146862c38d0ea30b017c3d1419f89fa067a175c2eb16660bd459642eb86020bac5a1513d9f923fa41468f008c4f437c22b87490c4e0d3281dd03b08b129765268a5d05d229d2867c415082e432284ac58b0b0e2dc215fc055057d0ad62cf82b4a0770fe40b8804f03f940661fc8e1f06960d241128da8a0170f8c987500783062fca7dfc40f17e53c36312923c833f0c5c0cf4c118bce3042105c5a125ce082a785c113022e3c02761d0f11f4d0046008800f02153a862da8c9f084e14dc10b4d078096341a701c0451a0e029201ccec3007137560c98bf29ba301cc6bec0470145355e867820c97e71684973820c850b011c6ef42818e360c548e5427985022fcc13c826d050a3a825f9c281051a09dc75042799e1609e4802428197e6355c13482811d41355e80c826b1e352fce805900704ea3c325f7c16b02ba040a15fc3f7009e014c15f4b7b88e617cc2804b05862e05740a04b0180ea01dc84a42e789ca0b9a4d4c3f903da427c6be83d885e30b3c1658fbe85cf26a417882e717e526a66278c0505fa294a272c4e513512b9e2d0820e95ab16842028a958b86433c1074a5b881e4c52525c5a104152906204928485cf0b9c1758a34947b168420292e8945b0e641c78a32935326a452082fb145d139618082f5060e2fba245c08509ca122a292c59d0a4926b600c8d5693530ba41778a2c85e30bc41738a448f5b214483b8295083a380a3d3c5970e8d069607e81a487cb006c007817e86c3107c1b3432f880e10145f6424d81fa2062123c3bb0e6503a607481c1048e0c7c20d824d05c64a040de8b00849b4b7c0744247a63a0cba074c0e907ea091c60d926305e63262123c0e907ea091c9318c4905e6332a123c0e907ea4c74126824725120cbe51e82f314b5093612680e907ea0cbc18f9263227a0fd493183e517be32fc1b087a70712340a3d3d03b1a050d8657385a71a060c4417f8249158a061c1b087af10ae1e521f2cb97184a2ff460681eb07c90cbe074931d147a292c11783f523424c7452586710bd24052126d2bb01d1091e06881fd218e0f1c15b82bd00a24a3a074cce9211a1d2c18f80e918922e0c5f68d0b23ee0e241268247065e4a04582432f8622061c1978360848f091c1248ccb082e4aba197c14d07ce37443d6424da5023124647822f1a160c441c4831f17da47dc5c183e72632475c582841701fe05340c3832f24de1e9a074d28101d22a548468b5f06222ca41c4819924fa2dec29f8b7e81d34a048c28dd5211a1d2c18f8ae7263a03a494482f3175a093456a40e9854226a44d68bc701d248e46535185a5023754846874b063e2b9c90c82ff230a2e8a90cc2ff18d5475e17982ff18ad3756846874b063e4a046128b9707ce2acc0a68dd51cd50f962d3868506220f948eb5185849a2b12846c3a701511d2e98e8a7c849b0c440a6908d0e9609ac126508d86220f9c0a68e6b24320cba81dc3b120751d2e2098187230903a634283e7258e215442c87810f1e08748468e750156054c0a380c501d21d2a6e6c3ef0f0241ec10e8dcd016e4bfa18fc5b708320c7a8c2d1851cd54cae8538722a41f16449079092a6530c441f251a18cfa49440fe4b018d663e3a573cae718362acc1c58c248d671acc8d08b00a42348446128c1b070e30ba993c0d3264b05940fe5323884e39fc17181bea643011c04f531f8456009c00e81bb07054c761858c3ea637097466e807b03cd4c660f481eb163139c62db8e7082df1b1c0b7503b849240ec94d901ea62f41d484953138326453a6cfc5b31b3d08260c382088c2b165c1fd80d30c294a4e20c9292832b10340ca4db3871236ca920c41d2481093620685a7030e0934106531199320e1c653530d87c61c8a88ec103223a00aa8fbc40b0826342a1f2c29107ca0ee28e6c3f523990d96188838b06c9206e2d791f710354c2e008802102f94c262a384f0a60f41e491053059f4e48c6918908ca607076c10b4737884216d496686870e6d4c0639d9272a5ff19ac15d47a987ce05343d48772a59b16d430186ef0d1a1cda956d0a90f8948e620b83f324713c262098f08a5571074742449f8ace127a8c5c40723154a9624d80a0a53b4a2c395517fa0ee214470143338212454a0ccc6bf0b1a054419941958b4645fa003c199000e065294bd22f21561d8a945c3ef25154a461ca91390ee54a2e42a885b14ab0b5452a528788324a5a93ec18b229d0b9683b88511cea4b1c06f82e4a4e3169469e42e58cfe0b92937c7ab0f720d84147824705b5392e2108e4a8c8b1914301513da27a329c2068ccaa4db108437492338e761cca838c4150e761ba4838420988161eac83b83610412091c06f82daa15f1084374873b215d45f68be878285ab0fbc91940b385aa02ca8a7c40d0da6453c2c05267828e054c3a9525d856e495e3129242a4a7096416d524f852a) (ReplayFast.packedGroup 6 0x1a8428a8eda88e33a0c495871f0e3a0f2c1e882250c3e180c323864306f639a4770835918450d7e30f81e0809b0d7c02687151bc50d7e05d8dd30ada15ec28e86290e16375c38f86a10ce63762026c471009a1c246f1404d8176374c230807f0e3e1c741e183d1044a37841a5835f0486005c023804d0c06351425a8d790f3219046ee4471878615b41e8857b0c5245646f0851d18761afc60b444b9c0a09dc704435f986a1afc60a41df808e0cfc0ef920502f902ee05d871501760f0c1e5871b0baa10bc3a0427586f609d461040bb81763b5c16886a31db90b4638f8514850b1c6c2ea87410e2a0f0c1e5842e817712b430f87fd1c4a0f541af861f0ffa0f2c87b864705ba02ec03f8e05059a43ac60382711c0902ee30f80bb05a2187c230857f0aea12c491f87fd04760a1426f435f8aea118430f87fd08e108ee1ea83c304750b463888d7283c3196c30140bb8e3e19ca03fc1e100fe47cc23a845d09520b4203fc0bb00fe0d5e70a8d4b08f6383a168c3c307a21b1c80941e183c23872116ce8b1aba11e46ac41e180fe02ec70a84811a9505668978d6109023a9205dc07f08ea0f541e18047017608b4925823d23e6090c901862502b23aa47598f3903c2029c11dc12705790786038936b00de37bc72a806d1b5e15d41e583d1038a02540f281e11ce60d5c6e74159845a47cc023924b017601b4037807100fe11d411d82d1024e029c70783cb07aa0b6c23c8db51cba0b2c0f2815886af0cac1ab422d817601b42ba807f0afe08b426b423b9e720d7a116c07f08ea0f541e1823b014e049c70a844b08f2383c372822d057908ee05d806d0aea007c03f871f0afe1c7411285310bca3aa430f823b0c05179605d806f00fe37bc0388e5500da36bc04a81c5064215d41e583d126d60d5c0f28e7286af086c1c2827706ae0de45198b8b01ca1ec2298c0bb038a0c840378071089611e42f283850c9e18d41e183d10a6237aa327c3c307a23944298c1e10a6118d61ab82770f3517961e183d103ca07847378531a1060d2a225c44b1c3911c62bf84de889702ec036807f08ea15fc2ba861f1d9508ee32084de82b337dc72e83cb07a2056473d40bb808e01fc11d85ed048611d405283c307a202ec3858e1d089611e470a444b8886383a1afce9508ee3afa11dc475008e028c11d8021014a0f0c1e88225231e07941af92a322e208f21afc04708ea02941ea81e5231e1c7c1e183d105a246048ac8673057908ee023847507a215ec112823b00550b461ea83c3047a090c31282bc847745bc8c7814080ff01fc3fd8e0e801320ac41788130ed60024062407f888a1c7c38e822500fe180c23882250e3a1c7c222807f0c06192c9b9848708ea08ec34e8d6a84af35ac6a883d507960b7413991c28477089422283d507a215ec0238dd1048245bc8c7814100564a8c07940bba31e07941a5407fa6e6120c243847507960f44314807f1ac23b240238073014a45bc8c781e51be6374c71f8e770eda396203fc6290c4a182421d83cb07a2131c05d805700fa01fc0398d471aa2359c6b68d430c6a13146b5865f05a208ec6b7870506f2193a11dc21f0d520d7c2f2819f8f3e095a05dc5e7098e18a431286090876112c1e1856d0af611cc26280bb008e0144026823b1ace35b46a18d6b1a8a14741028d41266e14c4317865f0a0e02ac6a38d6f16e233944e680610d52499c2f240bb8bce131c31284731a9611141ea857f0786089405d80a5016a0af4015819f04794dce3228e1c9c070f542bf83d10af6049409380b50056380c8b781408c8b089430f8644a3870b34601464f8e3a1c6c32791c29c7f464c71f863aa16742cc2294f0b8e3e1c742228f0aa6e311e422946458e3e1c742228644a6df1c7c38d86930586022a8e1c5310de93a2e24084871d153ce679c847d09063a2a79ccea508f23a4274dc4450e3e1c741128f390c0618b432591c30d3a3a6a9b6c69d1db13ce631286291e7218d43518e609e731a8c79c8edaa6d718cc31a8e54a6d33aa474a847b1ac935f60388d7ca6cf182423c9160a6cb0fd40fe536380d2148c2344535865614d29b0c14f22fa43ea9afc68509b94d7627480e526b14d6e1f6867106e14d662d0858915294d5e2d08370a6ab1f1c9a9c7c11001452e213914aa6a3053c370934fa17a11b2919c41b24654d362d68419042d4d2e1868a508f371e6c8bd534988ea116a9a3c06d01413ed602e827101191c0e37d87031fa509ae2718c3e846b3e9c7da826b1df501060208234a68b167c93d92b0a1fb16842e190fd0c15377e6ef84de854f167c153534389c613a453b51eb803647aa6cfc4191b3d4d0620a83a7085d4cfe0c3840b17e51f3e37087cf04194cf63b987cf089d49f6188927c8f7f0a443df8794a5671d8c35f92b2a6770f9c0fc50eb80ee43aa99cc8370db53a4e1d18e929c6f0fd471b4d818b1236020bac3f902e94bee1f392fa87a70f4c000866b07820af21b4c41306d14b962d392e4858301d416043718b120dc297fc3e125fd186e07e81308463186c11850ff8b3e43fc2e053378a664aea99ac40708061004654451b8692146c1a3533387da1c82998c3eb03f54cbe2cf85a117310d061a085c0a65b05ac11b83469b870f8c6e152ffa27207ea0cfc15d033d2fae2cf85a10b3a2faa974c5890b81296e0728a5aa0e7)) (q (ReplayFast.packedGroup 6 0x79470984770a950db62228e1508f218a470e41e58bca17342a541e18886383c7ee8e0d0bc900ee19f84750bea17b4222801f002e110c30786290eea00ec7078fd51fb2120477e836d08aa1714403878120f61b848438037093607140f281db1f8a3e043b68fb723ea3a3c7d4835303c21eca24dc01f002e029222ac03b088611147ea833f0c523f642408efd08ea007c00b80a5088607947e2828912710db601d8443088a3f5419f860f0c523f642408efd1fae11d400f8017043a3cdc3c08787024e201c4279195014217148438f5503ca126c1958fc480770cfc307862908ea007c31a847b08f23fa478186431f9600ec05b8127043a46543c087871eb6201c42785c5210e0cac24d403b867e18d423c860f0c5211d423d8f030c863f2c014801f002e009479d803b0c8a465488a80a11eb63e1c0e281350c260db416a87d308a9191619f86290c6a11e479d85fb0bda191415082ab0cea3fc2322c33f0c6a11e4307862908f63c0c7f481251e8a3cec01d8029003e005c01280c30ed61f4422a8613900e17144ec4455a0f60db4843861308a9190e00f801700fd18d619f8475088a18a47f08fe7090e3bfc222801f002e1c543848fc71fc602948c785531eae141c144892e8c5311d42fa85ed0cb9183e19f85cd0e22174e22284430ba63f5423e8fd88ba711dc2418fe08b9b11142218fdd08ee3f9a2bfc4871e4d15d61108223077114764af88e30e76258c171897488a3103c9ae433f8a3a0cfc2ba8451139207d42bf85cd1eb2156475845cd93da053c2ac88b28aff0cfc2ba851d13da4a5c24d84ed139115d6228854b86be385c70c85e51fdd14764e4854b0a3914c61f88315073e178228ec33f13b914562768574867f11442e2833f1392201c1b6851c867f11444e4833f095a17142988806867f145419f84430b9a174c7078e0d212d14562218fd688a327241f785910a2a11442a385550ab215444fa88b313da13d42bf45e58ba2172c84b4575888a111c2db85748aff43ec0a7857b8f061fc4285457581fa135a228c5910a62201c2a384508a631e04298851c8adb0fc421a45318bb2156445345159392145428ec55113a514564e4859106da201c2aa854713ba114622885c08967101c21544ad8052007c00b802513b1126e43b84fb132911c6274887088a316742d0859b09c21114223890109ae03f4274887286db1e0483d86e10a0e421a082c6b5028604121b5c71b0b56425a1afc5d51c5a17542e485cf1c5e425a1a2cdff1bf50cfe2218fdc85a30db41b5427582a20534593411598322c7c0a78aa8811b016408a84890119095e1f686710b121c8a11dc3f50c39078613f827b1f95077e02a805d0e1a48a208fc3ef213637ea08ccd6f06b2095a05dc49521bd017601f805d0aa2487a02ed0df007f00fc08c864500ba1a9405d411982320b4471041199c3a1a8402e407f83ca029202ec03f1c320174335811f00fe0464754869903bd046630f86451aba12c491f87fd04760464757407f823e00fc0f08ea900fe1c4c75d407f807e01fc32d803f1ce6187c38f871d044a180c143892a80ff01fc87b8e7307960f4432186471d6e09d472a41e18c8a387408fc11f1c3200fc70a81df898a389208fce190d2a017208cc0470cfe15fc2ba8dde80bb00fc02e80bb85a23aaa02ec07f0e3e1c7411284450c8a02ec74a8ecd1aa618946c78f0b0c0600ec72e862d0c963b44166805d1aca011c039849b1ba2380c121405d84e2046402e920b1f6902ee26283d50796047c05d82731c09047e03f8225023e4db43128f0b1d35047e40f9081044a1a7476c86251e16399403184c71b7102ee3c88d70807f0d1405d84610e3e15fc38e85750e3608940f0803f0c3e1904301801723f21a4c26b851302120f2c38d89e51d0a23e201fc2d1007e1a94766403f81760b440f0811f08c201fc0ef8513007e33f43e6911b228e1a84730403f807e144c19f845105160a246a8835f1c991146139803e86bf01b409081e526410cfe1398d82823f1c7c08f8e950c3e0cfc3398e96867f02ec3528e9083c3118405d921883bf15fc8ad411f81761a9c748404d80ca469201fce0f00fe1c7c38e8225007e187c0f08c32807f047c0268143017615b42bd803f0c52147419f86a103be3b2219fced303bf141c61d403f823e183c026803f017610f403f871f0e3a1c6c11281df1d7e24ac4928c4108a219b430187cd0d2e18b48408ed1102644fc3248e5d1daa1b3c8bd41df8d46047e05d871f023e1454760411f809a0d7c25684b308e2077c309850705a23b3419f811e88e3050c1e1856d016e081461d8b250a0e055c0a78ed3182e2ac41d7847089670134256807f0f6a4d9c85981de895b1c243858ed70f6a3b746a98d9c809b0d7c02641df9db6354c6cc411f80fe077c6a98d6700be00d4872811f1b8d0d7e03f85511865078649581e0809b01341a2c0bb1c310cfe30f807f0e3e1c74112833f0c06191c3208e6123c63b6219fc4b31245077e30f871f0ce6364a026c04d0176118403f856d186630ec1a29217067e078c25a925102f61d1c0ef4345809a02ec495807f18660d1402884610e3e1c7411284ad0d7e305c2a385550ab230f461f8ab126a22c94298835f096914c6495857f0aea14c489591d08a630f0c2b680972032031c10144ad809a0d1438f84711da6) (ReplayFast.packedGroup 6 0xd640cf87e080bf0b0c2228443055a017c81e904b2066408c304835904ee48d48998250811717d42fd8693095a162426481090cfe111422382d909ae166c2e685bc80d347d415c405f8116110c81490172042409c30486a90a6a3d9c14487a308c6017c034851f1e221d847c84629a0ae1a8c82d408b858609cc0454351895a132427186290eea1bf438a84c9124611d400f801722de463c1a84775888a110c822904d08f2415a0fbc143016e07da327c5c1100a21444f290ff258e1ed2264c4c90f5e193c27585cf0bea17b4222844313921dd484b88690cba08b2434c01f002e155c05047758bea17b422284430eea47b4417c445088622ca116c22d26d1193e2fa85fb0d26086425684e10cfe193a3dac40711e51ebe2fa85fb0d2619fc10c84ef09c212b4327c5cd0b890aae1f582ab03f5174e2cf85a11211173632788048adf01741ea83c30571042622284470b6e042426b455f87ea1f5c38992628a3b161c2e0443787ea10ba1bac4ad041700a400f87fd041616e421383750e7623421bac9bd04160934435436581f62062105c7fd0052007c21b83650b9a082c0dc887311f214741ba889e8a3b16d447c85a10e361114223855f20ee1f0c402851d09ae03fc2e9856f133e0bdc4af45d393060bdc4ad456f871620bc1ee922086eb226c44a88af070e0f7498389628417082c96f429fa0e641e4987420b97e21ff4014801f041606ec37485f50e2a43cc1bf420b8892111437485b10a7217343fe853f0e221c542a38365086e174c38d842117e216ec00b802902fa15bc0c18589041613842e2880520ee166414f81fd06ea049c47c8d4f0b8e24822b7c4450886425c83387750c910a7e2fd80250ade16641ec87fb053d174e22484450b6214e40c1871b088e0f042978585041613842e2880520ee23e42e389bc8417111422384d70ba6037c10588f48ba7174c22284431fae3f7c23c8fe88b9b1ff438d85f50bda00a400f80170b9a0eec1e083f90f5e1ba41d1849321d206ec888853f0e1205e48fa834c8f5f1ff42e683f90f6a00a400f81b910e61ebc43447b5807622022e6c7fd0b9a1ed43d788a68f6b1c6c2fa85ed0052007c00b84210dd20e8c24990e9062a06ec29f870906960d2473691f48f5f1ff41b28437088a00a400f8443037221cc41785bf0b6a1c5438887b50f5e3e0c7c084791f0d1ed62228447088613b425a84d702423cd47c18f811efe3e1c7c283990f691ebe4d0881f11e917363fe83650b9a0e8c3d7801f0ffa00a40dc88730b7e007c3fe802903723e3a3d7c89f0612222a2e6c3650ffa00a400f87af084210940dc85cd10e7111422485b10dce14e2434c5bf1f1d20be479899f103f162499f47af85c6070400f87fd005206ec24983650b9b17342df8029003e06ec7c745cd913e0bdc44745bf8b9a269c0c488ee8abf443c40f8405133d14a69ad88c286cb007c3fe80290e76106c17181bb215e0d9444288ef0b9a3e3a1b2c73b038242bc20d82e30ffa14a41b2840b105d14a6457889b03263e3a1b2c5a10b6a48cc365873b08360b8c40f878d20ee1ebc3ab88050ada0d940c485290abe17021b2c9a706ca263228ec4e10a3a16fa40fd10f089e269a28ec585103e07b484b44378ffa23e42d089d30b6a27144ee841b0e764414936923305c6132c365851d081e27b4430886910e6443c0c3843720ee157c86b451d8b6a277491986cb0e76070420d82e324da274c47c85a10ffa1474447897512be41dc0c4840b100a16fc2af843693db274c2d0871b01ca103c1079077100a368484b85850b7d277643589bc93a713844e2486b861a21c228ec41b25be070428e476d88861db47ee47fd867e21ac126892f137a23e42c485a10eaa17ec2f686730b120f8c39182f70c8a25b41fd87fc925f106c49749cd80762312435c5590b7621ac27889c58b6a111400f8447004a449c26a4995807622f2435c559103227142658939132a16d42139303124621ac08482f912cd271606e86fd193d265627484e310d5248e222844312463cb423c894f89023c8249cc7110e02094a497c73b259d248e2228443207a15fc8244901a3b216fa468d323042d0d4622284431fbe3e147e48fe91fae3fb47ac813503920d42465d10d085522ce91b8d4890ef109c171482f881e257a40fc58b11a1204e02e91f48ffb034484e47fb8052005c1fd80d10f4e05f40fe47d39bf6429c96347d1873e47723d8c3f10f611f3621392f089270c5421084928f6742640fc47b1862a0e7c1a5479b87c6396a3ccc315073e10541bc479188324af23b6c4451fce18a423c8ff48ed7104487f470d89d2170a385c03b11ad1b9675182348d9f201c83d87628d431084749465b8b3e4ac2327c85113ca4b1c47c402f803e005c017463584d218d21b5c1ed0b2a0daa324c03b11951916338894e8c871f5488c463d883248b231ac359123d184e2b390668c1f469c28545e58c7a4d8a2e6c1870316240222ac5b524650d7e2d0840b1aad0cfe01d88d083cb108c83e403f807607941af833f0aaa07844658595007e111470a85e4807f07841b585fb0bea11142238443089216a42c1803f1c02486426b869305b23814133936e867f07840f28447089238bc2aa88cb0b2a0cfa1b6c5a913890cfe2d4858283cb07b446841e1888a078201dc445067e00ec0f0c1e106da))) (q (q (ReplayFast.packedGroup 6 0x4bca00bc017095a152c00b84ad00660092017c7c3261d005e00b89bd04a200bc105887b060e24f2128c02f080e0944430858907c6129440887c908560e64432425184a20c04183890c84a300bc00b830704a207b41fd8375122220443e4880720f6101c445858907c61c8c3cd842b0cd6247c1ca810905ae24621bac58909490db62c584a5221a007a199c4e90b890b3e8e48806850703ec211910a848b0f741ca842a83c328f416790fe80d316cc0f2402f80d212b4105802f0217005c3a0876c80d30784017c5cd002e00bc4da8515002e082c4e188f3082600cc22284ed09b2162406f9314805f01a44e48033088a00bc2769150805f082c2dd802f0e8e042a017c445006613b426c80ff01be174c01740698b6e01a2085c5fb0bda19ec00b874108c501a610581e50a2a272c4b3803b880e162434290fe804b13841b6401f87c212ca00bc03b021612b4019801f06ea174c03480250506005c122802e802f00ec03480170bf617b40688673076247c2034c03b002e0fcc2fd85ed00d2034433991ef066501a62218069073e042c256801f06ea174c2e1880510a2005c01d8033088e24243ca927911c5111e034839f021612b400f83750ba6170c402885120ee00cc222844708e211242078795041a083c45c818901be4b9c4fc447180d20e7c08584ad003e0dd42e985c3100e1e04402907700760da445c910f25f626cc837899a889341dc222844712f6223c20992e5089e16bc4ba444380d20e7c08584ad003e0dd42e985c3100a214401d88d7117a1e541b488c4873f042c2c484ac866700ec00b85fb0bda034421b87fb26ca19cc5fa40698076005c01984e1088a45443a38017088a00cc27084d901fe037c22384d50b6a166c00f802f932a1c2c4e68e891ce9007e18f801790e2007c0178016803f0dd422181ed002e042c256847106660dd42e985890b86201442889e50f2a25b200bc03b07e600cc2fd85f50bda007c00b8295050619cc2b780688667042c256820b0666042c23884ac86672794199839f0666042c256858909ba10444b64333807600cc1994443821612b427485890e1600a44e6439f8d0a25b21abc5b509bd035e20a80d684c3167c3ca402988224d7a012c03b006617d40128417052a13246bb40258052007c00b802504c10a0e20b90ac848b00cc17889cc83a3034415b406b830e0d7a01dc06b0075035e1cf920c80d7042c0e883f500d6126c01984450052007c00b844708924d0412284f1063e06e414184df01ae4d940be855b075a46ac29c42838b5e156a122c3f509360914276864e848b07441fa806b093600a400f8017004a035c9b2817d075a46dc217841921a507461fa81ed06ae165c84b8283237e1d1424d90b901ae005c2f682450286042c25685890b3601ac24d84e10052007c18f85af102e170c402880920ee1df428c88a726820742141c59707ea00946b142698826113a0e8c4d70b7e07447c583291ef508d640e827b21e101ae2948375002e17b412085cb093618e42fa8029003e005c2ff8025043216dc13090850dea0ec414185f50bfe1bd42228443046a3f947ed8fc11fa201ac13487a31fe612c6388900285073e9c7d88fa50c5209dc75184b11f5908d600f80170c520a0c7618235096312c405142838c6a17d42f682831d4647b47dd403b86ea126c270810b095a1c2c2cf803a8a530ec41ba80170bda09042e5849b09c2042c25685f50a521cc42ac865c8e63007c00b91d122c514a6486932f26b500ee01d85288c9f00cc22280251d7a358a324c4110f7d19168bf90d686eb042c1ba464388361cc231fc0ff05bd172e24d84ed0936138408584ad0b120c7c2e5884d0f82170c2d088df05fe236a2e5c645021612b42c485ed0bea197400b8241125618fc27585ca8c7f17d400f86428b971c8c6fd83ed118513ae1fa91de893700cc222844709aa16dc47c84450066136406f844709aa16d408584ad0b124c5420989e48247167c9ad40d7802e009409180d686af17ec2f6867b00ba111422186451d56390474b8edd0e221c543848ecd1cfa3b6c19487d8821700cc22284470216172c2ea84d482130f54084410b80661114223810b0b9e4782116c47d09123c7a085c22d0b92155c2aa849b02161924222844306ae20bc84b422d80660db2085d27f2492005c012810b2512035a085d27f07ea419c0f68033088a007c2238443004a0db42d484df09d6425c08589c9232a38dc38b822c8c5324f449986d3123d173601f84ac8a6b163427a81512565135e474910f12fd13261d291ac86d70fc43e843519e4a0d4479541e581f6079219fd32b258d00ce019837500660dac19f44638c8a3fe21a8c4791e6107462df81d084a300ec45f405f80be00020cfc3f324d1017e3518e1a806717d42fd869309921114223805f0b52135c07f8033003e005c2ab8555014221c44e484e7124500ce2fa85ed006615544e4410980ba0ae202fc4c90bea17ec349867f00be1c44256810908e23fba084c109088a111c07f84d70b36094438b80a880bf12b402f819f08e10ab620990fe84a312b42c4864e833f132422384450bf617d434980ff09ae166c2568589021219fc2e685c08117105c16d83bf0fad017e1a885fb0bda19cc2fa86930992042416184450c521bf438487150116017c8129055209240d431f806b228e) (ReplayFast.packedGroup 6 0x394a3ecd08b08550b260f782c88c930f8489c9116885b101420088ea8663089c114842311350b2638d8427213d06e60dc887d115106e6430888f131100b60dc83ad015200b41dd81b9045608941d68349082e089c38382350fb20bb448741b9837200b420b841b08320ffc3fe842d0662255c4a188dd127e25541f4831103d6169c2c48721108a21443dc82c90e550cc61f6842d0ffa06e4016841705da25644878977062208bc1c48331086910b60168417082a10b44a244358b124cca1d5c5a11b9506e60168417083206e446e82ed11c106e64a5802d0756105c0dc82ed12b106e61f685a103d600b420b841508360ffc35f8435037225bc4d183110c9110d61f689af12f20c4412b8291108d06e60168417082a06e4216c2ed12b906e62d081eb005a105c0dc8257108a21442c0853f12e10eae3fe802d082e2554176897683730c441f48648805b00b41e18435110a00b42fe85ef0e2619d411382251c42446470082a91215017e1d6842e805b2254338888504520074013822b00be0eac83783f1111a25141ec81ef11ba06e4016405f910a08a4115842d07b2017c21a442d885a0fd400a8027250205dc4068f60910b225421783db07e20fd444f89430fb202a446082270456089439f873b0df625544ab837b128a10342cf8591110a2154403872b114f1a5c2e147d9844e08943ec489f8ce2225202fc71300bd226e07d82da912b249c44a85fd0bde089c13386751f79225611285fd0bde19d47d7487d9122055c43e47fd8aae17bc00a80270c0226142a686c902fa1ff44518151139d1ff63fe8f5c911f0534469488b844e0074013822b037639240df48858f0241ec16a930491030e1c438487b87f621ce33991ca8cc325f41c689148527198414948719b9a48aa435d07b0f020fa416a9231201d21a6202840712092196113822b083e06d43768382904b20943b14861829e05444634843908621847b984851ed9218623d847f1edd210e7748ee708ee3baa417c3e72521209642787c90489207600a8027045608941a483470d8e05e2406c943111a053446047fd930a1afc4e742e1883a0a5417081ed07f60f6418d831d0416032c069802a8ff701d403e87bc8fc319c452347d9846a242a084c31506ea1c7402e810901b20d223e8d17d0dc11efe6c5820c8f6b0c541d0834a8f6716343d247af884620e23d1c18917e51e4e07e91b08eeb108c07d82128edb1384865474387ea1654923874320cd1d862db907d2122110a329c59d0a390086010801b0ca51d0e9a680170e5d1cf62cf87378b0e1cc63aa876284170a54105471f852a442c105c2db213a082c15b470b8b561cf420d87328ddf0f843d9801e8dc741dc2e3468d880e1a1e1ee85912521020602e81091c02020413f8e1c85671a343438118855f0abc15983d88d8b4854354879301221b6a00bc0b10096005a345d07d0cf70eec10143d18be20e8c18a85f30bce0f422bec6e90af908fe02c823e818716342e088070f02419410e814902aa02ac3a187690185051637081450439181e27a859d0a4d023e04788250c0d005e00b907e8477005c11d4655802e367a329c0172031193e00b8e1e8c6b005c5f74629802e26a230ec0171a0d180e00b8da88363005c0d845ff802e44722fdc0171bcd17d600b92cc8bdb005c39b45d3802e3a722e6c0170d89172e00b868a821f005c08745bf802e3bda2a5c0171c79146600b89648207005c0814101802e040214ec017053912ce00b8d8c8897005c7214449802e1bba221c0170c39036600b80d887a3005c48d4359802e1b8a193c01725f1057e00b815e82db005c0b642cb802e4a8a160c01710190a1600b82c082b3005c8a44119802e180a015c0170055002600486c0814b145c0ec90e680df38bc37e82cb088601bc25980a5089601741e183cb07a20dec1428e05023201b48c783471b82380470483271c5504660ac84d302321224224411987a20f2c1bd81191aa90a161428e2e859701bc25980a5089638bc1ea83cb07a21bf4384837b05b63814704805d07a20f0c1a4835918060b2c6d1435980ba0d647238ee11b760ca41658c00888701bc25980a5089638bc7028e0908861bf471543418b12167c1a040a59c5e01bc25985190caa0f0c1e5871b085e0294767874100ba0f441e1806f1c5e1c241a484b30baa155c2a1854d02b22abc61b8c350a6a3052238c4f5088b163495940a5879601bc1e1842f00ba0f447178709069201c48c7847100ba0f541e1871b0e82155c0528043056e111426b8e208a53012422c451987a20f2c32993371c7d1456853860a89370e1c91041d583aa126c70444d78ce2316a259ce2f0e223872040c71f010112b61c78f0889370ca4713447180ba11c471a8e4506563712238d12d06520cb46e44463a52e2f52224c69d1d89111e2f78672888b01741ea83c31e65075602e8e0080df1c547174045808a01bc0ea80a088870f2c1e886cb06f6308208bc40507c2162c08b81fa873f0e5414f4375802e107414a831505ae36c40f983d323f600ac580925284eb005c066884284a33dfc77d81c71ea5045613a81148417005c3128e6680073b1c0019130807f004c8b2403380663c0c1388fba80670a2c1398ef8802f00fc25680170ffa00ca085c3a1240100ce08580331391042e2ac8016806700fc085402581f6)) (q (ReplayFast.packedGroup 6 0x41433f80c3172206c4075837d04361b2c2cd8b251b9a21543938c40818730a420280c3182e2c9461f8591252e20bc61d854f156102061e180810786107438e871f016e15bc885829505b60364335805d03a24bf408281d5068a2c7a084c41d077a0c6c18e82cb0e3d04161fb8108818710142c485a10b820c0c5fb880720f62fcc98a8061020a30ec492892906624c341868c170cd628e417b80c318122c9406891fc8663041461d85890b421cc2082c1050aa62ac2194c78b20ee41ec402930d0d4a170a082c589080a10a42d083290b824cfc5f988071022308c3c087c9048a305c18a8331003a0f840828b2486630e140e48da720ca2c92194c6b50d8e305c12287c520f6394a115c3a304550abe02e82ae85c70f741cf42c587e21e4215fc4830afd0a7e1c5927c84970fcc218402180260082123c3a30925013623e804c8083185c0204177878e05da119c7390af908c630f9242843f087c125422b883a1732114c751057d089e21085f4844b0e8c22541f58e8a40ea0e7c619046105be1d7816e82ff0e9c8384179845614620bbc3d5096504166148405048a1d1460b402da4821f0a013c41b0e760b8a00ec8cb0b8100560168027002a00b411482250466472c15d906d07b60fec4dc8985016e23340bc8105080600740f480b7044e089410e877f0f0e213c843832306521ee41628fa4820b05e4466822512ee15140bf895c802b00544dc802d004f0fcc1bc4015805a17f42f7829f066200541c28105130a0e4c1ca8886802b0d3c00a83bb07fe472c335811e802b0d3c0e78229044a164400a866b1bf621343ac821d016e0adc1fb89850ee6091a00ac229044e0b740fa842902f200540138225057641b405b8177130a08743c3884f210e1ad496c9000869f17f42f7833190f623320e7c229044a0744466822507c2073c1848447066223620e7c225045207441848887071e0e5448e81cf12290a7e01685f7053e089411481d11199008e21283d8803b005400e802700464bfc2c589d8853f089411485f703a20cc418482271b9a0de414f878b07760fdc16d898501be1514300842d069d1806198822704560ea48af88d9126e060c52545f786120c34431454587c22202223d30f1b9a1f120e8c3fb03a100b601689470612242a1fec1830622453a1dac6111ce90de62fe85ef10e50d3e4758ae713550d3623984d885e30c4498942cd85e23d1c1668f408593143c89d427d89d24d7a119c5fd088d073e1fb83a3103906e61f7838d085505fe466858b130a089c00a8027044a06e40bf81c5029a20bc0bb8f4f1ea2101413388d882ff05fc29f81b9044e08ac0e786e908424c7c1d4837a839f05fc0e785531169073e4c288cd037221a40bc8429044a08cc3e281cf07521d044354233a516196c36583e1044e10ac1c282d507260dfc3c581830b8e23620dcc985119a08cc20f88650372073c13e86cb059222d4203928b0cb50b2634692fb269e27da152c80708d909f6113822b06f60e0c1c28183003e22d4136c14d0fa106e61198865083e26144668429044e08ac37482c906f60e0c1fe8385030609b440881b9039f1f143c092fb114506e62c583e1044a10ac1da8dcd0ef606e40a6846d0f52073c13e893084db1e1c97d81b98612221a0bfc5ef0c021b24466826d02fe262415281b9112241949a8878113161f14403879b0a3a25f42d0886511c90a9615288e5046625f420083e1069a10ac9aa836d0b3a265c3e6898a869b0a9447282330cc10a961f084050b424d542158385122a0bec1c6894306f225f20bfc027002a05fc94b82a5069908ce113822b075208ca1a6c58b037222a4832882f0f021014200880711f6268c236886513cd0a9694b82a5125a0e4c1a68393044a099c7d3434d844e08948028f6520390a9694b858b07c207a411283850752268c20092210622047c97f87c30f720a94438895084db17bc30086c9004e00540bf8179119a089c112899113d21afc0ab8f631ed23de449b839304da3dac3898f7682f3150c0bc429f8a8a05e2082c3f70209091e186885c82f30a7c3fe87390b56155c0bc8247069d05e600a8027044a155c2a6817906990d3e40e8015004e08ac112854d0e1e438a1a6c7050df20d3214fc5f70ffa0a7c1c28557103a0fdc46686ef0732242c18082e910c6243c92d838f11b20d3c48e46ef911a0bec44345f7853e155c45a8399127504161158225069204141a3434f8b4e101c2c883e1044e08ac6a6834f07761b2c74c434f844e08ac11285f6853f23341a7829e8bef0dfc1bd8183077608341a3878b028648721a7c7fd075e1ff4112834f13c10a7e3fe85f70c020a7c37a83a313c21ff44668225069f101c1f0859110c10a7e3fe8825119a0a7c1fb87fd0dde22d41a789f68ddf101c377434f935e062c3e8822b044a050c0a7834f0d8e27ba14fc7fd004e007441281bf119a0f844ea88670de221a414f895705f624ea14fc42b0f8621442c08897053e23aa433c879080e0f8421587c310a216044a2830110cd21e64ab830110f11bc62d687fd119a496c10b933507762784377c3e1045608942c887d90de21bba430c7d923361bba412c2270746222c1bf43798b121014113822b0b822fcc403818320f60de498683bb0cd6472a216c401080610b4198895c833320941da8198908f0c440cc480d8b12) (ReplayFast.packedGroup 6 0x149c0e4842a8a970c344374545884e0b8229ec7c9003d146621d84410ec61afc894450d891a489a259c1830f2512c622c8457001e4aba0c0c5a50926060483944af82b60dba00bc59507f641a400b9066895310ec220858f029e15ec88b44a7891a1fd429344a38b4a07ac220843f0f661fd42494497a4ca1592249c441087a0624293427d862a0e8c8ac827d2419086e080821a891f123c823847b209d123e24384812081123621f84410f4911d61f7837088a71d8c222884d0ac61f0428e425584ea095405a444b8b5a06c410b44498b3e16845f34447a5c639d2221c3fb040510c639d8642885b10b42188a9102ae2bda218c14d02a22db2216cb5115ba053c66f4015802a1d82040c0150101005e00a80168567005415943d1802a0f421eac0150e850dd600a837484eb005413a423b802a08ea1e1c0150ca90e7e00a8634873b005430e4379802a180a0d8c01503610dbe00a85fe86b300542fd4227802a089a1a7c0150bd90cf600a85d2845700541154331802a172a087c015021d0c9e00a85be85c300542a54103802a040a080c0150201089600a8224859700542244285802a110a13ec01506b109ce00a832682bf00540af416d802a05b2131c015059508fe00a82848233005408c402b802a00aa0ffc1fd03fe0eec11ec567042d005649382ff0029077e271935a8227214496440c38b3e023205dc41104f9026e208858904f90236274935a810f1624866876280ff0fdc14040718306455a031c4e91fdd016683b885123aa4a7c305403380661c4c78382711f8501561f184ac809b30bc5c6835f183d011e32b8087091900c603080ab0fb9000e2588ff300063f6c01884831fda11e41cf8fe4807b184c10b403189623fcc34e8ffb0d4e3fb426584b11fe600c43538fed092e3f9431980031fb6011c7828035007a488c7a4404789623fcc3538fed095e00c201ec03109623fcc0268ff7007a3fec02a8f050d3612bc7f6403d89623fcc7148e2b051609cc13f82891e0a3f047d88fd1008e026c131403180623c1401e805589620a2c7f9403d89623fcc02a803d078501560318fe500063f6c0188f05006a12c47f988230eca015402c8fec80ab000c7ed80311e0a00d4411876500c601547f2406380063f6c0188f05096246147f94059811a3d2426982e0807b000c7ed84b11fe618248b08659007a3f9202ac4c7047e3d2201ec4b11fe618bc1a7403180623f04038918f1ebe00f402a8fe509623fcc0018fdb26ce208486184531ffe1c24801403d89623fcc01e827f1f6100f60188fc100e212c47f98047007901560188fc100e212c47f9805504fe00f40238fb080ab00c47e0863b0a6601c48c98d7100aa3ec40238d7d018601fc07f800d021608f202ac0311f8201c48c78f5f1ae2464c31d853300aa3cf4021807f1fa248049094055800614f47ed403189623fcc13980551fca00c44208f4880ab12c41bc8ff28007000c02a84a91fe5015602a84a3078501568928002807b0a241ea400380063d24018c4b11fe61a9c7f6869d0661000e2588ff30062000c78284a70785000e018847500063ec42588ff304fe3d7c01e823f009a1d7c7fb90db0c461f2c15090b10739013625886a31fe500c60018fb109623fcc0188f0500b21a8c7fb87851e7a1f6c353869d09023fb47fd84c51fc900c602486a321ea3fda001c4b11fe63d7c3158003006e00c479e8f0500aa3f04031879d0fbe02ec7f2804d1fda129c19e40558c56015471480711aa6204c7fb864d0d323fea001c62b00aa38a40018f05022601c40ef88131fca19347fd90df08ea431479e8d530d323fda089c0031e0a12c47f98fc100c61e743ef80bb1fca01347f684a721bd000e315805509623fcc7af8113051610b40e681c71fa23e340018fc100c61e743b293491f69000e1b790c100f609743ea8fe5058618b42408002885b437c2168fe5091e0f0a216d0df08ea0a2c91d875d223601648d243d580fe3f421e1c6a71fd90e7e262839d8d3a3fea1bcc69d0d4e3fec2628fec869f13147fd433189963fea170c69b1ff5065e2c781570a19042610a82130ace19ea082c013001e06fa06cc13506b607240cb40c3808e4352040c1f105960f4a006c41d25fa0a5416d825901020b848858105021219fc06183d307b20fcc006925b08ca0364979833106f20d3c5568aa903aa2aca1bccb231652101c2c490fe869f16441a78c131836101c87f434f8b221a343b98c2f269e30b2198cc1d165631246238ab505634d3c97d41d5880e167c94e40d986ca003620e92fd052a0b6c12c81090102030c1e983d907e60b8488581050cfe00345c68c1316464a9c6188e311862036455684130b4e060c1be86cb0e5a21543c0922f0aa630aa06cc4130b4e16440a6933d0f9e46ec616400d81b24a9c20e92fd052a0b6c12c808105c22c9420e92fd052a0b6c885810504b2042433f81d5080a0d4c71892c71c462164945877f0f861e3c4898917043a1b8400f8e75015604d401b81c9073a018400641d58b22101420e92fd052a0b6c8858105183a4a5c4178c430aa62ad206cc41d25fa0a5416d825901020b848858105160e0a545c4841d25fa0b6c12c8109221619fc9538b99080e1a349458a990e561b642d18b948187107497e829505b609640848081059607c41ec83f30562033c06482e12216))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f431e841926ca02c410b83c3009e14cc7ea4181880200720b4c8cf00ee06044f18169034e27cc01389c0834f16240d389bf0e7605d48e688fe834f009c4dd41698302069c4ed816911ee093443741a78946069c0b488ff0666201c83d825705ea254c1bb8972834f1b9c87781a6835b1f0419941a785ea25aa0bac441087e07ac2d091da82c313f40d68161237105a62d0849680ef233c03b817502d221bc18689ba82d306044ed816910de07fc274859d088210fc1d281a711ed0e968df856726ca10ec21e8493083241f48488183033602c4253802b009e3a342638e8682d3059c0b48181074a05a40b281ff0876110421e843f0b3a476c705854b1c210e9628c89ea834f07ac480417580ee05d496e81a703ff06042c489da834f06044ed859d0ade15ca0cec19d034e09d20bac0770a4a07fc2c2855d0ac21624844817483ff07fc0ad8165028610ec22083a50a161fb43f9857302ce0604222851984a6264a222c16702b605940a1843d0c0e060c22281098a1a04221d2c18113d623f42868519103226944f886d3074907fe4e8818113b61674220843d0ae64b142bf87f50a4e060c0ff825311cd15fe21d84410fde142435f89868ae7033406388f706b21e4a292c52500ed152e24884588a4b16940c08525211216142b789da8a4b16940f5849702eb06044f581751325143607a850c8a334bcc2bd850d81de00aa222c44111fa1114473449783d610fc220858923b5084e21181010425094e2c6851882eb10ec220843f0b1a1afc24b4077830201dc458887f0b120604458859d088210f40ba86cb0a4a1d5c40481810b8222c20bac181116205d412983a5116d094e0c088b1087a11040ba85250fea167421d843f0f4a07ac75a8e9f0a96220a0bac175116e0604458859d0a1a15cc129457d87ea4c022b9c18322ee22da286c18111621674220843d0a4e129c3ab81eb1012220c2de824d09d2217a0bac1811162167421d8441087a1b4c44c81751156146444983f9074614340c186070fea1fbc285850902861ad4950450d862a0604458837d083e094e2b7888282eb0604458859d02ea224c286889d04a60e4c44442558af6107c2cb821320fa06ac2b9827504aa156a2bdc0f525dd15be220843f03d6476a286c181116205d444983e90b3a110421f84150a1a220c0f584130f7616fc42c884d100a1cac2b2c8a70e4514361fa8014874b1674220843d0a4a14343ab83b725a901de2b2818900ee22ec0c588c9083e39c2129c58904070f8c10140778a3e128c2ce856504a606240c580770ade10ec220843f0b120f8c8ed8203074a382c0e485171b7915be0c188f1133a107c8f3423b87ba0e54101c441087e00741db91da80ef0fd40c4818300ee419c2cb849311f901de0c488f70306062410183f5031646f403b823b26822692101c3f502e6012c47e8203083208f203bc183003601e403b856f02fa1e644d2456f887610f428b8fd48a9712442a54565894610f4220859d0a4e1d5c40492e88ab705b48c4425384a6128e0c089da84a7094c25185030a3e0e9227dc073255e448a1d2c181087610f470883a51c15128e2c385bf100a194a249c419047a46fa129c4a304a6241c0c089fb0b3a1634220843d0a32124c32989990d9620143f985270306062c4d8841f07ab0e8c90642538b1a0604220843d04a6240c2ce85190ca6239c40287f30a4e060c0c5824711d90e96248855a84a70e9412986cb0b1a14641ea8493888210f429290bf0ca50e9639d858d0a3210ec22083a50a161fbc403865307ab06041ea8992874b163428c8181088210f421f83a51302264c1f1859d0a3a476c4028811076e1fcc3e4856e874b0f542ce83a50a390f560c084fb049a21d21d2c441087a10fc40288110fe61f943e48527076e0ecc0c1818b039210ac123899c81ab092406a418187aa278c2bd81810e16106c1d28705256d0e96467854313ae0f5424985a50aca15f41d28189116d0e960c083d5092615942d2857d032626c420a81830afe163c0f4857b074a49141de85cb06f915f62bf858f03d2129a2b2c5a50afe163c0f481810b961c2a249c8f707aa278c0c0872f0aaa441c2a584cb0aca10f47ef43d5830215fc21d84410b9a168c1ea81e90b1e16fc3f684930afa1434285850903061b4c0a181570d6a4d3447687b111cd124e2e685a309250f562e685a30302233c1ea88f70927104c2498557114915ee39f81808acb060439f85650b0a1db22b2c1810e7e15544e384e1219615942bd45cb8d9614322bdc5cd0b2a172c0c089e30e161b2c273850d10de16942bd45cd8a86275a2b2c5950b96150c2b285a313ad15960c0857f0a8610ec220843f0aca1fc428585cd03064d342e988d51176155c0c4887e8ba715fc220843b087e15943f885090d6a142c0a18181029e055c2e9850d0da6155c44987b11131174e2a18557115917362bf85430afa23542ab814f1159172e0f488ce8b7f110421f85a30fc915fe2a689d08a1b110421e850c8a2317242ca91bf03da1c6c88384bf0a21124e0c4820d0f1a1d5c249457d8b46129a2bdc31f11ed06060c089ba894f110421e84a68a9720642698ea08303155c2a58181114a233c2a684a913a10606452854d13a2150c2bd89d7030223da2bdd2a90a86275c92d9299129a278c4b58e790b1a19c46e188548adf) (ReplayFast.packedGroup 6 0xd40fe80d300b605d4237915501423b8a02dc5bd0a7100d62e986e70a8e16c42dd84f126861d2403680031f0a172c7808fd70e121c4438a803500b63fac7f48fc9090e0a34047406da32a11bc03688490a710a061d1828080af11e49b884671d023d6402b918f1e010c9e24983268503108437983fb03da423c140920d052e06dc0d7802a8707144c1c145fda0f617f22e9c5d314fe17fc2c484a5100e41ec300c40721fe1a6498645ff8ba629c22feca290ec6287a229ca0b150229940a88a8108a629921c1c315070517ee203824484531e8411445f78e121c541a545f58dee1bfc1a5433980ba0ce22f7cf2d057e253c81e4273819609ca10dc4230435123e0a8845286a3123c1a8427381a609ca2f6c56b0169023e0e5808e835306a4085449b87ba126a182c0cb0609177e2ef88068bc701cc952457790a2182c83b85c7101a4c3480586a90c1a15dc00545dfa0f6176e687876319a5174e27485bb0b9b1d042e5d3091fdd16fe050911500da08522dec56920cd0aee15b82bb0c3249522d9c38b108d05860b0908f067a124e08181b304e6056424943ab8b421d6c1d5453d86b60d7a269c01b001e05f2182c0d30055092e2ac84f084270e8c90040858b6629ec042830b060a2fea042ca7b010a0c2c62240858426021453d824b14f60be41858c0a85670f8c16a930e842729ec18684d314f50406403881105aa14f201ec423052a0fec2c7803d042604041ac90e120f900f60cd815b0079070615981c08b6b17ac8d745b38aae02122c7c3fb264d0d8e5dc86bf17c5087e10f83628aff0ec48d6457384c2429c3b14561819615a41b783590281092e2c483b1082e0fcc1259287086e1cec5f585610adf42a4403870c8ac32c5c2488b80879b1e041e6427d87ee07bc18a81a3083e4bcc6f8839f04f9157620c852705c1152e3388c7e8a4f05940699364823b1b0441885088063101408e4005800a00c20a2c0050289149600286ea843f001410f4519800a1d4a005c0050015144600287e68a17001441a4509800a1fa227ec0050e9d021627e808480970fec02544fd861a29ea042cafb1a2201ac2aa806b14f613f40428d2289fb1cfc72744d3861630b2254d2250e9220a2253c3f90095128e2c88772802b0fec00a4497871e462a0d6c257035a2132249c4bb21b1070637b8c9e80d701ac10c8cbd14f6070417a8d10891b0c4452041c19a6a070410c806a838301ac0e085b924661cec38280a8838329ec2748d37197a1624014411788224ca2035cd3514f60c34035409f871e356a035ca7b00d6045c04f81c10b42162457784e90b86201483b910f17e233d2222c5a1011907065e68aa30d2243bc0e08bf1178a1bfc37d838f1f9e1a747e5411d88022f1204fca7b061a29ec0358117023a2fac2c48d1f15de104c3a08e2d1c5e13a404693590b8643f426e8c7301be201440386cb0cfe41dc3c0907b23aa39ac0c18cf5185a428416b808304b2335c78392fb0ec6027c5b386151a2d04761868bcc822f29ec5ee830d08a232c2088c1170222047456a406b9a6a111495c8bdd0b4229ec222806b16061624274808d06d22b0a035c44517ba29ec24691ad074e16242498d0909d201aa249c589092313a41b4448d8b4229ec0468c7e889742a4403444594f6111465e845114f5111617c8baa863b106c39d92bc855f0c542f0420ba13a0adc105831d055d110639d91cc887f4b2c12e807b237910f692f859503da1c6c2d591070e16467425f85112582160a058c4230f5e085c0cd81008097165492390670096107c22580b1107110ee39d9280847b423c84492c502ce15a40658359047a0f140a0836e821f16d408743c380261402087c7330dbe043a083c3af020d06fe03d81be876f11d41d9c6990ef10e96030836581ce0d763c0800507de164437081fb026a00dc9044333882607ac83b885106ba1ee2196c5910efe21141558dfa84a70eb48db423b8776388a102c78b10aa182c8ea86cb0306035a101c73f24e507fe13a932482eb094c64f4005840a278c19989d1000a07fc45281750f9a0cb2002c005065a0fbc2a4823b0946001444e90fb029e080a199c53f065b05d411d80050946162c0f48441087e275c4dd859d0fca20142e182f709d225ac1b2886e84a7134c075417582ea23da11dc253094600142c58441087e07a48ed859d066608ea129c23b000a128c2c581e9065a123440382530b850cb619684a2866705d401388fe865b167401389d684a7128c18f84e910dd05d600284a30b1605d211dc9e3040b128c2cf80050b16110421f81e923b5080e3c187f1066507fe254800483eb1ad43da41a787c2064c2d287be82d3168c8c5407787f60344102400580ee233c0b484a313ae00142a488a481270fec941400593ae16242cf843b088210f421f8175000a476c2e083b3100e41ec3908e0b1c2212440fa90df1bfa44940d38dbd065a239a002c09304a6140c2c4859f088210fc8ed81ff028600144c083f9087610f47058e1103fa124491240058b12110421d859f0b82201c3f7850910221f2421f91db076e0ad428180050bbe080c3cd83990d8a382c90f8dfc812726ec2c48441087e167c8ed83b30b82201c83d872110221f241db82b50bc6177c2ed823b0f36024c3604333887611042c3850a83ff10ec22085870c1e14720d3c5b30876)) (q (ReplayFast.packedGroup 6 0x9c66044938052018c567831f174e16bc99f8493194116be20984ed0169124e18f8ba70b42124c9ad8c510b330fcc9a040638b1215dc014831f00c6009c5f040638052009c2bb831f1f7e06dc0c18415074e1bb490680628aef162414043d3992a1dcc5a240718b3e170c40290770b5e4b9487e91d50af201c2014c02907a6151c29cc2f7092514be2718bd2859f0724167452d871e12be1cc8c2288d3138c5b541598a8e11a203ac15900e9069e20581a683ff004c0ff434382ca12ba023c4e7008d06661ca819881b31a9406c433986860ce227dc0070109125624a84fa863b0fc418e43d1883a0f42292c3e10fb1133e20287be837310040dc4115838a04521bac3f706e912662718d268927138c65a446f88061004650446989c62bd2233c007148d01462c4805088a7162c1f0801c8887168489043d38052151c1a9c4e31a190a1e0a687ce841b334c2478d0e816b4c5487f80df050d00a605a851f06a600a41e98589041a110c2298589268a1de431b85a10b86201483b910f100e41ec28f853f12d232ec9868e530cbe1aec35485252671114e2c485a10b8620443e4900b0732303a221c589175e101c2cf83e30b8620443e4842b07322e1a106cad71536101c2cf877915aa170c4028807102241dc83d87c9041a01842bb43d3805232b21e6c3f70656007a014c2f700510eae1f0906503924c3a014c0290a7e4682014c0291a2a0d4e1a983ab0b4210141e685890b86201440890770f9208340c18acf09320914650824719290f3617b835287570d4c05a839b85ee2e9a1a9ccad0b1202d41a98bcb081e16842e18805100e41dc83d820d0306091c29f85da86a716241a985a10b86201483b835b95d6443c6784353816a2f2a127c4ed1c71018e29f8062816b02d41a980fd08ca0d6c2c4824d159e3304650859f049e1e6a1adc2f706a732b405a824d0b1200a468a432b870a0a3208ec6a902390c9e0a78cd4857313b475c417187f205c40fe42b794fe0ace3428a5684e341f41e385ed0d1502d600382e680a30f8c00e400780a202d42bf800680a314fc02840018002397c1e94051800e02d41298271000e02d420b829500a21624229859f05661704402880722fe17f2159c21901690a3683d828c850f19fc71c40b58a9202d2138c027000d0286050901f04e23c72050c287014102d605a806c851b4a341e640b58a8e02d2140c6850ed502d602880070b12009c1f980a705024d0405a80330e22353a140ca37145e28fc271802884f301041304273a1be188415c42658cc61904349422981c6038427e41b795fe2f8499f8d0480c734cc675848f15fd01462dd854709e20144031411b9e0e3cfc08d8fee80a3001c38a91ad00a1019e0e58ee480a3001c2a387150e2201442a480a7004e16ec2789343227a019a0dad08716ed019e274806682fb179c8e741758bd617cc32e4111a0ee201440040678b12019a076c0d920a21a7482c40d98d321a8c82940b5a1924b2c94d825d25a2398a050c26f1e29019e03383ab1811024615e8625056d023e12c81b7232101d601583050169015e37e853880a3001c20c83f30e2a10ba003c05114e2001c2dd84e90b95001e8e392db000d01069a988588023147485e85d8800f014453885bb0e82151c27485bb09e21b9c001872500a2001c19080110542147c29f87090e2a1c442e282291fd63fa44038fd70d5218c43c086d7106e20ec86190db105a1f7c020919f00ae3eac3708fdf1ba201d4591405180220c3400383210a3e16ec29f854700a213c49a182290dfa1c2438a87110b8a3fac7eb80031f923fa440386a90c621e04047882b1066446c04890dd00ae1b6c7ef835b0a663e12047d19f20ca285a03acd711a9d01b62a3805080cf2e9c05d8be080cb162c088405b900e20443e482b2800f14fc00340518b764d0c89b40078a92151c00385bb26861732003c54700a2444400887150e121bcc001851f0e4a0d4c2ee883d0f6e46642c4817b00b616ec9a184f11eb23e147f58fc903920cac06c80070736018451e405ba2221c4437980030a3e1c941a985dd10761f7c2d78e4b0e3614cc29685bb268613c42cc8e171fd23f7c2c18631099e11a40328f4280a3151c00885bb0dce000c0bd934309e23fbc7ac842d0b32014438887090e2a016c7f58fc91f0a0d6c903405ba2ce116429991150bdd014670b871b1032327c8bb84cf0a5d008e38d8295004500462a4853f0022174c39285bb0a3e1b9c96d80030a8e13c49a18f851fde1c2438887151fd63fa47e486a90c621b5c41e883b0f3e1f7c03385e51f7235c47ef404580ea4342008c5470ba6004496d805b030616ec022853300a213c49a187491fbe3c047eb85c508f6201453786e31449014609b92db0b6221dc2138939036a06cc193871504ca05c40288279146a27fc5188a3b145a066202dc5470b76016c1fd84f10ff614cc0fe87bd04e64552008c53f0021016e1fd90668023152400840358b422a52008c5d3006a151c96d83fb0b7614cc00884f103fa09cc83387fb22aa1ef2008c0350a66174c2a392db0b760114008922509e24d0c7808fd71fbe11ec0764011826e14cc2a392db0b76016c22184f10ff61ef48688011050205f202dc045026e14cc96d85bb084e24e4193805309d213c42f780ec806b174c96d86e70b620fec2dd854709e2) (ReplayFast.packedGroup 6 0x2dc632866b216a32820e8c01f036209b40df880720f6201442881ef04c2095c1d381d107e20abc59b82251689074683d82570f0207448d683d284db021418f8d110076086465e41b18b1206c4136808f037e201c83d82ad0c022f2a156c08f037e2014428880720f6095c5cf83fb0b024d045e1426d803e09b46888309187909b600f81b117ba09b499f8d0084db0fd41d387d7187a0bcc65e41b18b1209b40d8808f037e201440388510f0241ec2c081dd21262f0c15e8b9e84db162400f8b7317ba0b3c1368d10850b167c3bf87810f0e2144403884f0aca4b1a136c3ef055a0d04342854b247232f212ac083188108fe00a85da84370f345b141b196ee023c58a416d87ea498a077c57b04aa03bc142855b02da0ef40668275036213e20cac78f10b20652069c38b04d9032e06980cb0362086a0dfc59d0b8103ee1fd80d1047d03ae21381ef0e360a546d880fb05ae03ac0df82da867707bc03f83a30472362219cc70508a908fe8bb8819020a08fc0fe431987e649da165d07b0f02395a11cc71b07ee1fac14b8421062a07bc6f88239046e0b2c0d88c9f070603aa169cc0f05d22ffa168cc6d05d232a205ac4230169005620f8014857b0fdc157c3a3055d084e0c58082841b007c04241d7874e46b2091c41901a21d1c9b28567086e42440eb821682330fd49a040f78cfe127a05ac0fb21da1dd204bc0f9012d023e20987a280e3103c3d1401f803e01c4036caeb06122ac2014c22507ae124a00fc02925b6007a034c30d14f1007e03885bb0e8201b401492db003e02d4014806901ee023c08c83e30426167c106838f0245083621587c30f8a41dc83d82570b95023e234808f041a01a408c8589057a0e641ca8c16857b167c00e421382322f84682809f8b42027a0d7c39505a50466203840517c1023e376841d03da0fe41d183d1062a0c64109808f0dba04640d7822b22b24634015834905360ce207bc029003e01a407b8d7f0d12058a07bc029003e02d4038829501a20fec15e866b0b761d041ad829501a20fec15e81630cc617c407b805d03da107437682d707b242b42d8833b05a21c642a391a286b7074c29687fe849f0e3c611420d87be0f7462d41d3880210145e14159880a027a05ac071016a001c6378a710052023496d859f1a2902d60388029016a00a4038801f0b4205641ad9077100a147423041598b12056463781b384ae41ec221415983da08942d8820c816b01a45e540818b124cfc678401f889a007c0408a17000e0c0459b4081803e113401482cf0432001c5138301173d007e014844d0102108c07d8465229a06cc00f8b5b071e093c0e98b3702b202d43e2401f80520204226801f08ce4b6c234c3031905119e21180fb229a06cc232824e803f11340408029084603ec8a681b308ca093c2cf83e10b16007c2e1859f07c20c0c34f849718c9020622680290102119c96d8b7688cf0b3c96d8be0859f0f842c585a1080a170400e82cf17e50206040844d07570c245924081889a0f842c58071005202041d5801f09490eae0148071089a0204203858b105e1c9425283ab0b5d02062dd87250e82101c2c5882f0dda02042f48ff909ae0e8c7e9839906062fda040c58b0e4a0204252444d80e22d8c014844d0b3e0044230c53f1a1d113696d8d14879b1dcc669401f900e20443c087c9003e0e3c63282ab06810b4e1c78cce849f0a5433440818102101c417880710220b4c3e483cd176d020620e829516c62f2c8bf8e850efe09643b98081044a334a0e9c3df07c22cda0acd22102470c0c63240b5a0f6095a038c071004e2bfc2cf80b5000e28240468abe816b01c40ac8071005201a45508589004e2bfc2cf836926b62afa041c0830722074a038c029043201c4013824f000e29fc5f08445190501c612780070b3e01c45cf808d144d01c612780b50b1213a420981eb0b3e001c28f85bb21fa137401a80710b8619fc341868101be118423588071016206c3f184b7267e2fcc3d281850d561b6c41b84f7011a252463c850b089a122a05ac5890826048c27080b52685048e0918466849f00a420b8027049e2f84234802716ee16242d085c10b42201440390770f02443c97d8d050a6233aa127c029049e105c234c4370e2a431a127c24f162a167c008853f17b5093e014841701fe16242e984e3088641ec156867f2216093c63c909308d1174e2e985890b3e170c1b48805100e41dc83d910f0b96424c5ad45d38b12167c1d39241100a17022e6d0bb04ad172e5cf910f18c916f650b877314c1077658a8773176d07460ee8b36812f025c0984173883a45120b1c3fb01a2427433983fb052a034404840f7852a0742078c17302c603c407b802a841710740f683fb052a0344105910a8b630fec14a80d10c2a0744947909c8b5f20443e48807079a007c1c78bb089270e8c1ba43ab8b422014403881120ee1e043e4910f0926171c1d5900b07322c82249c29519f22d648bf83d5877642a2169c41d100a201c40890770f5a1e043e482d3080a171c122818307560f545ab42d38f022da43b990a907ee336a127c0ff049d035633f863e8187061c2058286817f07a416980be80c70e4406a4029892600a42d780630926295c00380c318a1124e2c4806300520a0401382f914fd07763b98c5a8237077408d40638b1200a403184930b5f))) (q (q (ReplayFast.packedGroup 6 0x4d40aa800483cb169c93840b583a6026405a402d805a10aa084c7412351009614a802480eb03442868109034201d20eec0f90055074e1b38793078e066c0d0835904c603ca0dfc311070e4c4a05ac79301fa066c0d082630251009601280b4836f025401541b5862a471204bc4ed012d06c60ae816b005506ae3578962833f0c240cac2f71819060614b80f282e3088411187b8829f0fbc1f68a8682970fa41f78a8a828b1a1419f412f85ee0bb455e411b950a0e4c54540fb81f60e343fc40fb95560e4c56c40eba55a402a06ec19512c5034e1df829b1ac502ce71d92b0813f0e1c0d3408389de03f40974081951e2bb40ab8ada80e301c4566830d140101c617b82f9140d01b657e806d00e217a439f807f904e2afa038c73f00e201fc55083f308322ac49448acf08664d34397808115fe1a147fe85131f8609249398ae481032ac4883870b0a260dcc7e1824915c901fe39f8a0900fe01ac944808115fd01fe5048a9300fe2bfc91c80819abe2b3a03fc2071412441c9448acf01ca3d2c89a84cb023501c60cf929915fe2a4c0388acf00fe0c7c550407fa592215442c84ef0f021e3c223821c80e34a64549819f15fe496c91c8aa080d71c2c2d591070e3607b42ca843d233a12fc970405d826a0512018c303157d008617b8ace802b095c62840098012018c2dd801f00d600542c481bf101220443be87c901021e6c53882131851002601080150022007c031800900620fe438d84270b7203ec8bb9091103226b4082864f0c520de405980dd0bea327a018c0310b3a01c40e9805d00a30e3c028405d978616243d140319a0234445ee803107c6027a004c07f0b12018c00a81bf100a204483b87c9010601740c581bf10221f24403907b0f0220143d5810d00420c84008801f0f362d8c4db9351043a1b846fd9087029618340db86710cda03ac65680091851017600a806300fe16240df880520ee20443e48083100e41ec3c0859d19e22d6c98684af00420054008801f00ba114a041c07101de171c3cd8bc280ff018c008801f16e60934069406380420c74008405d88de0aac0758c648043007c02e80850b3a005403f8021199e334c2c483e300c50086042808103160e2c010849b0f8e1f040a74021810a16240108a71037e20243be91f70aa23432040ccf1061a29a203fc07f0022110400f805d010a005400881bd01de020439d808307160ce47c94083978629a42c48a5b2572328203fc05d002a007c2dd806b0b1206fc40387810b7a16240df88090efa01fc667818b0106305a03fc589037e20243be82b116b6062c0418b2480c706bc0c0405d80ba0934008405d802a007c0de801100c60204077805d00e2074c0d7807e81df062c0c48bc28103333c40f8bb680ff16741ee8589003901c60408bca80c734045ee8ce707d2061c1c585a1099e344402ec73b1f1d00866888cd30a6a343a00ac01f0022018c010801500e202142c481bf100e41ec02e807f261a19c40ee405d80c6008400a8589003e01740088071010a06fc403907b00fe06da038d1770af620640d5827502e21432011c4e914ad005602e802100c6004400f8071002a16240df8807102241ec3e485db004616e40f282f703610056077814f100e204483d87c9002a008e01180cb8b124c32011c1b50cd6008c18687e0804716e40f683fb0046427418d80ca836b06d410dc2f7192906d61228403061a295a00ac14f100e41ec00a81b680e3021467380ef091e34ba010c071062a018c1fc8011003e1ba412386a1074601ec0dd915d00424564361834e829f16240df40718b12007c0088063029e15f40df880720f6095c0388bb717962e7c29a82f704362f6c2d88ba680e306fc402907700222fc4038414f8afa34445ee8ce70b120f8c20285a1072a0072091c12316a605445b84123829a053c67240d39a220b3c5ee406380ba018c1d58b6280c7162400f801100ba018c0df80d30246201c83d81b5036e201c83d909303bb0c245fb41b784ae31ba0dac31504720fdc16541238b12007c008805d00c606fc40387810ee6334c17b8bf107a5034e2c4801f0022017403181bf100e1e043b9907b100a41dc0698dfb0ce20abc1fb8b9f20e631ba038d07300e232b2069ccd320e60772031c5891a222dcc1678bdd00c6339c03f830318fd01fe1d1831503de0cec03f82991bda1b0c11340639a2220bc2018bf119790176857801180ba004468a83091881004600f805d1a6e08fc682818b0b1206fc0db8807101241ec3be825719060044091825514fd00462c481bf100e41ec12b8c8310121df43c088050f56062c2ce89df16ee06d400886e1043a37ec069814b016e19ac337866d216a310466082130013018c36886d5001108fe00f805d1a6e16240df88070f0241ec08c8b77036a1b843b986b502861ec4675421b85c607461868a26836332ec29a8c9480bb16240d8801f04da06fc402880710a241ec2c0805d03a2086c0df880510a2201c83d826103de095c3008c6f195a089411f41d1803e06c413681bf100a21442c081d104c2086465041d18232017600f81b104da06fc40288510b02201c83d81d100ba086e3008cf080bb41ec3c081ef04c2095c3008b63043632b4637831505ae0fdc02e82ca83a3007c0d8826d037e20144288581100e41ec3c081d116b608748498dfb04c2) (ReplayFast.packedGroup 6 0xbe62c483ef05f1074e004801f0672074a1bcc58b15250a76361829c84571b7411540678392019a1b9cabb0b022b1a122c24515e50dbe1f5858b03f10d9e2748a0886bf0c8410c834886b70de40fe434b8bd6179c37a434981960d24004831d0b120a0457f43498196002417b8aea86732b947538afe84f3002457c424b883615b211ec0cb01b608f419c8bdd0692074c851841b049616242d0832904f234da1a4c0cb06720bb463f433d8672074a195c5cd0b810ca61408b7685f30a140fc42db813206da14cc3c51b0d0a360d68a0c8497127427d423d8672032c17b8d1083a7002457d41a18b12296c53841458ce20fb40a240f78b16103c2d08bf3262a170403080e7100e41ec849835c8197325400ac33b01b6032c0e9801507e20ebc2c48cc10b3e03dc24e8b45051a448207bcba71982162400a83f109f603dc0d08205855e08120d0cea70342294207bc4fb1d4e104c2dd8bf3262a43fc15a818301be19fc36580d716824224125849e802b2e9c00a85a1008203dc9638c5107de08f434b8340847b16849ad40f798b2077c2ac8cb8802b162411e90891982104c00a84e1262a43fc06f80f6847b2cb45a6867107da0d0200ac5a10b12170c403907b0029074e18e80ca837313a40cd41798d3e1a9419f40cb8676032c656817903a606e42a9823c837306e40e9c49d05320c2458e41b9875e13ec16d8653062a0a64403907b101a1ad43bb8b1d060e28420bcc1b901b60cec0658cad175e167c1d781d3093a05e458541d3861a28720dcc33b01b6032c5d38cad05f206e40e942f98b42162412381830652171a0e9c309180506e60e9849d0b422d149aa81b918110b6e27d84050b122fcc0c9934a83a713ec2c481d285970ca44b1423d861a29620e9c40517e6060c0c98247269505e61fb82cb25d1032e19d855306560cec06d81790195067618a83f902ce4b140ce823e8197074c2c482db0a920be4329880720f608f406541d38b42074a195c0db174a0c0c5cd4179974e32b420285890a920be40bc830ba00e091a17cc30318a90b6e1818c528427162c20285a1100a201c83b87810b8e083c832821323ad05e65f9819302f10a661fb84050b4216242e084530656201a02ec06100ba07e2130c58b0b0e2d1a0e9c5890eaa074a11ec2570d321a943bc8c5883a7095c627417982f232720cdc19306bd05e61818c4c82d7019454440db82d6036c0cd817901b605ac0e98c93149e18e464b859d047a0fcc14c8b3f0b16098464d84e90b862014428858105b50a6606d816b02f2074c649855d047b05ac06d817903a6293c625823d167e0a64976423d81b605ac0bc81d30436324a0e9cf0f195906862c4859d09d2170c402885119821604650417982d6036c0bc819b863e32b20bcc0db0342036c1a4831d01b605ac529830b1809036e06d831f03a5036e06d817905e628c20bcc1790336036c0b5823d19a609f61f982618e764a4a11ec0db013633aa0bcc0db02f1086e1d882a483a7036c0b58cd28337036c0048ade82f30be41768a42820f4ccc8438b2e81eb08d48f48d4e81b7036c213836702f2036c08380f482f3036c07a914b05cd03d606d831d01e905760d68b3081eb05ac1ac40f3a3f21b9206dc16b0436057418f8d150a924bd41d780f503de16ec2a980fd0b6e0d9c3c981d3078a0eec1e5819b02f2138407991fb01b612ec26d91730a0236aa0bcd1a124f609820aec21b1e1e086c0b5815d14ea13a411e83af0b16258463b800725ea170c6ed880682bb0d2c003808504fa08f419e8a6704c21b4c42b875710aa41ec003808507ee0ebc2a9908714e61ad43c48db7030605e40ae434b847a0cf4522883f04c10cf62c580ba847b3c3c11e8b6282bb0d2c0ae833c847b08f4173434f900a21442c08cf08437086c0b5834f06b30024575434f875a002454982a5883210da13ac257141d086e10d816b00220c7c57542458b022b8a11bc2571579086e00883350b1602ec50441ff8a1214443b8874d23b505ae0b5821a83430024564412b81fa16dc1b387930776066c0d0827503fe09c41b7407581261d1c2c7815b0ad601d2079c367078e1e4c09580f3048905ae0b5831b06720cec07a82370aa609341528b4916822d1c5a686d30b02215c3ab84b30f110a961d784290b761d041b381d3078a0eec2f48ff90a961784152434980222b3a19dc009159d0ce62a4801e853342ac12b4237883e0c541d0865082d70c6c1268299063605ac19c41d387ee0d9c0e983c5265905ae1fb836703a60f140b58237075e0d1a19cc03b066b002457f429986360a6419a80f5a1124b1406680c701e90cd618d829906ce06941e283bb05d200ec59e8c8d075e05bc2ce85e11912201c28e4299801200ec14c42bd8a463f9a0e0c6d30b021fdc3c441079032109c1d782bd05c20e7c6db81070d86070218dc30d05bb0bdc1848a2e85371f3414d42db9e263242165c28d100d0af6213810f020e05ac2a242ad9502160453542ab90a2160467f429b8b3a021214cc303158d01462ce840100a105de0bb82dc852f1d8c35f8157066904de09b914084db0c246244263833e32cc1798c2e84ab03fc19882de81eb0d642b48567042e08541e280f50a1a0e740a0424581320d6211fd18103cd08e642a878b0769089e17d82e91819088e33e91e90251088608b88548427)) (q (ReplayFast.packedGroup 6 0x2fc3e680ba817f086406d80cd02de021205dc0bb02ce02fc31c8219022e06742cf81a325d631c20d1c30118f906760d98d1a822f086405f86390176033452c8a4905d229ca05fc167017603340ce821901b6045c05f8d33010a10642db821703063c4c0d18c67062216048a782d510a9068e97682ab0efd02fe06d83e70b16346c6578c7125ea104414892ed017e1dfc187831110a233cc39481a3083e0ea492641178432036c0b381e90176033452c8a7b022e29220cec0bb019a02140ce81a506020bd462941b399120ba466341a5833a02ec0668a5905d229220cec0bb001606740d2830118ba06342688c66834b0c04644419d817603340058a8114c606342688a6a82cf2dc405dc0bb04324a5c06d40bb82ce08642c380cd033a18e45a18a1501762da20cec21901b61cf45c0816f8d9e194a0b3c2190852033417582f714210336126836102de08640b3831f034a036c0668c8519860ba468b40cd83d206740668d1a833b34cc67f818d8b0241ac24d416f8432036c0b38b7d06c22d740b781a516f105be2c0885b0f92126c0c641678432036c0b3922f0f021f14403816f0ca6036c2c381b3033a42142cd85c083674bdc06d849b094a0b420cec49b194a0ba46344167863e08640d2836102ce2dca066c21906c232bc67980cd1d59063618f8b6482df0c7c0b781a51a2105be68a83610f26060c0e08cf082cf1e4c0c18b7703822cc45a082e916b1045e7898a8114d608841564113a5ee0212066cc71022e33ca063c59d03bd0136402880710a241ec12b83728017162402683210016078411e404d809a0c8400580db173d01360a7816f1bea0134063819d03650136063819d0642053c0b7816707f2002c00a840f047a167428f8a5b17e617040c9880720f60ba4066845f031a0132066ca6703ea10d2063c0c7033a0c840058015081e08f45f98183048e079a063c321029e05bc0b383f90016005420783af047a167452d8bf30b82060c4028113258a08fc06380cd01e60c5c0db4113822629320cec321029e05bc0058015075e24bc0da82ed033907862ce832a82df16240b741b38642002c00a840f047a2fcc0c18193048e0ba4678416f8642002c11e859d0b82201c83d82570642002c00a840f03660c2c0d9816f0642002c00a840f029e0ebc11e859d0b82084c0f082ef05a5084e4038805062a2ccc63b823b055d05be18a8321029e0ebc005823d07e205bc19a841507e20c5440288071c460abc59e41b3833a0c840058015047a06cc0f3c40f17e6064c17b8c62836745ac0a7419d8642002c11e8015081e37541408c6c82bb18ec26f405da0ee07ac107817100b9002e0a785530432002c0ae8303173d05760a7821900160572085c59f17c103ce80381e6809b34440268cf90147102c6ea404d9d4e0d3c3298cf28017053c005804d0366028c1818c7f18ca053c84485850b420b2a051c16707f207b418a841d04561ed2026c5bb029e086400583af02ce0fe46fa80a325864b142a4819d018e03346bd83170c9e02540f3818301e61564026826b184d028e0a7800b1bea028c4978549010a042c2d085c1100a41dc4b18cf08217109438d83af02ce0fe40f6831507a21ed48ac829c8147053c00582191bea16840d980850216028c2e682058ca6170c2748a728217002c0428219029e028c63b8413056a3a9c5f986cb0216318a051c3af02ce4d948f2923d036a450c0218559014506ce2a4814e831b0e840ce415da5862f2a085c1830215002e0ae800b04322e7a005c15d166e002c2c482c30642053c0e2818d035310141f785a103d6170451e8bf3100e1e042ba821300b906360ae814f258631ba0aec0470432053c96183031795011e2c481b28017081402385a10b1217044029077029e0434005815d167a104c15a91d50d96060c0858b3103261524042415d8b4217044029077021a4b6c042896317e20572005c205008e16842c485c1100e20140a7810d075e01941af800b010a063418a8531083a388c63b418d8b421704402907712c6201c83d8c6d09d211d484383ef0c1a02ba005c35f008e01941028589029e0ebc161851f03520a341f885a10b82201c83d8781100a41dc0a781c5210e37ec1f7821d0bc2183405e80b9061e06346368c6708260ad487f8e7523aa1adc071800a831b16842e08807100a07ac2058bf3262a15d43dc818d04520a4a1afc04700ca08142d085890b82201483b810d25b602144b192b917e2318a146c5bb0e8231dc6318fd309d214f487e4205888a011e086804683531bb40d440478432011c1468b08808f16244b0814f04322e8427485c5100e202c3c0907b0fc61b841028507170a011c2ac8b9c867347540028e74866b11b43298b38840b421c9998b088387064c26740f38386081403d80f2840b458c6a7807b03861f5400991fe829f053c19083490052053c1908349040a4a9c004835f03a62a82102c14f06420d24014814f09f61674004835f06ce16242e1880520ee2a844b18ae4815f07ac2e0880520ee201c20990ff056a39d48ea85750cbe18dc36685210a22476c057874c829f053c004803115d5053e18e814f0e8a0d7c19e820506420d2420b83ad00122bfc19c83151c4620143298278840b0024550414f86be002418e801f15420cd41f8814f07062b0c5438ea7040a2aea1c1c6710681) (ReplayFast.packedGroup 6 0x23c2fd8b10804300dc19e803b0042002401b814f15be05bc57c873b00622a4c3d385e900fd00c600480370076008401892b9159d00c60048037114200c408680f6807700dc19e8037029e002456f8009006e2bfc010804700ba0fd40cb9341007501760108031001200dc0868a93018248e455f4047801200dc57f8037001200c45678021008e2a4c08c81d2808f00c401b800902aa0434450868525920514718885503220d940e1403b870a00c4004803715fe0bc45724021801200dc5758037029e002456f803700120084018803b0b420f7419e811717e22b92010c0370012008201dc03700122bfc01b800915d605e4018c03700122a8418f803700122a8410c8031006e00240978ace806300c43d38046806300dc0048aa1006e053c004803b15be00dc0048aeb00ba002401b803080bb0ddc01b800915260a0c33f805c8077002401b803b006e00245758037033a0024549833d001200dc2ce806109c64a5c57a855104f101860048acf0b86100c0fc405d83aa2bfa023c0370222007c04984d301fa214c3c9403b8222036c54e4037800a00941d8803b0b16011c02e803708850176012800507e6017401d804709c20ec421783ff03ea04c202ec0470b42009400283b10076162c2e1880700ba00de3c083f3085e0f146e6821d0bc2495c01b405d808e168401d858b004a00142e188070f020fcc1d8842f07fe00d406f80f303ee04a2023c025000a15641f9843b01464a1c01d8553020e001401283f30876028c94385530a5e00ec5f08047108a213442887c10f2a44245d440478b160a040d94037816e47c2012c005008e00dc012803b0b164a9c07f805d013a13b409680b707de08741428d1480bb001402392a7052a00dc01285a10076162c1a985c31a2a201c1ea81dc808f043401d8025006e32b44db80f6806f009401b8559000a4a9c16185a10076162c0e2810d01f2170c0bc8498806f009401b85590a7100de202803b07c216842c581e9038a043456a85c3100a201c40890770f0241ec3e485c723ae419488f8061026a00dc05580f9058e011c843805d02e21ee435b84fd06aa0c4a07cc4050b1607e40d44025804a001405a8bca804b15640028213254e02d40858005042602d42978553007603fc953858b0b86201c01280f9080e137433f83d52215084e00280b51796001405a839a820f16742cf8449020e4a5c5de402580760014012929706122e4a107c4030b1607e42e141f581be07d20fcc3e7100e295440841f58b42162c10780350f1613843c08d97026507762cf858b0c8903e66fc8bbc810f0e841ba403b807600141f98087058203440fe85270252056c06481dc810f00ec21d80870b120ca2043cb45000a15fc01dc03b000a01d606883fb03fa056c2c782c1019200ac07c8128807700ec5b140478b1210142d081eb07ba2b542e182c7100e20441dc907b0f92394c191930e807700ec02381f502f22dda01dc0870076093458a403b80ea2c2c01d8b1a810f0014012808682f30f8c2c485a102f20ecc1b8408786122c1a03ac00500ea021a0fad2a70009079e1f3829683cb163495a41df86ce01b20dac4ef0c350676004837883030fcc8ef41678b420792031c1c500c505562c4806c8293032c64c412b85420012088c3210691041e190823c802b0c8400a4011838a0042064c0c9030100260e2800881c7102410f40c78b160eda043c005004a011e17b8b44800b154c002804718f90016023800502560ec41fa87d7033a021c2b98c50810f011c002812b125e320a002c04702ce001494b804702ce00142d0808709c6156459a40bd818e1f5a002c5a100162cbc08883ef128207ac2c3812b000a290c22884e90196170c9ab88070cda1e0483d821d03f2041c05e80b9029214148ed80e325723182071ce750972038c28c400580162504095810d000a10ec63040058b42010408883ef0b0e0be43ca82851cea47540a48155000a08720b3c04702cd065e20b8436818f0efc06340478a92011a063c0ff24c1028e1d887d6808f04ac0238589036a028c1fa892f076234dc3eb81451979028e2c4812b125e04ac275812b07ea0ec43eb80a3194205146824047808e02ec0058559018e079c12b884b0fe2077c2b1859d162e2f8c1b1819683cf118c589415782ae11c2063cbb9018e2ed20e0c4f1069904ae09581c118dd07862ce85a11799070e2099314838304ac17f8c288257002c1818c5b025616842a9873718f900762cf801c836b02ec00581b4836f05bc51441b597ba2edc0b78bda82f316240bc401d880e00720d9cba90ec6032a0d2c76316b9068e1818a46818316842c585c10502201483b91d5100e1e042c583eb06de4cc4060813520ee07ac2098171067106760058c5a82cf02ec5cf412b81762e7c05d82fb1721045e1c381c2819b1a7c0ea40bf811a2cf205dc5530176033405f844104320b9a066c0bb0436045c066821919760bd46874117819a02fc53c40cd819a086439e80da819b033408b86391a29045e05f80850b3a086453f80db09d2021a066c0bf043210a49428a5c817f04ac05dc0bb019a0a6c05d80bf0432045c0b38c7118a636b439d8d9b18ce3f0c1248bf882cf033405d80bf022e059c97580bb017e086408b8b65168e36b439d8d9b16ba42dc5934167887629ca08bc0bf019a0c0c1868a48817f)))) (q (q (q (ReplayFast.packedGroup 6 0x1c200ec09b004600c42c4801c8063008c04d807f000e167c1f4801f0a06162454783410b82201c83d87210d7a1ae40188085006a4bdc58840238126026c03480a309f6021402692f700ca008a051c02505622bcc1838ab480d300945058a7500d20ac4089409b8aa6007a049c007004a286c1868b68811b281c24d8a048063001c00a8219006101fe0038589003a2852034c02514160b3c5154063804a16741588a0b25d62b1a030c3f3089611b200ec3dd000e00741ca811a80b3001c0128a1b06022cf2026c007004a2da453a8c7725d6005401282192085007e003801f212a02142ce85c1009a01641ee8407003a0e4c0fc800702de2c9a02cc015000e425400f80850b3a1704403804d0146001440288510b0241ec02c803b07e642a40d24059803e02140b78d0e809b05bc060403d80320cf201dc01509920012003c0250022001a01ac59f0b822014428907703d6104c73a91d5258e182c0b880e1030a18dc32f81fe800f00ec086801500b2018402c8035007a167c003803b021a00942748589011a170c403804d20f602143b1853f1581016601a803b021a13ec01e800709d2167c0aa85c3100a21442c08ae4806b00ec186800702aa00f42cf803b021a077c2e1880720f601a411b83a700c6001c01e803b002a00d410c8aa0806b05542cf810d03be170c4028851003e00542dd8413006a4b1c02c80df0cfe096412d8551038101a600a8295000e055401e859f007604340ef85c3100a10741ac83a722fe0a945504063800e00ec086814f01462b7a030c21900fd016e10c8014807b009457f80078076001c1868015000a00f402d8bca800f00ec2c4806102f200640308ea7000a005400384e906d233c2003c0610032104c2ce8015000a0a5408680070b76107427485c3006a137440280df0cfe0b9412c825b0ab20702030c30d002a009468a805b8afe001201dc02114120054002803d144e0064030801503da001401e857f007605e452f8a23044a3a9c533403b802a001401e803b00c2154c00c81b70032063420383dd002a05bc53583a9005a0e4c51d403b8032154c0554019800a00dc27d4015804a004402d833b002a01a418f805b0076167c00c8063013613ec2a98092813702ec55b92eb1511024e00c805b04c200ec03480630b3e005406d84e90b862014428858101263c4c65192971681024e02d801501b62a240ab8ad080c7005418f84190b6e016c06d8a0100c63c4c517821714a20e241fe406980d2016c1868cac80d3006401d859f00b6005406d80211422294c06680c680c7016c0318a008033016c00a8019159d016e0128011012601a400a831f00b601a400a831f1e26154c00284fb002a01a421f80db076205bc5358db3147501a60348093813600ea034c093006e01a201dc025002202e400a80db004a00ec00f808502de154c06040cb804a2dda060c0251a6502e60128afe802b008400a4023804a008a038ca9f05622eca020c4fb0b3a2834514865302de01044038a1f0b020fdc1578a20804700445534015804a008c00a8be101362e9a011ca27002b008c00a8451002a15dc03040238b42007c03884510196008c2c483e9010a170c403907b0e421c8c35e80af004a3302038ca570b4201842c4801f14f6009402d812b00d2298415b886d02de1e547188a7910aa070c0c8820101ce0d7450b406985ee29c2030c02514fd016e0048a08804b364401280cb05ee0084030802501b62f2c01280cb00c20682012c009004a086402d402580b60934012806100e1009602d802500d102de20081f8804b00141bb8061004a0c6a034c061004a001427d816f0aa6343a02dc021017202dc034805b17e20304071830d13f9038e2ce83dd022e2a340328a04818302dc0e8805b17e202dc186859d07ba045c0b7855314d5016e2ce80b700d2016c0608a8313fa2a6c274820e8183030417a816a81830bdc500405b83a20c340b780c100b611b2060c0690aa6286205bc061016e008427d8005157a281c2228a9e816f008403080b717e22f2c2c48a7109d2066c67840b780c2162405b8a7080d3008403440b9803e0212051c01f010a05bc13c406980d2028c18680090aa62822034c01f010a028c0b7806881470084051806106b2006600c8004814701841ac8553014502de5e58a5b195902ae0b78a72814701842c4801f03c2028c00f82050109028e03083210bbd007e00f8007000902060028abd25d62a3a03bc07701e2082a030d2b900c101fe002800b1572280c2228a9c80c713ec002406180c6028c18f80a3088201fc00380850b3a020405180db064216e420d8589015613a439d8e7f24661b2c0a5810f0c0a0dc43368acf0642052c2ce85c3100a201c3d580b7150a018454640b7a0f61c8435c878105aa4cec0fd8153028e0c9405c80e315c902ae0408a0105e627fa051c07f0102008400380850b3a028c54d8a010b1213a42e188050e7641dc4b192df1595028e040809308a22a82049c0211411020694a807f80fe110403f800501022a2455b8961063e280203fc73b25be009c03f8081800a0bb455f407f800a2a6c5658ad3156e06ac12b40198102056c1a1807f00320c12040c58f05c20f141fd81fd0ac2419a03fc5b702ca056c1a1810304e101861c4848c80bb02041938047829a05445b240318b3a170440887c90562) (ReplayFast.packedGroup 6 0x2c2006c0990a9201d4016855907ee02d40068549013203640818295254e03fc139874100de0dd4050808700fd028616f80a10cfe02bc05d80ad01ba028a043c63b06a2073c3cb403b8e220282006c2c1013a152404c800d005a01bc0438004801b0b0406482db012a02742a4809902060a5407f8669078a0eec0ad81db160a0504006814b0286057c01d415b81fe0a542b8857909fe056c2f3809108e6049c424415b81fe0954198815c8207001404cc549063e01440c0801d07e60364217841b0132028c753810281330fcc06c842f08360f1405487d70302032404c800305e6023c369809281334b441a586fb1a9e08d404a8099048606c42fa40ed875e00b206cc549075e0ec403a802c80e30364076869f0d4e4172020c04100e1055e1c481e682ab0f1c92e805a800b00141314153800a09b20a8c005033d01b6002806c829f0014359414b800a48420a4c005065d051e0029318826b00146c2412f800a2a92096c005158904ae0028c56823700145d64117800a329a089c00519ed04460028d0a821f001468c410d800a34ea085c0051915041e0028d2a8207001469a4101800a347207ec0051a7903e60028bd881ef001458c40f3800a2eea078c005179d03ae0028af081d300144c740e7800a317a071c00515c103860028cd881b7001467740cd800a31aa065c0051745031e0028c80818b001463a40c1800a24d205fc005156502ee0028c448173001460d40b7800a3032058c00517f902be0028b96815b001461240ab800a30ba051c0051891027e0028b288137001461c4093800a3322047c005199502360028c8e81030014696407f800a3492038c00519c501a60028cb680cb001463d405b877647ba02cc07308e501362a983e4805b0014689800d800a00b42ab805b001a2d546768bbb19a248440d3400d800a016c2ab802d26320034086804d00ca4a9c02c4065800a0f8c5bf8b1916be169408b4059800a35d402c8387060631aa02cc005060601645d1404d805a155c02d804d00c600141508d7526320434032805905ee4c4202cc59100b1019600292970aa62f9202dc005001a155c02d830305ee317c953814880b70034016855717e2013402d8063800a2dd202dc00517e2369498c810d00a2016c1c9819480b71644150805987c6447c97f8525023e1f0c3e2866d0f021b840a983250f7202b4062876905ee1dba028c00517bd0136002804c805b0934006c0050aae00341848c1a801b00142ab8051065e003402c928b060600b407f806302ce016c96387290cfe019488583bb242203aa032c00518d61b4c6454063800a2fa45f6818d178d00b6002832f00c2059c02d82f70e5233243698ca6801b001419783e30752018c5c18b1905ee2d2c07f802d072600341818b3a80c700141d4832f07c64a2c94b830300c603fc20e806504da00140168393001a2ff2032c00517d22fb45d185a30e5619fc8854063800a0bdc2a98cc480c300145f48bed1cf22eb202dc0051a7a027c6854059800a2dfc5c18b19037e2d7a028c005016a0864026c227190101060028b6f252e34a201ec00519d100ee0028cd91a32079467b40378b5a02c201ac6bf0041008e2ab8022806300141f48c6b190e323c35f858d004100960028c3e804700143a54021a0ea1c8200fc0051a7100760028d028033001453e4015800a32fa008c0051a61002e002931c80130014689400781d2001600a821900120014005814f000e00dc00f80110aa60c340204011803e00140a78015258600dc008858900120064511801d177d007e002814f002a4b0c00380110b12002400c859d1d4e110c83d817916b20fbc6fd866f015d004600a800500160a540a792c307ee00942dd87411c5a38bc0b94009800a053c00a92c3006e00940048a2b061a2f42004c0050016053c00a92c30b7600dc01287411c5a38bc16b801f0b1200642ce800900ca0b2c5364009800a053c00c8037002a4b0c0128a75037233e2002c02100220014011800912c2316a008c005006a00c2002c0050012001c0128010800b00c40048015000a0fcc01d9287007a48e45db403d801200c400283f3002a00ec9438589000e284c2488b0c807700642ce8031002a00141f985890012001c0128a650ade2d5a018c02300120c34669402380122982008c0111515007e00380ca803b103436984e9054d0026010801f003a154c004859f0046162c2e08805100e21443c092fb006200d401e80250b020dcc9768a048063167c2c585c1100e1e0497d88110f9220144288007004a023416a836d0102091427d4023807a007c00e80090b12167c2e0880510a2154c0038581151a023c02d8b0e8013007c2a980230076154c003802500122a5a011c01f003a154c011820d004a0ac42368ae9016e2bca011c007004a2a5c5b08b6900a213ec02c401d803a008c018858b009a167c2e088070f024bec01a806125d62afa030c78125f62822026c01d004600c401dc03500c6083201ac01500c213ea018c01d004600c401a85890b3e1704403907b0076002400381ad150d00ee0038274806b0e9c8d680148063001c0128a1b006213ec0d68b3c80630e9c0038025143600542ce91ad017d008e01d801d8046167c04d801d0b161704080858b0b3e1704403878125f641ec00383e9002a281c0408341210e13ec35e80af0432)) (q (ReplayFast.packedGroup 6 0x1ac53840238042289c00c802314e206640d48a788047006406c8021144e169c209801903120a7c1438a6902ba285a010c019004601b40108a61006a29a497b8a7b0a9a14d453c403580422984011806d003215342d98a788043006401080dd14e1008e00c802114e2008c06e8a608047006493a8a69004229c40eb8a7f0c7229ec0438a170b220fbc2a6803514f100860108a61023a29fc00c802300da07743468a69142e012c0d14021803202cc03692d7142e164408e8a7f07c249d453483af02d202142c0802110aa1ad483d8dfb0fc236dc01b82dc82d302cc0b0c54900d902ce08e8a7f003202cc50b84a70e8a29a453c917514f60c0c0b08a468167047453f80b3023f0e6451c411d8032062c0df40b38d1a101c1f0886d0032047c32485250c1a29e429d80850b4605a4059865f0c6e04720eec18b14fe00642d9829f14f214ec53d418b831607660ec806c831700642008017071e192453c853b0316021200bc019142e056451391771032005c0d1415987c6009c04280230b4a0564036418b87de00640ee8a690316153453c41dd846600620ecc5570031075e0eb827d148d075e181843b14e106fe1198a68809f013c099416f82de1dfa0d7c18d00a106160df8018827b06bc09e4083810606120eac08d014608bc06d41d384de09ec80441d1877649aa0e7c5d50205071e77e81431e05070e7ac8f5b01f23b920a6c1c7038605340a18f1a838f40bc78c81712069070e78b80f9206107067cc814d1f2d041e7838fdd020e3f9a0d5c1ab1e0106fe39f836a81f73f747f780fb1fcd040e08181bf1fb203ec7f041bf828604547ea41b980122fc40a841b78d5a1c620d9c18500a2061c00e41b181a20aea09cc5f9027237c2081cfdf1fae040c7f441ad8776461a09ec0e5027a307c1c58c12827b19e409e41ab9fd205c47eb41a7834e3bf478181031dfd06961c081a4834f069c7ec81071fc1069e09b81711fa9069631d837e809b0974026931a831f03341c680b082f7192c95d4179818a033408580cb034e2cda020c657008105c6243804082cb139c020414d890a01020a1c483008104de2408040825f11fc020411588fa0102083c47b0081040e23c804081f711dc02040f98912010203fc31500fd03de1fc835a80ef165c03b40eb83b204da072c0fb02f22ab2071c0f3025e1a1c07b4027a5b6150c013800481a715342e785c92435011e02383090229027e2668130813701040b88803108502061258006808f0714023407f8746146a034c0b901c603aa032c4b502ca01060d680690082034c5b580650bb23482034c54d00fd0106032807f0e7e0104069809b00fe1dfc83b806901020eb403f80dd0a3e1cfc0208b8f06d62f040d2406980d2027c03f873f0082034c04dc54d0286026a04fc07f01ba2f4a034c09f040e01a403f873f008233841f883ad24e630dc5eb81a48103258c1348080813f0104036807f0a9a1cfc0698b6b029a0c84020809b82f63d82040ccfb0466349a034c54300fd01960368041a50201a439f80d316d618e40208cfb00ca041c849884510a2160439d808080d31cec39f80d316d6019484988450ce20d1407c83ef008233ec04082a3066501960d0806480831cfc034841501a61b642a08315008101a639f81a100ca034c5b581070e760204849884510a239e4034809f00320bf404d40d380fe034c39f81ac81a706ac686859501a64afc0c78087082e0392069d2bf031e16540f681ad07ea021c92f92b703c603949448d6301a617a40818e21066e153498540e5996a349c3428ffd2196132c7a58a7701ca2f4a0d6c1ab1a19063e2ca81ed03561c6c03585ab031e29bc2eb87350e66008c34884cb097e1b2c0368cab1032160c5e484f30a56039421c808483530b8c0d441ab861230ca0d4c53b0109050e0a1925f085906961b58cfb037a46ca0c5c18b071e4d820b8c171034a3dbc2448f70834b121c2428f7480cf094403380b4827b0e4466640e19ae20dfc1bd807d027a06ea05cc0b907320e5c07040b981560e5405c41a18016003400c4099863a02620cfc591028a06020b7c40b03d61ee4147820881df05bc0778d00817b027c39f908c813f04640eb81a1017a1b2c0cf809f0162028c1f78591063e19c43918515015d067e837819f074e02f438186fd20720a2c13f8f1d23d2403a0d0c6e90179067e1c280a90dfa02f20cacfc304ce3eca05ec3a7017a0654054419d819638c4046419b85fe04b20cac73f083a1f5c1f983db0cfe10dc09a81951b020c7c0578691067e028a0cac7d707e617a409a906f083a0ef41bd82d9044606520c8c19104f60a2480841959f5e09ec7e64191a06e09fc806405d816202fc04f920f0171011e02e8047169d06360058019030b0c7c10c800481c7038c1c980be83031a149648e3123060e9442a41378a2e04da0bcc0fb0cf22b6a0b9c03f22dd05960b285ef057e08b2050c767014105c67738eeb09063bb20b7c0ef030e2f720b5c16b07320e44678416b849e30a20b2c5ef02ca121423b8f2882cb3c8c23f903e82bf15ac8e040b3880e02ca0aec3f50405056e03a830905fe031202fc3f100bd052e17982ed01610506383926e820719c463c40dd8e7e0b1206cc54314f502d61288eef039a3d32050cdbf1a92071c6f240998e76001a043c2a50e2a473203ac0ab0606) (ReplayFast.packedGroup 6 0x48e406d80870221004600a8009000e002c00c801f00c604643d38021000a00742d980108043003401e401f835e009400680070542002c00f80e90302036a00fc1af000a0094251877f10a2007a004c00902a200940108037001a001c00281c5031a002c00c8029009601dc0714029804a0f8c0028153006e003400387ad017200ba013c13902c5009600383190102001a006c0ab075a0034005801920de001c02f803300b605f412f802d078a37b488080a90062009400281c5031a00a407b87470ad2159c013814f030e015c08b80790599009e0138f870d3a3e22014c00d000a002c00c906f0132001c02f803300b600b41e28ded0ce6199488083ff0062009c03181b3009e00a415c80411f0d00ce0058019000e0344031809900be0f146f6906f006200340028027006606cc7bf8f7d1f0e09dc027403380160064003906f019e017c006802719ba0974867809708b6069a00fd2c9003d00c61d680070016006402f803100b60f1c1fb80910ce6199488083c520de00140e2818d015200cc09480450bed00ce00281c5031a459c0de800b00320ae48b640318016006400380d100c6060c04c800d075a00b46ed878b00a900b60c6811b05e602ba014c167001a001c0028ddb10aa1e2c22780fd0f2a024a012c0070016032400c400d84a6022a003c135001a009c00580190bd20094038868f0052042420b800701fe00b438a800d0fae0422016c00d0016006405e81ad1d1e04c2012c00b003213b42f480271fe2010401240078ada001a014cd91001b0054176814b02550016036800b003200340ad800500da0ec41fa87d7034204d48ef806b00490016002806d006a018c0058019017a152421d81a10052023c176808c805306840058019087602f40c6802900c220fc06540298b22002c00c81a1017a00540a280c6800b05840368063000a00a421d81a1258600ec01680ad05fe0332016c55300624c5c016403183aa028c06d8157021900b601880e680530134002818d028e018c01b8591005a00a42a980750066043c07881130202031427a840b032616948498671108a01a483b87e52326084425b80df0d220d5a016c00b005a0062026c00b009a0062002c00b00320014026c3b101d900160058019001a001402e802700160064940804d01ea353c1f890a3013a02541e2918f0bed013612f804d0bce0fc48518709053101ae013806904be09742f38c11001e09040c84069804e002c00c82351a9e02747868041205609bc81b405d81620bb405b4027804e191c005801900d2017405e8d9500d61c44003406b86d61bec06b405d80d2009c92c84170abe017c01386470faa02cc03d806b0016006402e819b0e2206cc7c740b3804e35a492c806907e6094c8a991d3249d01a603580ab00d21c5c7e9806b015601a4381800521de1d02055c0050117056c014c00b003200a4953803680d71c449408034806700cc181818e806706341818178804f009c019806b04620eb438880a8804f009c019806b0462022c014800480d7009c03580ab017606e43a08195016502ee0558599004d02ae04580bb01561c4c00340ab817602ac013808b07e600cc0058019235a42940aa81d1024e04841328edf0942136205dc08b00be0eb40a080a88157009c18c808b804e00dc040c00b00324a9c002406b801600641fd81b0807702ec17f810a804f056c0c6800b0032052c0459281004e1a6401282ff025604b404080bd03660672013c15b01164a0401d8703017e0634035817f004e10c40a781bd232e3e8a035c14b00c60634005801901820bfc04680cb025604b405e81b300d5022e0a5803b017e018c0ad8033247e1c4c39d80ab011640340608619232e19d417f866725a604aa045c14b0016006435280251f560bfc092808b025502ae0a580330016006405582a90d4a00940958267202e049404540ab8296030417f82670256406c20b8619015503060c680af01aa02da01dc0bf00c6056c0c6814b01821cec061827b016202bc05b80a307de1644154803b067d0356051803b0fa5030e019923f004a09bc7d240c1870a02a205fc15b006648fc09a85e9017e0e140cb814b03a602da05fc15b0bd204d4019923f02960304389816d205a02fc80a40c1832e403480d80bf84ce02da059c1b900c6063403a80a3009e4aac05740ab9822465c2da8176810f0fbc1c5831102de128a035c00b003203547184055a3aa007a027c18d001602bc06080b7033e028a01dc00b01aa0062019c025006600ea025c18d01e606645ed4037806e0c240044037806a02fc0c680af015a02ac02a80a2806b002c00c800d02b5008e024804e804306340a44017802e29840118a7100420c7453f4021806a29a400c8021144e3a9c06c4035802e2984011818514e1008e0108a27006a169c0118a1707c200dc5348de91bf6012c34c918a809700dc534838d147100de01a8023142e0084513801714c20e8c01b8ddb005208e452b40378046285c0108a27006a005c53083a3148e1394920832c806b006453f823314fe062c53440238042289c00c802314fe08cc0ac8a688047005c53083e300324b5c0368021144e12b453483150746008c4288e23258e10741594023802e298400c92d700da008451387c3023e402a00bc1d90042289c00c802314fe08cc0138a6914f616940618a17002e))) (q (q (ReplayFast.packedGroup 5 0x50c7d04005800e00140238f991f3a1a547cd404782863e1a01dc00b1f0100a60058007005200ec0108106808305d4022403b802e001c02e40298016001c081871101f5002e003802f002e00c4892800b005200ea01fc2bd1f1d00ee036852900cd00a601f8458801700ec01a800b000e010420f8217101e005426080288083005c003803b002200d40209125005e011c082806700d9010602485be8077001c018803b000e00c487c8017000e00c4023804900a60102023c00700621162005c00b03e20f241e781ef005e005c02581bb00f6011c1bd404b87920f3c1be80478dfa38b2005c0070062117400b8d3f07820f3c1a380270016381a021c0070095009e01380a8804700543b38022806700bc019817b008612ac023871500b5011e0188043244a00c400b804300ca01a42558037008301b43138123038500ce00b80310086019403480470956010438a806d001200cc78040418062010c2588041005a1352034c45d01d602941fc807e80cb00bc0218031002e018e0828458808f010c2558031244a04ca021c03100d6010c03285330a6e4aec8b4817b00fa18ec016803d0112179c89d825500d2005c8ae809b00e238cc38a83a700c6011c0364071807a03841e5806f003e027a037c17d00ad01a602180650a6601ac01e8068808701ac0ed916d0086020c0ed81730a66040a035d103001206aa034c0170379013602681c102e203e47ca405b80d6016c034812f1e6101ae82b904d026e3cba034c11500b5018e0088019004900ce7ac81cd1f9100a600e80350b0600a416485eb08ad008e00e807d0066017c0e2802280c31c44006405f805a12f402a4033803a00d48b484bd00aa01b4019913a80bb0044053405ba09e03e4795405780ba015c02d4029805200d4287805480bb015c82f405b8d3a418a02bc6a30d32418202ac0150b050146050806c809f3f247e581431f8901367798ef102863bd2011c13f098e130c40b4005800a008c025c017014d008e0028009004200c4388875103550016008817d000a00bc239807300f204c2002c0230e220012011c02321e900160e78004808b034c002404182be001201ec1b5000900ee2548004806f20a400240358b920012019c54f000900c62a68004805f150c002402d8b520012014c5930009009e39f8004804b175c00240218baa001200fc5d1000900762e780048033165400240178aae001200ac0050aaa01ba008c4ef000900368658004801704f4072400982ca005a003c555000b002c00c8007001a00241f98011082e02f400281ed01a2009c9b2400580c6063402880090016006400880bd082e00940068007000a) (ReplayFast.packedGroup 4 0x7400880590bc617cc00991130a02017a001c011000a1c5c0038003008644940d3400380120014382800300221c54017803f0109002600880050e2e001c01780170062010c0d38063002200c400380050e2e010c0d39225006e1c5400b83a300da048c7b040058016001c00b806d0052008c0028009003a007c00c800d00e6463c02781c91eaa3fd40a18fee801b05340e581c71e01002600a8023000a00a400b806d000e00bc0048025001a00ec010402580da069426391b101dd00860048023000a00a400b806d00ce0084006ce0703963522004c0090dfa0032004c06100460014003802f005218ec00b806d004a009c01e80070046002c00b806d000a05340e580091e01009e1bf80ee804b001c01780290c76008c1bf8015000a005c036803101de01642f9802d03de08543c984cd07864d1a011c0070052005c011881500650016014801700da001c0178031000a46d44018019002a00940f691eb01690066003802f005218ec380837f100646d400b806d004e00c400c91eb02d60942012c0050e2200b4012803b8052001c01791b5002e01b403384bd00810016014801700da002c0038005009a019c6f28021802a007401a8021005e00c425e805f008a04ec35881b6800b001c00b805d000e00a4017807322f200ec00380051f3e)) (q (ReplayFast.packedGroup 2 0xe00080050e2a1c5c0038fef1fea04547f34001805e001c0018001000a006c23984c50e2a1c5c0374001805e00c4003801d0006005c0028009006a0004005805f0a0217e42f584c50e2a1c5c3398056801707cc0f681f100a247ac0154001897a0044009800f16f611cc02a85e70be200e400086768013) (ReplayFast.packedGroup 0 0x80050e2a1c5c003802f0062000c7f78ff5028603e47ee84951e0d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27150 : (runProg 6 (evenMask 217) (s27150,get4 s27150 0) p27150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4737,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5327 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,Z4052,Z141,Z141⟩,⟨Z1003,Z4888,Z1003,Z1003⟩,⟨Z1828,(R (R Z5476 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u56 Z2789 56),Z6522,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z340,Z4232,Z340,Z340⟩,⟨(R u24 Z1215 24),Z5042,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2133,(R (R Z5674 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z511,Z4427,Z511,Z511⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R (R Z7297 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,Z7589,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4772,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5353 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,(R (R Z4085 u38 38) u102 102),Z189,Z189⟩,⟨Z1095,(R (R Z4928 u38 38) u102 102),Z1095,Z1095⟩,⟨Z1854,(R (R Z5523 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u56 Z2852 56),(R Z6566 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z380,(R Z4272 u84 84),Z380,Z380⟩,⟨Z1307,(R Z5076 u84 84),Z1307,Z1307⟩,⟨Z2205,(R (R Z5754 u38 38) u102 102),Z2205,Z2205⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6840,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,Z4476,Z543,Z543⟩,⟨Z1442,Z5215,Z1442,Z1442⟩,⟨(R u45 Z2386 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3517,(R Z7387 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7740 u64 64),(R u1 Z45 1)⟩,⟨(R Z932 u84 84),Z4799,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5389 u38 38) u84 84) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z6384,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z264,Z4130,Z264,Z264⟩,⟨(R Z1147 u88 88),Z4959,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2007 103),(R (R Z5558 u38 38) u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2970 u60 60),Z6612,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z455,Z4317,Z455,Z455⟩,⟨Z1348,Z5103,Z1348,Z1348⟩,⟨(R u108 Z2272 108),Z5956,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7069 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z563,Z4535,Z563,Z563⟩,⟨(R u93 Z1487 93),Z5248,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6176 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3613,(R (R Z7421 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3976,(R Z7839 u64 64),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),(R (R Z4829 u38 38) u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R u49 Z2688 49),Z6432,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z302,Z4198,Z302,Z302⟩,⟨(R Z1198 u88 88),Z4986,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨(R u124 Z3028 124),Z6704,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4381,Z491,Z491⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨(R u45 Z2301 45),Z6000,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4618 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1503 29),(R (R Z5284 u38 38) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2498 49),Z6224,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3651,(R (R Z7455 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7496,(R u1 Z14 1)⟩,⟨(R Z745 u16 16),(R (R Z4742 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5331 u38 38) u84 84) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z162,(R Z4059 u84 84),Z162,Z162⟩,⟨(R u24 Z1007 24),Z4907,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1837,Z5493,Z1837,Z1837⟩,⟨Z2828,Z6534,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z346 103),Z4252,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5058,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2157 u44 44),Z5697,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6793,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z519,Z4442,Z519,Z519⟩,⟨Z1415,(R Z5195 u84 84),Z1415,Z1415⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6066,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3460,(R (R Z7303 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7610,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4777,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R (R Z5364 u38 38) u84 84) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4094,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1108 24),(R Z4939 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 Z1858 108),Z5531,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2895 49),Z6580,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4279 u38 38) u84 84) u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,(R Z5083 u84 84),Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z5769,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6850,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4493,Z548,Z548⟩,⟨(R u124 Z1449 124),Z5228,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6126,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3566,(R (R Z7401 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7770,(R u65 Z65 65)⟩,⟨Z941,Z4806,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6398 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,Z4143,Z276,Z276⟩,⟨(R u24 Z1152 24),Z4966,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2011 103),Z5572,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2997 u126 126),Z6620,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z466,(R (R Z4333 u38 38) u102 102),Z466,Z466⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5970 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3320,(R (R Z7080 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z568,(R (R Z4556 u38 38) u102 102),Z568,Z568⟩,⟨(R u93 Z1491 93),Z5258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2466 108),Z6192,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3619,(R (R Z7436 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4004,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,(R (R Z4840 u38 38) u102 102),Z991,Z991⟩,⟨(R Z1791 u39 39),Z5448,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,Z4204,Z317,Z317⟩,⟨(R u24 Z1203 24),Z5001,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2050 56),(R (R Z5620 u38 38) u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3032 124),Z6755,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z498,(R (R Z4385 u38 38) u102 102),Z498,Z498⟩,⟨Z1385,Z5147,Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4654,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5298,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2507 113),Z6242,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3699,(R (R Z7462 u16 16) u80 80),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7552,(R u65 Z20 65)⟩,⟨Z750,Z4754,Z750,Z750⟩,⟨(R u29 Z1568 29),(R Z5340 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z166,Z4070,Z166,Z166⟩,⟨(R u29 Z1044 29),Z4911,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1846 108),Z5509,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2833 103),Z6540,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4260 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1255 29),Z5062,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2166 108),(R (R Z5719 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6810,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z530,Z4450,Z530,Z530⟩,⟨Z1421,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6082,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3467,Z7324,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,Z7691,(R u1 Z37 1)⟩,⟨Z906,(R Z4786 u84 84),Z906,Z906⟩,⟨(R Z1654 u88 88),(R Z5372 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),Z6350,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4103,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,(R (R (R Z4943 u38 38) u84 84) u102 102),Z1138,Z1138⟩,⟨Z1863,Z5536,Z1863,Z1863⟩,⟨(R u113 Z2933 113),Z6590,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4290 u84 84),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1329,Z5090,Z1329,Z1329⟩,⟨(R u108 Z2223 108),(R (R Z5797 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3259,(R Z6873 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z555,Z4511,Z555,Z555⟩,⟨(R u124 Z1458 124),Z5235,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2420 109),Z6138,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3581,(R (R Z7409 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z7803,(R u65 Z69 65)⟩,⟨Z958,Z4814,Z958,Z958⟩,⟨(R Z1735 u38 38),(R (R Z5422 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,(R (R Z4156 u38 38) u102 102),Z287,Z287⟩,⟨Z1167,Z4972,Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z5593,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3015,Z6660,Z3015,Z3015⟩⟩,⟨⟨Z475,Z4342,Z475,Z475⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5980,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3326,(R (R Z7189 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4595 u38 38) u102 102),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5267,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2473 108),Z6202,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3635,(R (R Z7442 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z995 24),(R (R Z4850 u38 38) u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1810 103),Z5457,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6498,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z329,Z4211,Z329,Z329⟩,⟨(R u24 Z1207 24),Z5007,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5654 u38 38) u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3043,Z6769,Z3043,Z3043⟩⟩,⟨⟨Z502,Z4398,Z502,Z502⟩,⟨Z1395,(R (R Z5158 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R Z6026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z7251,Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4671,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5314 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6262,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3710,(R (R Z7474 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,Z7582,(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4761,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5345 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z4075,Z178,Z178⟩,⟨(R u93 Z1077 93),(R Z4921 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5516,Z1850,Z1850⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6554,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4264 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1287 93),Z5068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2178 108),Z5733,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3100 124),Z6831,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z537,Z4467,Z537,Z537⟩,⟨Z1430,(R Z5207 u84 84),Z1430,Z1430⟩,⟨(R (R Z2381 u102 102) u126 126),Z6092,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3495,Z7371,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7722 u64 64),(R u1 Z41 1)⟩,⟨Z927,(R (R (R Z4790 u38 38) u84 84) u102 102),Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5377 u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6366,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z249,Z4120,Z249,Z249⟩,⟨(R Z1143 u88 88),Z4953,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5550,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u62 Z2953 62),(R Z6598 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨Z2241,(R (R Z5810 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u124 Z3296 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z559,(R (R Z4518 u38 38) u102 102),Z559,Z559⟩,⟨(R (R u29 Z1483 29) u61 61),Z5241,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2424 109),Z6156,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3589,(R (R Z7415 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,Z7808,(R u1 Z89 1)⟩,⟨Z979,Z4819,Z979,Z979⟩,⟨(R Z1760 u102 102),Z5430,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2652 u60 60),Z6420,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4190 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨(R u103 Z2026 103),Z5603,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z3022 u60 60),Z6676,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z483,Z4370,Z483,Z483⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5992,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3337,(R (R Z7194 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4602 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1499 93),Z5272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6216,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3644,(R (R Z7447 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z4869 u38 38) u102 102),Z999,Z999⟩,⟨Z1821,(R (R Z5464 u38 38) u102 102),Z1821,Z1821⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6510,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4220 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5022 u38 38) u102 102),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2116 109),Z5662,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6780 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z507,Z4418,Z507,Z507⟩,⟨Z1407,Z5172,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3430,(R Z7291 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z694 u16 16),Z4692,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5320 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z6278,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3722,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),Z4738,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5328 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z158,Z4055,Z158,Z158⟩,⟨Z1004,Z4904,Z1004,Z1004⟩,⟨Z1830,(R (R Z5480 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u56 Z2792 56),Z6524,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u103 Z341 103),Z4235,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5046,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2136,(R (R Z5675 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u124 Z3087 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨Z1412,Z5186,Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6052,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R (R Z7298 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7597,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R (R (R Z5354 u38 38) u84 84) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4086 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1098 24),Z4931,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u108 Z1855 108),Z5525,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6570,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z383,(R Z4276 u84 84),Z383,Z383⟩,⟨Z1311,(R Z5077 u84 84),Z1311,Z1311⟩,⟨Z2209,(R (R Z5755 u38 38) u102 102),Z2209,Z2209⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6842,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,Z4486,Z544,Z544⟩,⟨(R u124 Z1443 124),Z5217,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2394 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3524,(R Z7391 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7742,(R u65 Z62 65)⟩,⟨(R Z933 u84 84),Z4800,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5402 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z6386,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z268,Z4132,Z268,Z268⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨(R u103 Z2008 103),Z5566,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z2976 124),Z6614,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5960,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3317,(R (R Z7074 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z564,Z4552,Z564,Z564⟩,⟨(R u93 Z1488 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6178,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3614,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3986 u84 84),(R Z7845 u64 64),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),Z4831,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u39 39),Z5443,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,Z4200,Z305,Z305⟩,⟨(R Z1199 u88 88),Z4991,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2047 56),Z5612,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3029 124),(R (R Z6733 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z492,Z4382,Z492,Z492⟩,⟨Z1382,(R (R Z5139 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6006,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3355,Z7212,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4619 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5292,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2502 49),(R Z6232 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3656,(R (R Z7458 u16 16) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,Z7516,(R u1 Z15 1)⟩,⟨(R Z746 u16 16),Z4750,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5334 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z163,(R Z4060 u84 84),Z163,Z163⟩,⟨(R u24 Z1008 24),Z4908,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1840 u44 44),Z5494,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u103 Z2829 103),Z6536,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z347,(R Z4254 u84 84),Z347,Z347⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5059,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2158 u44 44),Z5701,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6795,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z522,Z4446,Z522,Z522⟩,⟨Z1416,(R Z5196 u84 84),Z1416,Z1416⟩,⟨(R u45 Z2333 45),Z6070,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R (R Z7304 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,Z7618,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4783,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5366 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4095,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1111 24),(R Z4940 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 Z1859 108),Z5532,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2907 49),Z6584,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4280 u38 38) u84 84) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,(R Z5087 u84 84),Z1323,Z1323⟩,⟨(R u108 Z2218 108),Z5774,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6855 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨Z1451,Z5229,Z1451,Z1451⟩,⟨(R u109 Z2411 109),Z6130,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3572,(R (R Z7403 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7774,(R u65 Z66 65)⟩,⟨Z953,Z4808,Z953,Z953⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6406,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z4152,Z281,Z281⟩,⟨(R u24 Z1154 24),Z4967,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2013 103),Z5580,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2999,(R Z6626 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z470,(R (R Z4334 u38 38) u102 102),Z470,Z470⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R u108 Z2279 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3321,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z573,Z4588,Z573,Z573⟩,⟨(R u93 Z1492 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2467 108),Z6194,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3620,(R (R Z7438 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z4842,Z992,Z992⟩,⟨(R u103 Z1796 103),Z5449,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2734,(R Z6446 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z321,Z4206,Z321,Z321⟩,⟨(R u24 Z1204 24),(R (R Z5003 u38 38) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2061 103),(R (R Z5624 u38 38) u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3034 124),Z6756,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z499,(R (R Z4387 u38 38) u102 102),Z499,Z499⟩,⟨Z1388,(R (R Z5148 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4655,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5302,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3703,(R (R Z7465 u16 16) u80 80),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7553,(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4755,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5341 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z167,Z4071,Z167,Z167⟩,⟨Z1065,(R (R Z4912 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨(R Z2835 u120 120),Z6546,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4261 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1278,Z5063,Z1278,Z1278⟩,⟨(R u108 Z2175 108),(R (R Z5720 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3096 124),Z6812,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z531,Z4451,Z531,Z531⟩,⟨Z1424,(R Z5201 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2356 109),Z6084,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7352 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,Z7697,(R u1 Z38 1)⟩,⟨Z907,(R Z4787 u84 84),Z907,Z907⟩,⟨(R Z1655 u80 80),(R (R (R Z5373 u38 38) u84 84) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z6358,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,(R Z4947 u84 84),Z1139,Z1139⟩,⟨(R u108 Z1864 108),Z5537,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2942,Z6592,Z2942,Z2942⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4292 u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1330,Z5091,Z1330,Z1330⟩,⟨(R u108 Z2224 108),(R (R Z5801 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3260,(R (R Z6886 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z556,Z4512,Z556,Z556⟩,⟨(R u29 Z1471 29),Z5236,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),Z6146,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3582,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7804,(R u65 Z70 65)⟩,⟨Z959,Z4815,Z959,Z959⟩,⟨Z1736,Z5424,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4162,Z290,Z290⟩,⟨Z1187,Z4973,Z1187,Z1187⟩,⟨(R u103 Z2022 103),(R (R Z5599 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨Z476,Z4347,Z476,Z476⟩,⟨Z1360,(R (R Z5118 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5986,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3327,(R (R Z7191 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4596 u38 38) u102 102),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5268 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2475,Z6204,Z2475,Z2475⟩,⟨Z3637,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z996 24),Z4852,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1815,Z5458,Z1815,Z1815⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6500,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z4212,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5011,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨Z3044,Z6771,Z3044,Z3044⟩⟩,⟨⟨Z503,Z4399,Z503,Z503⟩,⟨Z1396,(R (R Z5159 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R Z6028 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,Z7257,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4675,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5316 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6264,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,(R (R Z7477 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7583,(R u65 Z25 65)⟩,⟨Z776,Z4767,Z776,Z776⟩,⟨(R u93 Z1583 93),(R Z5347 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z180,Z4076,Z180,Z180⟩,⟨(R u93 Z1082 93),Z4923,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5520,Z1851,Z1851⟩,⟨(R u56 Z2846 56),Z6556,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z366,(R Z4265 u84 84),Z366,Z366⟩,⟨(R u93 Z1292 93),Z5072,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z5737,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6833,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z539,Z4468,Z539,Z539⟩,⟨(R Z1436 u60 60),Z5208,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2382,(R Z6098 u64 64),Z2382,Z2382⟩,⟨Z3498,Z7372,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3856,(R Z7729 u64 64),(R u1 Z42 1)⟩,⟨Z929,(R Z4792 u84 84),Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5383 u38 38) u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6368,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z4123,Z255,Z255⟩,⟨(R Z1144 u88 88),Z4954,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5552 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2963 62),(R Z6600 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4310 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,Z5097,Z1342,Z1342⟩,⟨(R u108 Z2269 108),Z5846,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3297 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z560,(R (R Z4519 u38 38) u102 102),Z560,Z560⟩,⟨(R u93 Z1484 93),Z5242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6164,Z2435,Z2435⟩,⟨Z3591,(R (R Z7417 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R Z7811 u64 64),(R u1 Z90 1)⟩,⟨Z980,Z4821,Z980,Z980⟩,⟨(R Z1761 u102 102),(R (R Z5434 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2662 124),Z6426,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4192 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1195 u88 88),Z4980,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2027 103),Z5607,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z3023 u60 60),Z6680,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z486,Z4372,Z486,Z486⟩,⟨Z1370,(R (R Z5129 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u108 Z2290 108),Z5994,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3339,(R (R Z7196 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4603 u38 38) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1500,(R (R Z5278 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6218,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3645,(R (R Z7451 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1000 24),(R (R Z4870 u38 38) u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R (R Z2785 u102 102) u126 126),Z6512,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z334,Z4226,Z334,Z334⟩,⟨(R u24 Z1212 24),(R (R Z5023 u38 38) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2121 109),(R (R Z5663 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z508,Z4420,Z508,Z508⟩,⟨Z1408,Z5173,Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6038,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R (R Z7293 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z695 u16 16),Z4707,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5321 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),Z6286,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3733,(R (R Z7484 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,Z7490,(R u1 Z7 1)⟩,⟨Z722,Z4739,Z722,Z722⟩,⟨(R u29 Z1556 29),(R Z5329 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R (R Z6300 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z159,Z4056,Z159,Z159⟩,⟨Z1005,(R Z4905 u84 84),Z1005,Z1005⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u56 Z2796 56),(R Z6530 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z343,Z4250,Z343,Z343⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5050,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2146,(R (R Z5679 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z513,(R (R Z4434 u38 38) u102 102),Z513,Z513⟩,⟨Z1413,(R Z5193 u84 84),Z1413,Z1413⟩,⟨Z2329,Z6058,Z2329,Z2329⟩,⟨Z3456,(R (R Z7299 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,Z7606,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5358 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4087 u38 38) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z1856,Z5526,Z1856,Z1856⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6572,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z386,(R (R (R Z4277 u38 38) u84 84) u102 102),Z386,Z386⟩,⟨Z1317,(R (R (R Z5079 u38 38) u84 84) u102 102),Z1317,Z1317⟩,⟨(R Z2210 u44 44),(R (R Z5756 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,(R Z6847 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z545,Z4487,Z545,Z545⟩,⟨Z1445,Z5224,Z1445,Z1445⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3560,(R (R Z7398 u16 16) u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7747 u64 64),(R u65 Z63 65)⟩,⟨Z934,Z4802,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5403 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4136,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1149 24),Z4961,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2009 103),Z5567,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2987 124),Z6616,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z460,Z4322,Z460,Z460⟩,⟨Z1353,(R (R Z5106 u38 38) u102 102),Z1353,Z1353⟩,⟨(R u108 Z2275 108),Z5964,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3318,(R (R Z7076 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z565,(R (R Z4553 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6180,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3615,(R (R Z7434 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3988 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z4837,Z988,Z988⟩,⟨(R Z1788 u39 39),(R (R Z5445 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,Z4202,Z308,Z308⟩,⟨Z1200,(R (R Z4993 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2048,(R (R Z5618 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u124 Z3030 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z496,Z4383,Z496,Z496⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),Z6008,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4620 u38 38) u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1505 29),Z5293,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3665,(R (R Z7459 u16 16) u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7517,(R u1 Z18 1)⟩,⟨(R Z747 u16 16),Z4751,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5335 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z164,Z4062,Z164,Z164⟩,⟨Z1009,Z4909,Z1009,Z1009⟩,⟨(R Z1844 u44 44),Z5498,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u103 Z2830 103),Z6537,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z353,(R Z4256 u84 84),Z353,Z353⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5060,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2159 u44 44),(R (R Z5708 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3093 124),Z6800,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z524,Z4448,Z524,Z524⟩,⟨Z1418,(R Z5197 u84 84),Z1418,Z1418⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6078,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3463,(R (R Z7305 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3843,(R Z7626 u64 64),Z35⟩,⟨Z883,(R Z4784 u84 84),Z883,Z883⟩,⟨Z1645,(R Z5367 u84 84),Z1645,Z1645⟩,⟨Z2575,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z4099,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,(R Z4941 u84 84),Z1114,Z1114⟩,⟨(R u108 Z1861 108),(R (R Z5533 u38 38) u102 102),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4286 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨(R u108 Z2219 108),Z5782,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3237 u61 61),Z6857,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z551,Z4495,Z551,Z551⟩,⟨(R u124 Z1452 124),Z5230,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2412 109),Z6134,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3574,(R (R Z7405 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7775 u64 64),(R u65 Z67 65)⟩,⟨Z954,Z4812,Z954,Z954⟩,⟨Z1726,Z5419,Z1726,Z1726⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z284,(R (R Z4154 u38 38) u102 102),Z284,Z284⟩,⟨(R u24 Z1155 24),Z4968,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2016 103),Z5587,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3011,Z6656,Z3011,Z3011⟩⟩,⟨⟨Z471,(R (R Z4335 u38 38) u102 102),Z471,Z471⟩,⟨Z1357,Z5114,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5974,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3323,(R (R Z7173 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z579,(R (R Z4593 u38 38) u102 102),Z579,Z579⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2469,Z6198,Z2469,Z2469⟩,⟨Z3632,(R (R Z7439 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4013 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z4848,Z993,Z993⟩,⟨(R u103 Z1798 103),Z5453,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6494,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z323 u39 39),Z4207,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5005,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u103 Z2063 103),Z5638,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3035 124),Z6758,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z500,(R (R Z4388 u38 38) u102 102),Z500,Z500⟩,⟨Z1391,Z5150,Z1391,Z1391⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z7248,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4656,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5306,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3707,(R (R Z7466 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7560 u64 64),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z4757,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5342 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z4072,Z172,Z172⟩,⟨(R u93 Z1070 93),Z4916,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R (R Z5512 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u56 Z2841 56),Z6548,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z360,(R Z4262 u84 84),Z360,Z360⟩,⟨(R u93 Z1281 93),(R (R Z5064 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2176 108),(R (R Z5724 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z6817 u64 64),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z535,Z4452,Z535,Z535⟩,⟨Z1425,(R Z5202 u84 84),Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z6086,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,Z7354,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,Z7706,(R u1 Z39 1)⟩,⟨Z908,(R Z4788 u84 84),Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5375 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6360,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4118,Z244,Z244⟩,⟨Z1140,(R Z4951 u84 84),Z1140,Z1140⟩,⟨Z1867,(R (R Z5542 u38 38) u102 102),Z1867,Z1867⟩,⟨Z2946,Z6593,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R Z4293 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1333,Z5092,Z1333,Z1333⟩,⟨Z2230,(R (R Z5802 u38 38) u102 102),Z2230,Z2230⟩,⟨Z3261,(R (R Z6917 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z557,Z4516,Z557,Z557⟩,⟨(R u29 Z1473 29),Z5237,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6148,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3585,(R (R Z7412 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7806,(R u65 Z71 65)⟩,⟨Z960,Z4816,Z960,Z960⟩,⟨(R Z1737 u38 38),Z5425,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u102 102),Z4167,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1190,Z4974,Z1190,Z1190⟩,⟨(R u103 Z2024 103),Z5601,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3019,Z6668,Z3019,Z3019⟩⟩,⟨⟨Z477,Z4350,Z477,Z477⟩,⟨Z1363,Z5122,Z1363,Z1363⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5988,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3331,(R (R Z7192 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z593,(R (R Z4598 u38 38) u102 102),Z593,Z593⟩,⟨(R u93 Z1497 93),Z5270,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2478 108),Z6210,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3639,(R (R Z7444 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z4858,Z997,Z997⟩,⟨Z1818,Z5459,Z1818,Z1818⟩,⟨(R (R Z2782 u120 120) u126 126),Z6502,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z331,Z4216,Z331,Z331⟩,⟨(R u24 Z1209 24),(R (R Z5012 u38 38) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2084 45),Z5657,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3051,Z6773,Z3051,Z3051⟩⟩,⟨⟨Z504,Z4400,Z504,Z504⟩,⟨Z1400,(R (R Z5160 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z6030,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,Z7266,Z3422,Z3422⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R u93 Z1529 93),(R Z5317 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6270,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3718,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,Z7585,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4770,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5351 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z4079,Z185,Z185⟩,⟨(R u93 Z1083 93),Z4924,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1852 108),Z5521,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6558,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4266 u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1293 93),(R Z5074 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z5738,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z541,Z4471,Z541,Z541⟩,⟨(R Z1437 u60 60),Z5212,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2383 45),(R Z6100 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7373,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3857,Z7733,(R u1 Z43 1)⟩,⟨(R Z930 u84 84),(R Z4794 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5384 u38 38) u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6378,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z258,Z4124,Z258,Z258⟩,⟨(R Z1145 u88 88),Z4955,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2004 103),(R (R Z5553 u38 38) u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2964 62),Z6606,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4312 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5101,Z1345,Z1345⟩,⟨(R u108 Z2270 108),Z5856,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3300,(R (R Z6944 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z561,(R (R Z4520 u38 38) u102 102),Z561,Z561⟩,⟨(R u93 Z1485 93),Z5246,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6173 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3595,(R (R Z7418 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3974,Z7833,(R u1 Z91 1)⟩,⟨(R Z983 u84 84),Z4825,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,Z5436,Z1762,Z1762⟩,⟨(R (R Z2677 u84 84) u120 120),Z6428,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z299 u102 102),Z4194,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1196 u88 88),Z4981,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2028 103),(R (R Z5608 u38 38) u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z3024 u60 60),(R Z6688 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z488,Z4374,Z488,Z488⟩,⟨Z1376,Z5131,Z1376,Z1376⟩,⟨(R u45 Z2297 45),Z5996,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,(R (R Z7199 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4604 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1501 29),(R (R Z5279 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z6220,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3647,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1001 24),(R (R Z4871 u38 38) u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1824,(R (R Z5474 u38 38) u102 102),Z1824,Z1824⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6516,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4227,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1213 24),(R (R Z5024 u38 38) u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2122 109),Z5666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z509,Z4422,Z509,Z509⟩,⟨Z1409,Z5177,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R Z7294 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z718 u80 80),Z4734,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1552 u126 126),(R Z5322 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2517 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3735,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7495,(R u1 Z9 1)⟩,⟨Z724,Z4740,Z724,Z724⟩,⟨(R u29 Z1557 29),(R Z5330 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z160,(R Z4058 u84 84),Z160,Z160⟩,⟨(R u24 Z1006 24),Z4906,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,Z5489,Z1834,Z1834⟩,⟨(R u103 Z2827 103),Z6533,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4251,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1218 24),(R Z5057 u84 84),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2156,Z5693,Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z518,(R (R Z4435 u38 38) u102 102),Z518,Z518⟩,⟨Z1414,(R Z5194 u84 84),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6062,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R (R Z7301 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7609,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4775 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5363 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4088 u38 38) u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1107 24),Z4936,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z5527,Z1857,Z1857⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6578,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z392,(R (R (R Z4278 u38 38) u84 84) u102 102),Z392,Z392⟩,⟨Z1321,(R Z5081 u84 84),Z1321,Z1321⟩,⟨(R Z2211 u44 44),(R (R Z5760 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6848,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4492,Z546,Z546⟩,⟨(R u124 Z1446 124),(R (R Z5226 u38 38) u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2398 45),Z6118,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3563,(R (R Z7400 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7758 u64 64),(R u65 Z64 65)⟩,⟨Z936,(R (R Z4804 u38 38) u102 102),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5407 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6396,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨(R u24 Z1151 24),Z4965,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2010 103),Z5571,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2988 124),Z6618,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z465,Z4326,Z465,Z465⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5968,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3319,(R (R Z7078 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z567,(R (R Z4555 u38 38) u102 102),Z567,Z567⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6182,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3618,(R (R Z7435 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z990 24),Z4838,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,Z5447,Z1789,Z1789⟩,⟨(R u113 Z2714 113),Z6438,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,Z4203,Z314,Z314⟩,⟨(R u24 Z1202 24),Z4997,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u56 Z2049 56),(R (R Z5619 u38 38) u102 102),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3031 124),Z6754,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z497,Z4384,Z497,Z497⟩,⟨Z1384,Z5142,Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7219,Z3359,Z3359⟩⟩,⟨⟨(R Z612 u80 80),Z4650,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5297,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3670,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7521 u64 64),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4753,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5339 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z165,Z4068,Z165,Z165⟩,⟨Z1042,Z4910,Z1042,Z1042⟩,⟨Z1845,Z5502,Z1845,Z1845⟩,⟨(R u103 Z2832 103),Z6538,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z354,(R Z4258 u84 84),Z354,Z354⟩,⟨Z1254,Z5061,Z1254,Z1254⟩,⟨(R u108 Z2164 108),(R (R Z5718 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6807,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z525,Z4449,Z525,Z525⟩,⟨Z1419,(R Z5198 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2336 45),Z6080,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,Z7689,(R u1 Z36 1)⟩,⟨Z894,(R Z4785 u84 84),Z894,Z894⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5368 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4100,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,(R Z4942 u84 84),Z1128,Z1128⟩,⟨(R u108 Z1862 108),Z5535,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4288 u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1328,Z5089,Z1328,Z1328⟩,⟨(R u108 Z2222 108),(R (R Z5796 u38 38) u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3258,(R Z6862 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z554,Z4510,Z554,Z554⟩,⟨(R u124 Z1455 124),Z5234,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6136,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3575,(R (R Z7406 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R Z7786 u64 64),(R u65 Z68 65)⟩,⟨Z957,Z4813,Z957,Z957⟩,⟨(R Z1734 u38 38),Z5420,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2615 113),Z6410,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z285,(R (R Z4155 u38 38) u102 102),Z285,Z285⟩,⟨(R u24 Z1158 24),(R (R Z4970 u38 38) u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2019 103),(R (R Z5589 u38 38) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3012,Z6658,Z3012,Z3012⟩⟩,⟨⟨Z472,(R (R Z4336 u38 38) u102 102),Z472,Z472⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R u108 Z2281 108),Z5978,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3325,(R (R Z7188 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4594 u38 38) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2472 108),Z6200,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3633,(R (R Z7440 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4015 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z994 24),Z4849,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1809 103),(R (R Z5455 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6496,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z328,Z4208,Z328,Z328⟩,⟨(R u24 Z1206 24),Z5006,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2065 103),Z5646,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3038,(R (R Z6764 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z501,Z4394,Z501,Z501⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,Z7249,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4670,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5313 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3708,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7580,(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R (R Z4759 u38 38) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5343 u38 38) u84 84) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,Z4074,Z174,Z174⟩,⟨(R u93 Z1076 93),Z4920,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1849 108),Z5515,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2843 56),Z6552,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4263 u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1286 93),Z5067,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2177 108),Z5732,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6829,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z536,Z4466,Z536,Z536⟩,⟨Z1427,(R Z5203 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2362 109),Z6090,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,Z7356,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,Z7718,(R u1 Z40 1)⟩,⟨Z926,(R Z4789 u84 84),Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5376 u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,⟨(R Z1142 u88 88),Z4952,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z5546,Z1871,Z1871⟩,⟨(R u62 Z2952 62),Z6596,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R (R Z5093 u38 38) u102 102),Z1336,Z1336⟩,⟨Z2235,(R (R Z5806 u38 38) u102 102),Z2235,Z2235⟩,⟨Z3263,(R (R Z6936 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z558,(R (R Z4517 u38 38) u102 102),Z558,Z558⟩,⟨(R u29 Z1475 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6154,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3587,(R (R Z7413 u16 16) u80 80),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7807 u64 64),Z88⟩,⟨Z962,(R (R Z4817 u38 38) u102 102),Z962,Z962⟩,⟨(R Z1759 u102 102),Z5426,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2647 56),Z6418,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4188,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1192,Z4978,Z1192,Z1192⟩,⟨(R u103 Z2025 103),Z5602,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z3020 u60 60),(R Z6672 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z478,Z4366,Z478,Z478⟩,⟨Z1368,Z5126,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5990,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3333,(R (R Z7193 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z594,(R (R Z4599 u38 38) u102 102),Z594,Z594⟩,⟨(R u93 Z1498 93),Z5271,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u80 80),Z6212,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3642,(R (R Z7445 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R Z4859 u38 38) u102 102),Z998,Z998⟩,⟨Z1819,Z5463,Z1819,Z1819⟩,⟨(R (R Z2783 u102 102) u120 120),Z6504,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z332,(R (R Z4219 u38 38) u102 102),Z332,Z332⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5014,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2107,Z5658,Z2107,Z2107⟩,⟨(R u124 Z3079 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z506,Z4402,Z506,Z506⟩,⟨Z1406,(R (R Z5164 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6034,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩,⟨⟨(R Z693 u16 16),Z4690,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5318 u38 38) u84 84) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3719,(R (R Z7481 u16 16) u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R Z7587 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4771,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5352 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4080,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1091,Z4926,Z1091,Z1091⟩,⟨(R u108 Z1853 108),Z5522,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6561,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4268 u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1304,(R Z5075 u84 84),Z1304,Z1304⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z542,Z4472,Z542,Z542⟩,⟨Z1440,(R (R Z5213 u38 38) u102 102),Z1440,Z1440⟩,⟨(R u45 Z2385 45),Z6106,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3506,(R Z7376 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7735,(R u1 Z44 1)⟩,⟨(R Z931 u84 84),(R Z4798 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5385 u38 38) u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6382,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,(R Z4128 u84 84),Z261,Z261⟩,⟨Z1146,(R (R Z4957 u38 38) u102 102),Z1146,Z1146⟩,⟨(R u103 Z2006 103),(R (R Z5554 u38 38) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 Z2965 62),Z6608,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5102,Z1347,Z1347⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5954,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3309 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z562,Z4531,Z562,Z562⟩,⟨(R u93 Z1486 93),Z5247,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6174 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3596,(R (R Z7419 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3975,(R Z7836 u64 64),(R u1 Z92 1)⟩,⟨(R Z984 u84 84),Z4827,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1763 u102 102),Z5438,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2682 49),Z6430,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨(R Z1197 u88 88),(R (R Z4982 u38 38) u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2029 103),Z5610,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3026 124),Z6690,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z489,Z4376,Z489,Z489⟩,⟨Z1380,Z5133,Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z5998,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,(R (R Z7200 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z605,(R (R Z4617 u38 38) u102 102),Z605,Z605⟩,⟨(R u29 Z1502 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6222,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3649,(R (R Z7453 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1002 24),(R (R Z4875 u38 38) u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1825,(R (R Z5475 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2787,Z6518,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4231,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5028 u38 38) u102 102),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2128 109),(R (R Z5673 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3085 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z510,Z4424,Z510,Z510⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6046,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R (R Z7296 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z719 u80 80),(R Z4735 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,(R Z5326 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3737,(R (R Z7486 u16 16) u80 80),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27150 ok27150)
