import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s26343 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 90673421184014633310388236) (lf 8264852999531353325596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127556839325892) (lf 828752501791981604) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726061) (lf 8707800041680603316260) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246859) (lf 963857187447529502) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 7896125284738862252062) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 134150821412952) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386258998) (lf 8707908145663846449220) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10256777031044682629126) (lf 954868685058244672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516147) (lf 9371846808334429126708) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 8707745985290935238668) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 53330676293663) (lf 1144001176972279838) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194305118384) (lf 698139315498287116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1071946878649925664) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 105563317362752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 7379562406379015110684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 91269867700262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 8781478932684030279718) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222795) (lf 963864884029186092) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7379517379178834346028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 107756703186952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323383) (lf 8781695128555888640080) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6715326495144419672198) (lf 1008916278633300040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1400987) (lf 7822320312737077985344) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1107966880112705556) (lf 15101304989) (lf 15101304989)) (lf 3522845)) (node (node (lf 1026915284114751620) (lf 954858788715397166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 882783600545136654) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 936856480001851424) (lf 7852564517) (lf 7852564517)) (lf 3490127))) (node (node (node (lf 882795696851353733) (lf 139651064201342) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7010555477762724118670) (lf 9371909845535072895004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 1098975076504469552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 860209) (lf 891809489148756016) (lf 860209) (lf 860209))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 9371909854331165917228) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 882802288551657480) (lf 65426780905495) (lf 65426780905495)) (lf 16376496348)) (node (node (lf 221203) (lf 1144030862041055299) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 7896161336625625464904) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 8781442893991406600212) (lf 778271) (lf 778271)) (lf 3440943)) (node (node (lf 3825606695) (lf 963870386016665654) (lf 3825606695) (lf 3825606695)) (node (lf 6912925767) (lf 1062934734143586324) (lf 6912925767) (lf 6912925767)) (node (lf 7449927751) (lf 6494001601647080685604) (lf 7449927751) (lf 7449927751)) (lf 3342681))) (node (node (node (lf 891803995751956615) (lf 1144003926019784732) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11879702701) (lf 7084369466302363254814) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1062957274601717828) (lf 1712209) (lf 1712209)) (node (lf 2007283) (lf 8781587028970692018232) (lf 2007283) (lf 2007283))) (node (node (lf 99516339658901) (lf 878307492667850806) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 9371846805035894243374) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1044943972181000200) (lf 53332287332425) (lf 53332287332425)) (lf 794689)) (node (node (lf 990895282651873420) (lf 900805697582202908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 85222217662472) (lf 12953575583) (lf 12953575583)) (node (lf 106389051217826615441096736) (lf 738672808166719510) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3359035)) (node (node (lf 1400875) (lf 1144026465739718732) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1062934734277804054) (lf 57729259986953) (lf 57729259986953)) (node (lf 860261) (lf 7674674287159932289060) (lf 860261) (lf 860261)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 7895981168451274506268) (lf 97318390292621) (lf 97318390292621)) (node (lf 630859) (lf 90170356072484) (lf 630859) (lf 630859)) (node (lf 15906480301) (lf 1044925280483475492) (lf 15906480301) (lf 15906480301))) (node (node (lf 11610988677) (lf 1008895937332641822) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 8265096195010743402526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1108013062084804712) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 9076861041537218084932) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879251) (lf 963875879145463872) (lf 118207768879251) (lf 118207768879251)) (node (lf 1007667) (lf 9371954894725486215220) (lf 1007667) (lf 1007667)) (node (lf 1663131) (lf 6493992582353198022670) (lf 1663131) (lf 1663131)) (lf 3424531)) (node (node (lf 352291) (lf 864785696656195628) (lf 352291) (lf 352291)) (node (lf 106115490054320) (lf 882790748511567884) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 891803990382395424) (lf 1990891) (lf 1990891)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 109964250251336) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 1098969578946330662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 1044926379995103270) (lf 909421) (lf 909421))) (node (node (lf 783713206178758790) (lf 1144008871808360492) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 7822284272944942678060) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 135247849324552) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 1108013059601662040) (lf 16577896633) (lf 16577896633))) (node (node (lf 7896026205551489900678) (lf 954875276826345539) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 7822338327135587500096) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 8707601874500905631764) (lf 1810637) (lf 1810637)) (lf 3473695)) (node (node (lf 3691372583) (lf 819754098428919860) (lf 3691372583) (lf 3691372583)) (node (lf 117111747322053) (lf 1071941932995690510) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1098986069003108384) (lf 15638241477) (lf 15638241477)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 936849887965347896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 8560226095687728234544) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 900818886352986164) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8264952088618760306734) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1071953475719790600) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 134156258083004)) (node (node (lf 1269899) (lf 1144031964036055126) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 9371954905720602493000) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1062930883168370708) (lf 15101321375) (lf 15101321375)) (lf 3375413)) (node (node (lf 7046897703) (lf 918839887301017664) (lf 7046897703) (lf 7046897703)) (node (lf 118210990497927) (lf 1107970730417373204) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 8560036937906308562980) (lf 16040927463) (lf 16040927463)) (lf 3473755))) (node (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 663625) (lf 108862053744710) (lf 663625) (lf 663625)) (node (lf 2007253) (lf 8560181070686570725444) (lf 2007253) (lf 2007253))) (node (node (lf 117110136316053) (lf 963870386754863158) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405158271937331252) (lf 9371954891426951331886) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549291054346960968) (lf 1044949469739221000) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3260675)) (node (node (lf 34636696838159) (lf 1008892088639291420) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325175) (lf 96767425511432) (lf 17114325175) (lf 17114325175)) (node (lf 15101313232) (lf 8560081966206000955414) (lf 15101313232) (lf 15101313232)) (lf 3522875)) (node (node (lf 7181033515) (lf 1008923974476496982) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 90170355646496) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542600) (lf 8781478931584518651940) (lf 128108541542600) (lf 128108541542600)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 107212853936156) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 7379481341585722294300) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1071946879522947108) (lf 1679437) (lf 1679437)) (node (lf 1040495) (lf 6789194543922755797030) (lf 1040495) (lf 1040495))) (node (node (lf 13758734477) (lf 1144001175226966046) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573461) (lf 9371954882630858309662) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 1099009161364930670) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783959) (lf 1062958370959065158) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834823) (lf 1008911876090257472) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 9371810780636921724982) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 9076861011850404134926) (lf 6510321741) (lf 6510321741)) (lf 3162391)) (node (node (lf 1400995) (lf 963864888458526764) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 1107970729880502284) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 891809487940616224) (lf 1990819) (lf 1990819)) (lf 3440973))) (node (node (node (lf 4630683653) (lf 116561320018004) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 9371846795140289593372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 882802294390292528) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944113) (lf 828759094365454384) (lf 7449944113) (lf 7449944113))) (node (node (lf 11812323468) (lf 900827139535339566) (lf 11812323468) (lf 11812323468)) (node (lf 65424633258007) (lf 8265042159511796252716) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098995421161226388) (lf 936838887815544840) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135256306679992) (lf 9076861061328427384936) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10268885140) (lf 1008918479804039244) (lf 10268885140) (lf 10268885140)) (node (lf 4094009373) (lf 8265096213702441074752) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 6789149498030877360148) (lf 6510338135) (lf 6510338135)) (lf 3375405)) (node (node (lf 1035927981531652258) (lf 954862087250280500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 81372115107860) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1107994367903711264) (lf 15906676901) (lf 15906676901)) (lf 3408215))) (node (node (node (lf 4764917767) (lf 878307490923020316) (lf 4764917767) (lf 4764917767)) (node (lf 4362477615) (lf 7379481342685233922078) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 1071957876786708536) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 8707908134668730171440) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 963869282075697204) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 8264961095818015064110) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 891820483057057800) (lf 999917328870719638) (lf 999917328870719638)) (lf 140204243271902)) (node (node (lf 85837127663781805736280084) (lf 1144037459110920259) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 9371909871923351961676) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621446814) (lf 738672804677025814) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3506485)) (node (node (lf 7046832165) (lf 1144019868669952064) (lf 7046832165) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 792718756635082774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 7674638258362913259556) (lf 16577847527) (lf 16577847527)) (lf 3375457))) (node (node (node (lf 7453250302387237781643) (lf 864777994370547742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7896071241543333707806) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 1071965573368102982) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 8560226106682844512324) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309074) (lf 1008913531129298998) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 7527136372163099492404) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 1062977062656868360) (lf 680011) (lf 680011)) (lf 3326211)) (node (node (lf 105014031999119) (lf 810734804546256926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 114359611817992) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1062931982679998486) (lf 827427) (lf 827427)) (lf 3440961)) (node (node (lf 11745452171) (lf 6420178592157042720796) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 107760394469408) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 8707745998485074772004) (lf 15906726091) (lf 15906726091)) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 98966247596084) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 792724802137096230) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 8781442903887011250214) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3154239495) (lf 918828892922937388) (lf 3154239495) (lf 3154239495)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 792714901499052040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 9076843028238220197958) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 1144019866924638272) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 8265060179407863906358) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 882786895388737556) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 125906229502117) (lf 819750799894036526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 747682759824424974) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 891813885987192864) (lf 7047258149) (lf 7047258149)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 123155503644739) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 9371864809538799108124) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1044931880975925296) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 882802289893998640) (lf 7315726417) (lf 7315726417))) (node (node (lf 13960085644) (lf 1008913530592428078) (lf 13960085644) (lf 13960085644)) (node (lf 93696104730989123407855638) (lf 7896161321232462676012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 828753594659684360) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 12349284500) (lf 963886881576763476) (lf 12349284500) (lf 12349284500)) (node (lf 1581245) (lf 9371954901322555981888) (lf 1581245) (lf 1581245)) (node (lf 778327) (lf 9076545763175022510100) (lf 778327) (lf 778327)) (lf 3506477)) (node (node (lf 3288653861) (lf 864791194214334518) (lf 3288653861) (lf 3288653861)) (node (lf 8412670170696942895236) (lf 882790749048438804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1071984262045827104) (lf 1892455) (lf 1892455)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 963856087936163868) (lf 13355835527) (lf 13355835527)) (node (lf 401453) (lf 7379508364282998194206) (lf 401453) (lf 401453)) (node (lf 12322848423588385046542) (lf 891820486613844036) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 64329148440629) (lf 8781713125362212110384) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516071190675) (lf 1144013272338382900) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 7896071250339426730030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1062957271447273480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1148553160883421374)) (node (node (lf 121506572181645) (lf 783712107270357020) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 9371954913417183887446) (lf 8523341871) (lf 8523341871)) (node (lf 6510321697) (lf 6125057705276382412822) (lf 6510321697) (lf 6510321697)) (lf 3424567)) (node (node (lf 3825606665) (lf 1144024266716463176) (lf 3825606665) (lf 3825606665)) (node (lf 57729259987013) (lf 891797948437413910) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9002803831672416895012) (lf 16577781927) (lf 16577781927)) (lf 3309923))) (node (node (node (lf 42334217805837) (lf 900827138461597726) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 127553751547992) (lf 123159329734856) (lf 123159329734856)) (node (lf 65428660084791) (lf 1062957271447437380) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 900825483422752832) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9371810779537410097204) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 7305649320498383061004) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 999903581552459918) (lf 918821195603345438) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96716463925156082222497824) (lf 129752774836232) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925349) (lf 882795691481792544) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 24741897609229) (lf 7379409283991684235292) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 135250333057056) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071986469458493610) (lf 8781541981979301953572) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 9371657643955939688476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557309112518) (lf 882795697320525860) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307900154029) (lf 8781587017975575740452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988683) (lf 963859941058854942) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864357) (lf 8265060166213724373022) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1062977065811017832) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 8781695121958818873412) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256777044238822162438) (lf 954868679756505152) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 8265060178308352278580) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9076861010750892507148) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 53330676293661) (lf 783720903363379244) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624304824) (lf 738675560435449868) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1107975676205760544) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 1089541) (lf 107215269855296) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 7527136358968959959068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 1044926383417786406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663150) (lf 9002839861568947552294) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10671480967) (lf 1008900885470511148) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 8264961094718503436332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 108856349032456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310192311) (lf 9076861048134287851600) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7895918115861830975622) (lf 1008916280780783688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295240175770) (lf 7896107289032050409536) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832804045) (lf 6493992585651732906004) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 1026919682161262724) (lf 963865987970154542) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 85221681332238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 107758045659168) (lf 6778560549) (lf 6778560549)) (lf 3539279))) (node (node (node (lf 1105927) (lf 734173611149213724) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 9371954881531346681884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1107982275759226928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 8560181059691454447664) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 9371954890327439704108) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151174) (lf 891809487940616200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16376496316)) (node (node (lf 1286299) (lf 1008923975214694486) (lf 1286299) (lf 1286299)) (node (lf 1548461) (lf 8265096218100487585864) (lf 1548461) (lf 1548461)) (node (lf 8523603999) (lf 9002803822876323872788) (lf 8523603999) (lf 8523603999)) (lf 3457327)) (node (node (lf 3288653833) (lf 1008906382290452534) (lf 3288653833) (lf 3288653833)) (node (lf 5839052807) (lf 1071941933398343700) (lf 5839052807) (lf 5839052807)) (node (lf 7986798663) (lf 6789149506826970382372) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 1188989884648439812) (lf 1144000075715338268) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953460911) (lf 7379517371482252951582) (lf 12953460911) (lf 12953460911)) (node (lf 5436448841) (lf 1071964473856475204) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 9076861034940148318264) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 900819985864613942) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655861) (lf 8265060175009817395246) (lf 3825655861) (lf 3825655861)) (node (lf 1549291054346977364) (lf 1062958370958917640) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 918820096091717660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 10402136072) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 8781388851895389683734) (lf 123709958095056) (lf 123709958095056)) (lf 3391803)) (node (node (lf 3154485291) (lf 963886878691082324) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1071941933532561430) (lf 57729796874309) (lf 57729796874309)) (node (lf 860233) (lf 828752497295687716) (lf 860233) (lf 860233)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 8264916049926136627228) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 1044925283906158628) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 1062939679261392932) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472325) (lf 1008893184392585246) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025196665124454420) (lf 9371900839435329765406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8929188018558074372242) (lf 1071986464089030764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 8560226107782356140102) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301511) (lf 963877535526600768) (lf 87421443301511) (lf 87421443301511)) (node (lf 1007659) (lf 7379562420672666271798) (lf 1007659) (lf 1007659)) (node (lf 999920077649821850) (lf 7674584203072756809742) (lf 999920077649821850) (lf 999920077649821850)) (lf 3522835)) (node (node (lf 417827) (lf 900814493675225132) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1044920335097200652) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1044926379994693664) (lf 1925315) (lf 1925315)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 112160387203139) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 9371810766343270563868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 1107976778201088038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976881) (lf 1071947978161979430) (lf 7449976881) (lf 7449976881))) (node (node (lf 11879440525) (lf 864786796906020910) (lf 11879440525) (lf 11879440525)) (node (lf 31339772698647) (lf 7896071249239915102252) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 747687700647411720) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577798329) (lf 1071986461069115480) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551422750854) (lf 963882476215304259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 7896125303430559924288) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 8781388850795878055956) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 100617059360903) (lf 864790094702706740) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 1098963530759962638) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1107993268392067104) (lf 15638241445) (lf 15638241445)) (lf 3473749))) (node (node (node (lf 4764803079) (lf 819740898585133084) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 8264916051025648255006) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 101165472350264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 1044931877553242160) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 918833290969448500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9371756733043346669614) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 936849882931986440) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 1286173) (lf 1144031961552699459) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8265096220299510841420) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1071938082557329428) (lf 17114587351) (lf 17114587351)) (lf 3391797)) (node (node (lf 7046750217) (lf 954868684320047168) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575462789314) (lf 82471626735638) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 6789194542823244169252) (lf 16577798375) (lf 16577798375)) (lf 3490139))) (node (node (node (lf 11476770955) (lf 819741998096760862) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 7379562407478526738462) (lf 3691421747) (lf 3691421747)) (node (lf 794705) (lf 108859906261062) (lf 794705) (lf 794705)) (node (lf 2007221) (lf 8707755023276515573828) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 7084369478396991160372) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 127550328864776) (lf 761939) (lf 761939)) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 1144000077460652060) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 101165472088072) (lf 12819226783) (lf 12819226783)) (node (lf 15101296848) (lf 828744800714293270) (lf 15101296848) (lf 15101296848)) (lf 3350935)) (node (node (lf 11745468587) (lf 1144031963297857622) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 91269867290656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 9002839860469435924516) (lf 1925227) (lf 1925227)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 86871619690526) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 8264925057125391384604) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 1098968479434702884) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523735087) (lf 7674638259462424887334) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046286980775231620) (lf 864785697394393132) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 7084333445201925619756) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1108016360619688046) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 1071965570348023878) (lf 17114783927) (lf 17114783927))) (node (node (lf 118207768879239) (lf 1008913531800387648) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 7527172402059630149686) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 738671705165398036) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 1466531) (lf 1008900884732313644) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 698139315632504846) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1044931877552914464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 117658684162134) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510375) (lf 7822338307344378200092) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 891809493645049904) (lf 130305886871693) (lf 130305886871693)) (node (lf 909393) (lf 8781478938181588418608) (lf 909393) (lf 909393))) (node (node (lf 13959807116) (lf 954858784151855150) (lf 13959807116) (lf 13959807116)) (node (lf 65424633159703) (lf 9371846803936382615596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 90165859352584) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16510779576) (lf 9076870070726705397868) (lf 16510779576) (lf 16510779576))) (node (node (lf 101165338640532) (lf 1144026463994478659) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 9371900858127027437632) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 7305658332095684329492) (lf 794719) (lf 794719)) (lf 3391789)) (node (node (lf 1035923583015338118) (lf 963869286505037876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 738675560972320788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1107999865461932064) (lf 16443547845) (lf 16443547845)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 900805692213452828) (lf 4765048839) (lf 4765048839)) (node (lf 401455) (lf 8264925058224903012382) (lf 401455) (lf 401455)) (node (lf 5033746447) (lf 1071957874639224888) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 8781695110963702595632) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645083369476) (lf 1008905283517022260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 7379562416274619760686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 936856480001851400) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204243271870)) (node (node (lf 85837127663781805736280076) (lf 1144037463741677664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 9371954907919625748556) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 891795194289324054) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 3825508361) (lf 954873082366558280) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575395639430) (lf 828747553654112278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 792723700276658212) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 1155085) (lf 878307491057238046) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8265006123018195828766) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 1098987171132375110) (lf 14027432137) (lf 14027432137)) (node (lf 16443416757) (lf 8707800059272789360708) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 1144014371850010678) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 7822284277342989189172) (lf 12953526455) (lf 12953526455)) (node (lf 1007691) (lf 1071984262045827080) (lf 1007691) (lf 1007691)) (lf 3449251)) (node (node (lf 855771350710796430) (lf 819742003801014302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592289) (lf 10402594824) (lf 4362592289) (lf 4362592289)) (node (lf 942183) (lf 9076861016248450646038) (lf 942183) (lf 942183)) (lf 3473729)) (node (node (lf 15772016811) (lf 6641539521041959993372) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 108859906113568) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 7674737337554715590692) (lf 15906726059) (lf 15906726059)) (lf 3309943)))) (node (node (node (node (lf 1597579) (lf 107214464548916) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 7084369465202851627036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 828753601303609382) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 7674674288259443916838) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154370575) (lf 918841537910636588) (lf 3154370575) (lf 3154370575)) (node (lf 134702322458773) (lf 7896017206044386557996) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 90162369658888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310421719) (lf 8781713137456840015942) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 1144021520621748288) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 9371909859828724056118) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 81369766297620) (lf 15101305045) (lf 15101305045)) (lf 3440925)) (node (node (lf 125905692565637) (lf 864786796167823406) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 792718756098211854) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1044936275599491104) (lf 7852630117) (lf 7852630117)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 123158389784672) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 8265096193911231774748) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1062946279485440048) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 8560172052492199690288) (lf 7315726385) (lf 7315726385))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 8265096202707324796972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 936839987327189000) (lf 65426915254295) (lf 65426915254295)) (lf 1007731)) (node (node (lf 1269787) (lf 1008922875703066708) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 7822338331533634011208) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 7231916391796985692180) (lf 8523604055) (lf 8523604055)) (lf 3522861)) (node (node (lf 3825524773) (lf 900819991233364022) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172895966150788) (lf 85222083985428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1108013059601661984) (lf 7986815079) (lf 7986815079)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 1008895937198424092) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 7896017198347805163550) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879407054862) (lf 107762542116932) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1675403390463279188) (lf 9076861030542101807152) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117108257235091) (lf 1144013269854871604) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 8265006131814288850990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1071964470836232200) (lf 53332287348821) (lf 53332287348821)) (lf 1040481)) (node (node (lf 846763051944411276) (lf 810733705034629148) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 85221546491912) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 6493992586751244533782) (lf 6510288977) (lf 6510288977)) (lf 3473719)) (node (node (lf 7046832137) (lf 954875281389813836) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 85222218203158) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9076590807967389319204) (lf 15503777959) (lf 15503777959)) (lf 3342691))) (node (node (node (lf 9887797112474035109892) (lf 918821190502998046) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 7896107270340352737310) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 129752774836312) (lf 1728595) (lf 1728595)) (node (lf 69826975162423) (lf 1071964470836396100) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30238650327059) (lf 900827140743299136) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622745) (lf 7527172400960118521908) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 7674584201973245181964) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 954849992622374942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 130852286480392) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 936838887815544864) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 59926403964941) (lf 7526983236581629083676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747652) (lf 747687708499165220) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 9076689887159191650340) (lf 1941613) (lf 1941613)) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 7084324429206577840156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127557309112516) (lf 891802896575283236) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906676941) (lf 9002947946860493013028) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 963857187447791646) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 9371864810638310735902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 1071984265065775208) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086115580952630) (lf 9076843027138708570180) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 87421443301523) (lf 954870336271843392) (lf 87421443301523) (lf 87421443301523)) (node (lf 1007679) (lf 8265096207105371308084) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 6051207674188580175886) (lf 1728715) (lf 1728715)) (lf 3244303)) (node (node (lf 303139) (lf 810742501127651372) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 747682759690207244) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 792724797103849504) (lf 1892547) (lf 1892547)) (lf 3227975))) (node (node (node (lf 872488965) (lf 109962102767688) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 7822284264148849655836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 1062940781927301158) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017630382) (lf 8560226090190170095654) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11745222791) (lf 1008900880973979692) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 7379562415175108132908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 5905842184) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372058511608756486326) (lf 1062977062656868440) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551489900690) (lf 1144024264971190339) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 7305649324896429572116) (lf 1810645) (lf 1810645)) (lf 3408159)) (node (node (lf 8412526040113556504708) (lf 1008901984243941422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1044920335231418382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1044942872669356064) (lf 15906709733) (lf 15906709733)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 711654507528044572) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 7084324430306089467934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 882806690289319992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 663601) (lf 8707755012281399296048) (lf 663601) (lf 663601))) (node (node (lf 14161191059) (lf 878307492533633076) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 7084360467899201519662) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 96762929217544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16376365244)) (node (node (lf 1302683) (lf 1008923970718318659) (lf 1302683) (lf 1302683)) (node (lf 1548445) (lf 9371900862525073948744) (lf 1548445) (lf 1548445)) (node (lf 15101321431) (lf 8781478922788425629716) (lf 15101321431) (lf 15101321431)) (lf 3506479)) (node (node (lf 7046832167) (lf 1144014371111813174) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 1071938083429924884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 7674593222366639472676) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 1138699) (lf 810737553727979550) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 7896026205547059920926) (lf 12953460909) (lf 12953460909)) (node (lf 6510223437) (lf 1098986071620747332) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 7674737355146901635140) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 918834384642531382) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 8265096203806836424750) (lf 4362543159) (lf 4362543159)) (node (lf 1549287205854937160) (lf 1071965570347876360) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3195139)) (node (node (lf 1302559) (lf 954848893110747164) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 90170355646472) (lf 12819292335) (lf 12819292335)) (node (lf 15101313244) (lf 9076536757075279380502) (lf 15101313244) (lf 15101313244)) (lf 3473723)) (node (node (lf 3020251147) (lf 1008922874964869204) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 1098963531296833558) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8560118002699601379364) (lf 15638257865) (lf 15638257865)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 89620667891740) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 9371720694350722990108) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 1062939682415673380) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1107975676206186532) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 1008913529518686238) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 8265105202209998159902) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1099008061853302892) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 8781587036667273412678) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985504407) (lf 1008911876090232867) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124558540946620442) (lf 7527136373262611120182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 8781478919489890746382) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 1351843) (lf 918828892184739884) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1107976775717404704) (lf 1925283) (lf 1925283)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 116559172534356) (lf 1409392645) (lf 1409392645)) (node (lf 91277957880799342247591950) (lf 7896107269240841109532) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082885) (lf 828759098861748272) (lf 114912724082885) (lf 114912724082885)) (node (lf 909417) (lf 9076861025044543668262) (lf 909417) (lf 909417))) (node (node (lf 14027202703) (lf 864786790463569966) (lf 14027202703) (lf 14027202703)) (node (lf 65424767508519) (lf 8265006130714777223212) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 792723697592205320) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443580601) (lf 1108015258624950360) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094462613) (lf 1008918477656555596) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 8265060184905422045248) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 9076536755975767752724) (lf 1810589) (lf 1810589)) (lf 3522847)) (node (node (lf 127005875364007) (lf 900818891721736244) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 1107970730014720014) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 108857557303328) (lf 16443613413) (lf 16443613413)) (lf 3539285))) (node (node (node (lf 1543626759) (lf 864780749122306076) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 9371720695450234617886) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1044936279022436408) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 1062946276331159600) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 954862087988478004) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 7084369475098456277038) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 101160975794184) (lf 135804116066455) (lf 135804116066455)) (lf 8523800687)) (node (node (lf 18143888187405) (lf 1144031966183538774) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 9371900864724097204300) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 9076843000750429503508) (lf 14967038111) (lf 14967038111)) (lf 3424565)) (node (node (lf 3825606693) (lf 963875883574804544) (lf 3825606693) (lf 3825606693)) (node (lf 963880284776317062) (lf 738675561106538518) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 7231916400593078714404) (lf 15638257863) (lf 15638257863)) (lf 3539291))) (node (node (node (lf 13624254603) (lf 864777994168983582) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 7527136360068471586846) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1044943975603830854) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 8781541999571487998020) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641530511650192507012) (lf 1008906383028650038) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 8264961099116549947444) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 129749620555784) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 86441664369572614550798350) (lf 774706007527227422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 107762541953032) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 891795195497594902) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 11611234443) (lf 1144037460855996512) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 96767425511456) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 7674728330355460833316) (lf 7449976939) (lf 7449976939)) (lf 3211639)))) (node (node (node (node (lf 1335431) (lf 107212988153886) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 7084360458003596869660) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1107975678689460260) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 792724799788285990) (lf 909359) (lf 909359))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 7379481350381815316524) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1108019659154571380) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 8707908146763358076998) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 1144019866924613667) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 8265042165009354391606) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 747678904554356756) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 1351717) (lf 1144008873553674284) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 698140415144149006) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1071953475719790624) (lf 1876069) (lf 1876069)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 117657945423939) (lf 10000375941) (lf 10000375941)) (node (lf 105015240155303) (lf 7896125283639350624284) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 936845489918836784) (lf 121510062301381) (lf 121510062301381)) (node (lf 909361) (lf 9002839867066505691184) (lf 909361) (lf 909361))) (node (node (lf 114361021612172) (lf 1008901984982138926) (lf 114361021612172) (lf 114361021612172)) (node (lf 93694038668630720082395158) (lf 7822338316140471222316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1044925280483049480) (lf 1761367) (lf 1761367)) (node (lf 16510681272) (lf 9076897092324469669996) (lf 16510681272) (lf 16510681272))) (node (node (lf 101165338640532) (lf 963886874261880867) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 8265105220901695832128) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 747678907909849108) (lf 8523620447) (lf 8523620447)) (lf 3440941)) (node (node (lf 1035927981061849222) (lf 1008905282778824756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 747682760227078164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 130849266401312) (lf 16443547813) (lf 16443547813)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 954848888547205148) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 9371729702649489375262) (lf 4362477615) (lf 4362477615)) (node (lf 7449665551) (lf 1107986673805738040) (lf 7449665551) (lf 7449665551)) (node (lf 1108019665060905138) (lf 9003056039848619868208) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10182981059645553156100) (lf 1008905279020490804) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653869361651925158) (lf 7527136368864564609070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 107758045659144) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204243140798)) (node (node (lf 85837127663780156267462668) (lf 711654513232298012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 9371909876321398472788) (lf 8523341879) (lf 8523341879)) (node (lf 6510338081) (lf 82469277925398) (lf 6510338081) (lf 6510338081)) (lf 3359031)) (node (node (lf 7046897701) (lf 963880281621315656) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 882790749182656534) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8560081973902582349860) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 42333143932939) (lf 900809546275553310) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308953267) (lf 9371810767442782191646) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 1107994370387132486) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 8781587035567761784900) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1144014369366499382) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 7896071253637961613364) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 1108015258624950280) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 999886538786652302) (lf 864778000074801182) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543153) (lf 8255111176) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 747687700647411744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 8633859947400709554314) (lf 6715326497336932417564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 127553751547936) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 891802892078989348) (lf 16040943819) (lf 16040943819)) (lf 3342711)))) (node (node (node (node (lf 1335443) (lf 100065759223862) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 7379517370382741323804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 882796796832153638) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 828753596807315494) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9961448981879698046982) (lf 954857689941966892) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 91262015504392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421687) (lf 9076861042636729712710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 918844280247222339) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 9371954895824997842998) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1071938082556870676) (lf 15101305037) (lf 15101305037)) (lf 3473693)) (node (node (lf 810742502000967812) (lf 900815593186852910) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 828747553117241358) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1107986671322202144) (lf 7315693637) (lf 7315693637)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 139648916717694) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 9371900838335818137628) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 1071953478740197424) (lf 130306960629957) (lf 130306960629957)) (node (lf 892977) (lf 8707746005082144538672) (lf 892977) (lf 892977))) (node (node (lf 1543675923) (lf 1144009971319988270) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9371900847131911159852) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003847) (lf 91265370996744) (lf 65426781003847) (lf 65426781003847)) (lf 1007723)) (node (node (lf 237595) (lf 1008922871206674499) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 8265060189303468556360) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 792714904183635988) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 2617548809) (lf 918834389742878774) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 81372115566612) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1108016358136594464) (lf 7047274567) (lf 7047274567)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 1008892084880957468) (lf 13355901063) (lf 13355901063)) (node (lf 532529) (lf 8264952079822667284510) (lf 532529) (lf 532529)) (node (lf 12322920488879407022094) (lf 107760394633284) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1675403390463279156) (lf 7674728341350577111096) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 117110136283283) (lf 864791194952532022) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 936857579513495560) (lf 48934106603593) (lf 48934106603593)) (lf 1040449)) (node (node (lf 990878240020267148) (lf 819740904289386524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 85221680726024) (lf 12953575607) (lf 12953575607)) (node (lf 6510288929) (lf 7305649325995941199894) (lf 6510288929) (lf 6510288929)) (lf 3506487)) (node (node (lf 7046897673) (lf 963882480644571212) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745223) (lf 82471627194390) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 7231952429390097743908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391))) (node (node (node (lf 9887797121270128132100) (lf 954852741804097566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987412517) (lf 8265042151815214858270) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 130852286480472) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 1098986069003272260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327047) (lf 918839882200670272) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953526425) (lf 7822320306140008218676) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 8707601870102859120652) (lf 1810587) (lf 1810587)) (lf 3211529)) (node (node (lf 35736342749213) (lf 963857191877132318) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171377) (lf 134150821412872) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 1044925280483049504) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362699792580) (lf 792723704772952100) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315497005) (lf 936838888352776228) (lf 7315497005) (lf 7315497005)) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 7379472334386467536924) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 936838892849070116) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 9076734923155465437220) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537246853) (lf 963877533244899358) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337380) (lf 7896161313535881281566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1099005862830047336) (lf 16309215443) (lf 16309215443)) (node (lf 113039213249465437307715638) (lf 8781713136357328388164) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 100615582834835) (lf 963875884313002048) (lf 100615582834835) (lf 100615582834835)) (node (lf 417835) (lf 9371909858729212428340) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1107963581577822222) (lf 1728667) (lf 1728667)) (lf 3391763)) (node (node (lf 319523) (lf 819749700382408748) (lf 319523) (lf 319523)) (node (lf 106115624272048) (lf 792718755963994124) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 828753594659684384) (lf 1892515) (lf 1892515)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 109961363914819) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1071947981182058534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 8781587019075087368230) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745353871) (lf 1008913530458210348) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 7527136367765052981292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 127550328406024) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 1071984262045827160) (lf 16577896681) (lf 16577896681))) (node (node (lf 7896026202252887867526) (lf 1144024269602144328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 9371846814931498893376) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 7674584206371291693076) (lf 14832803997) (lf 14832803997)) (lf 3440927)) (node (node (lf 1368103) (lf 1144009973065302062) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1062934733740933134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1071964470836232224) (lf 16443580645) (lf 16443580645)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 878288799225069596) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 7379472335485979164702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 891813891691561016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577299093589848621104) (lf 8781541988576371720240) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 12013723795) (lf 900818892459933748) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 7379508373079091216430) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1044931877552914440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 15839494332)) (node (node (lf 1269907) (lf 1144031961552699427) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 9371909869724328706120) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1044916484390453268) (lf 17114603743) (lf 17114603743)) (lf 3522863)) (node (node (lf 3825524745) (lf 900825488791502912) (lf 3825524745) (lf 3825524745)) (node (lf 127008023060679) (lf 1098963531162615828) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 747687704002871332) (lf 6912794663) (lf 6912794663)) (lf 3440987))) (node (node (node (lf 1006739467) (lf 810734798842003486) (lf 1006739467) (lf 1006739467)) (node (lf 105564995961004) (lf 8264961087021922041886) (lf 105564995961004) (lf 105564995961004)) (node (lf 663629) (lf 1107993270875504708) (lf 663629) (lf 663629)) (node (lf 2007269) (lf 891820484265033796) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235077) (lf 954863182198366262) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 8265105211006091182126) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054346977352) (lf 1107994367903711240) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3219847)) (node (node (lf 18144022421519) (lf 963856092365504540) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819292319) (lf 91269867290632) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 6494001593950499291158) (lf 123709958095056) (lf 123709958095056)) (lf 3506491)) (node (node (lf 7181017131) (lf 1144030863786229844) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 1107970730551590934) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 8707691955289546227748) (lf 15638241481) (lf 15638241481)) (lf 3195253)))) (node (node (node (node (lf 1597573) (lf 85772108062748) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 7084333436405832597532) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053954476615417994) (lf 1071946881670430756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909419) (lf 9076861023945032040484) (lf 909419) (lf 909419))) (node (node (lf 13758603405) (lf 1144003926154002462) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 9371909846634584522782) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 1108015261108060268) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783975) (lf 1044943972181147718) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 1008911880586788928) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 8265006136212335362102) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1071934784022446094) (lf 6510321749) (lf 6510321749)) (lf 3277077)) (node (node (lf 1368227) (lf 954857689203769388) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1098963530625744908) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 882802288551657504) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 116558433779779) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 8265042150715703230492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323595) (lf 828759096714264624) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944145) (lf 7231952435987167510576) (lf 7449944145) (lf 7449944145))) (node (node (lf 14027202701) (lf 900815587818102830) (lf 14027202701) (lf 14027202701)) (node (lf 65424767508503) (lf 9371810775139363586092) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 828752495148040200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16510779624) (lf 8781713156148537688168) (lf 16510779624) (lf 16510779624))) (node (node (lf 101165338640532) (lf 1008918473160097859) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074909) (lf 9371864829330008408128) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 6494001592850987663380) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 819750800901554310) (lf 918833290231250996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853765) (lf 698140415546802196) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1044943972181000224) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 864776894858919964) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 7084333437505344225310) (lf 3288719405) (lf 3288719405)) (node (lf 5436399631) (lf 1062950677531951160) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 1071953475720118320) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509587) (lf 963869287243235380) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 7379517380278345973806) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 1044936275599491080) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 115457101795695841518534718)) (node (node (lf 85835946946058649289785356) (lf 1144037461594194016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523358271) (lf 8265105227498765598796) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 9076861015148939018260) (lf 17114587295) (lf 17114587295)) (lf 3473717)) (node (node (lf 3288637449) (lf 1008911879848591424) (lf 3288637449) (lf 3288637449)) (node (lf 1035937878814244998) (lf 747682760361295894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 7305703376888051138596) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 11476787339) (lf 864780749256523806) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 7822284265248361283614) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1062958374113345606) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 9076689904751377694788) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 1008906378532118582) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 7379562419573154644020) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 130849266401288) (lf 1007709) (lf 1007709)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 783713206781984798) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 108862053597192) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 9076689879462610255894) (lf 942181) (lf 942181)) (lf 3408193)) (node (node (lf 15772000427) (lf 6346391615862070296604) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 107756703186971) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 882795692824231972) (lf 16040960235) (lf 16040960235)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 98966986489908) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 7379508363183486566428) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 792724804284579878) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 8560081975002093977638) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154239499) (lf 900827139401121836) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 747678904554258440) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 8781695123058330501190) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 1144019869408149568) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 9371846809433940754486) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 828743699054985236) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 3557138469) (lf 810743600639279150) (lf 3557138469) (lf 3557138469)) (node (lf 1663171) (lf 738675560569667598) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1107982273275625504) (lf 7047258181) (lf 7047258181)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 117660831645782) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 8265060165114212745244) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 96767425839152) (lf 130306155323589) (lf 130306155323589)) (node (lf 893033) (lf 7305793455477668479024) (lf 893033) (lf 893033))) (node (node (lf 13960085646) (lf 1008901980485607470) (lf 13960085646) (lf 13960085646)) (node (lf 93696104730989123407855654) (lf 8265060173910305767468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 792724797103849480) (lf 65426915254343) (lf 65426915254343)) (lf 16376463544)) (node (node (lf 12349284502) (lf 963886874261880899) (lf 12349284502) (lf 12349284502)) (node (lf 12953559197) (lf 9371909865326282195008) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 8781397857995132813332) (lf 6510338079) (lf 6510338079)) (lf 3457325)) (node (node (lf 8486322024707295297670) (lf 1144013271600185396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 792718756500865044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 135247849783328) (lf 15369543845) (lf 15369543845)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 963856087935901724) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 7084360459103108497438) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879407054918) (lf 891820488761327684) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007157) (lf 9076843016143592292400) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 7822284274044454305838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 1044942872669356040) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140203706269886)) (node (node (lf 103914386137229) (lf 774704908015599644) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 9371954912317672259668) (lf 4228243487) (lf 4228243487)) (node (lf 6510321753) (lf 1107967979624333334) (lf 6510321753) (lf 6510321753)) (lf 3408183)) (node (node (lf 7046733833) (lf 1008916277895102536) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 882787998591647766) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8781442902787499622436) (lf 16577781959) (lf 16577781959)) (lf 3195235))) (node (node (node (lf 24740957888517) (lf 900806791725080606) (lf 24740957888517) (lf 24740957888517)) (node (lf 8929043885775664726162) (lf 7527172388865490616350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 1062963871671484496) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260727) (lf 1044942872669519940) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957885309060) (lf 900825489529700416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 8265006135112823734324) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 1107962482066194444) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 999903581552459926) (lf 900806797093830686) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543137) (lf 127553751547912) (lf 4362543137) (lf 4362543137)) (node (lf 1892581) (lf 828752495148040224) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 1417261) (lf 7084261378811794538524) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 129752774836256) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8560181053094384680996) (lf 16040943787) (lf 16040943787)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 107214598766646) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 8264961085922410414108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 891803996086911014) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 8560118003799113007142) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671480971) (lf 963864884028997667) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 7084369473998944649260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 101158828113928) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310323415) (lf 1071971067906162768) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 954873077803057219) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 7527172407557188288576) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 1098959680723746836) (lf 1843421) (lf 1843421)) (lf 3490077)) (node (node (lf 1026919682631049378) (lf 918829991696367662) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 882790748645785614) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 891820483057057824) (lf 7852564549) (lf 7852564549)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 139648178307139) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 8265105201110486532124) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1071953476592713776) (lf 130305886822541) (lf 130305886822541)) (node (lf 860241) (lf 8781532981377116962864) (lf 860241) (lf 860241))) (node (node (lf 82814444134824463330082835) (lf 819754099167117364) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 8265105209906579554348) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 1044926379994693640) (lf 65426781003799) (lf 65426781003799)) (lf 16443613405)) (node (node (lf 253979) (lf 1008922877850550356) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 9371864833728054919240) (lf 1548469) (lf 1548469)) (node (lf 1040479) (lf 8560081965106489327636) (lf 1040479) (lf 1040479)) (lf 3408175)) (node (node (lf 7046750245) (lf 954863186761908278) (lf 7046750245) (lf 7046750245)) (node (lf 5839069255) (lf 1044920335634071572) (lf 5839069255) (lf 5839069255)) (node (lf 7986864231) (lf 1108019656671526944) (lf 7986864231) (lf 7986864231)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 1008913529384468508) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 9371756724247253647390) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879004368910) (lf 1044942876092203076) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13724904574675183108148) (lf 882806687940509752) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 864791188510081078) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 8265042160611307880494) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 108857557303304) (lf 53332287348809) (lf 53332287348809)) (lf 8523620417)) (node (node (lf 990895282651873428) (lf 864776900563173404) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 85222083428360) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 7674584207470803320854) (lf 6510223393) (lf 6510223393)) (lf 3277113)) (node (node (lf 10920940896786848202788) (lf 1008918476918358092) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166964745) (lf 1044920335768289302) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 7305739405685070168100) (lf 1908841) (lf 1908841)) (lf 3375473))) (node (node (node (lf 9887797121271134789636) (lf 954849988058832926) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412501) (lf 9371846796239801221150) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933395) (lf 130850138996824) (lf 5704933395) (lf 5704933395)) (node (lf 13798732086116386390102) (lf 1107993268392230980) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447049751) (lf 918841539252813888) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 8265042163909842763828) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 9002803818478277361676) (lf 1827027) (lf 1827027)) (lf 3260681)) (node (node (lf 53328528793629) (lf 1008893188150919198) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118384) (lf 135250333057032) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1062939679260966944) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 90673421238059478307651620) (lf 7895918118056491204636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 792723702625468452) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726093) (lf 8560226089090658467876) (lf 15906726093) (lf 15906726093)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p26343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c34245738b863ec21e9cd271c0e16940e381d91b8a37440c785cf036a06cc7c882a9046e380c2f48d0b008a3e6c6f9839507ea37b401580630e021dac3fa86cd0ae612d41e94d278b4a172c3558dfd1bc2071c7cd8dc51be6063c0da82d11f3e357c2f48779008e0fd43fd8ded0dfa00ac03146878b860e3416d84c10f121a1c3f3c7cf0fe5061e0c781b48177061c1ca85cd0fce381c05d8dc5038e37843568dfd1c0a192c1e7877d8056124426b865b0ddf1bbc3be40bb830e1f9c70385cd072a38040c781b503660aa41b28dfd19f6378479e82bf1abe12ec05d83ce99f707646e88f910c52380a3f3c5cd072a1aac6f081c71b8a063c0da83a58d320f4a05dc047180e0e2c01580630dfa1bec3fd87f90ef21c4426b83a5074e040c702841f091a124c05d8cfb1a4e00d414c802101ea01ac0ab83228d0b00ac26b85ed8d0a018a0c3ce011be60e3432e85b90b9e17242e58dc51c06381c0c381c70bda37843568dfd1c0a12dc366864b0fad19760258dfd1f36378435586ad1f66381c7028dc50b863e4c25b864b0f061e243fd87cf0fce1fcc32d865d0d061234248849504f20acc6f68d271abe00f47d14f9b838e07646e28dd1031e3e6c0d94fb180960e3425c8fb107893ece025838d031e173c79e81b51abe0aa41658e0705b613047d8c7810f0e1fe43ee86fb0e263ebe031800102053eb600c80929f2b3e542734fab8bde182a7d4c2cb03693e9e2f786209e6304b47984fa58d961b3478a8e029f4704b47b84fa18e321c927afc1f306450f3e6f683f5079d1a167af87788d03055c07a45738d0a15cc3404f9f8b9a0e5434c86a707a238141fa8ded1f3b00ac26b4f9b9f2208dc7ccce0308aa342a7cbc5cf1e793e562ae8d7a9f270e342e184b707893e4611c8f3684270dbc2a781768413084c10483229f1f3bf43c144d78716167c24883a689ab135427f84d69df7124c1d3462587261892080c38d078a040477d87869f1b12e44ea42db8b8613041e242d985b20c5c16d4f8b809a059c08041218016001c09043cb872a0f2a77dc7dd0e250a9e02c83ce85470a9c18882a28fdb017c77d47d78aea19fc3eb87fb0fd93e2627b812986d21b52092c129002604927c3c6931e713e160c6803703393e0e06080ec9f030c3c36b47378fca1cda39dc7750e753dfe0f1822e9efb16dc0d244a5894a142a163c5ef0c3d0b0e16382c306453dee4ba897105c225ca7bcc36505a53dde06081229eeb1b6c4c04f7386c20e0a7b8c0c101e53b6e36d89d09017051476d850a8ad7063c0dbc5d9036d15a62b584f70ad11da6405830d0eea1da27b7c2b91edb20143acc7f70eb105860a181609ed715242b14f69890619520f6c19103da00827b3c2390c413d961c6805307891fa63ee87e89ec709b41914f61831e17542c94f5f8ff61bf27aec7810ff21bea3d4c7f70f513d6e1c583a49eb31fe43c04f5782fe25ba327c64f0a1519ce33986c49eab03040774f53881214442114f518a9e0dbc36b4ec986ce3b22351c54b0d461b527a7c13f06ae026c0b64177828a05da276c3630a8e1b542e883390a3e1b1c2f780f68857151c7a64425884a13b42154f4d86c61b5a7a5c6f30e4d0e2629486c681ef1b14363864d0b5a164a078c0f1001603da1c3c389061e0e1a373c03d07691b9600286e70dc93d262fa840e899b01742664f478d121b5427f8654899b0e5426685d707a53d161b686d89e8716a41d94f418b5617a279fcf1d0dfd3cf60c782c903693cee17a86b49e730da43694f37831e173c0d94f3584ea0c8a799c523088d1ef61ca83f70b9a0f42375c6eb0f7a1392798c0c1024d1d7e3ee875e9e5f0e4c0c6803f00413cb624684e49e570fd4791443d8b5e10f41dd47eb83d6086a377c6ef0fd52ea65d4850a9e5316dc01f83b69e4f12d42724f2587ee3c8e2e68f1a9e43030c1914071829201c278fc23504660c8a78ec7dd0f790f361ca83cc9e370e541e74f0d831e06d42e785db08011c8e78687229e33116478bc6f50e513c562f7861c9e2717640da4f11831e06da787c0c102413c3640087d081b7036c073802082bf149c0af4f0b872a0f4a784c3950bb60f4a77bc1431ded3c1e0c785db036d3c1619b83849e0717ec0ff4f0186720e1277ac1431de93bfe398879990021e623a9c77b0e1f1f7438746f98df21d4a77ec7fb0ef13bee2ed81b49dd71f443d7c8010f5d1ede77587ae8f3f1c643e946f58dea1e7a399c7fd0e651ece3ea87b68de71bcc3d94ef98f6e1f543ae4eef82863bba77bc52b1deb0cdc0b04ef38ef21fec3dd4ef18e9a1fdc38d4eef8a5a0d140b04eed8de61d6415c4eeb90021d22774c1eb04853b9e2c185890c393b962bb85790c391f8e37a87e29dc70b7418e82469dc306440c983229dbf07ac1104ecd86923b3276ec76f0e331ff438c4edb819205da3a5c7fd0e953b661cb83990a153b5e23e84c69dab09b4769c1eb06760c8a768c33d01c23ae2767c16102ba0cf40794ecd84d60ae2765c0e902713b260a2810d02ed18962d983b88c47188c2c086248e8f1be43a34ec7822204da762c22f100e1d0e3f287428e7b200439e4ec3818200820bcc14502f13b0624084ae9d7f1db475ec8010e453aee404872b8faa1caa3ffc8010ffd1c7e19d821c8def1bdc38f415f8286038c0af4eb98286057a75bc40b0881) (q (ReplayFast.packedGroup 6 0x139a6fdc5010ac535ee25c84bb1bf534960a68d248c4b12a4312417b8a9e05ea400cc050a151ff61b28ee28ff716942f447f98b5e0eda3fbc36505a91fc604080208fcb15240bc47dd8a3a159a3edc4ff095d1f6611c87d58baa06ca002c70f00091f3e4e7897f02fa25a21e8c5db07a1129e76c84a68efb0fa43be47cd82863b3a343c0510d0d1f2e1c98d7a85b70e3416d44ed89da10aa3d0c4651ea5054609e815082db04fc0b64153827a054a0aac13d02a9053e09e814e87470e2c1d1478385c23b320b7c13f02dd05ae09f816a878b0e341e246cf8d721b3a3bac3e70f0502fe3ba80be8e5b1dd439647218eea1c823b2c7d50ec91e563ea87a08ed71f543ca46f18ed61bc2380c76b0e011bb63e786ec8f7f1f3c3df47938fca1e4a397c7e50e5d1c1e3fb87068e9b1fdc3a647638ffa1d8a384c7fd0e111ba63fe86e88f1f1ff43c7476790021d9a3aac8010ea91f263ee87f08e071fec38146e38ff21b8a2bac7db0ae91f1e3ec857489eb1f3427a47c58f8e13d23e1c7c909e91d9e3e184f48ecb1f2c27a47638f8a13d2186c76706191c2e3b2830c8e131d8c18640bf8e1602fa383c709017d1ba638380be800b1ba400246e38dc60012376c6ed00091bc637880049df7174c1e54ed58a423daa2e1c3df0b850a9e1ca82a69c0f06347be4e058a8e3e02701c3971e9138062a08f4e8dcf0e4c373443d872610f26fec3931e8537ce02d8f3c9bdb173c7a040cb828e032a0fac19103e906ce0c781b28363063c0d8440f872e103a0adc14302b505760a1815c82c7050c0b141a5831a06920d1c18d0345067e0c6819e834306340d041af831e06ba1dac39307690eee1c983ba87a30e541e84277832609da245c399091506760c6819c82eb05140ba417b828a05ea0b9c14502e50ede1c983b687670e4c1d9410180b604026f0c05b1f2d0f3e02b83ce8d470da43514dd180be3c1a6e2c3931e5135ee21c83b69abf0c7418c82d49a170414010464d8c9a1a92112c09f0041087e10f8313044932c626b8ef309d11c4e27a830d0e261f2a1d2c39507491e0e0188efa8f03174c78d476186ca3b52389c7d50ecd19fe15f832285a317442f785928203063c1688f1281771b943c14001817632c40ee8de10002012c6f68df280031d846e880bb1962072c6e2818f0002017c2ed81b30472380a000c0bb1be632c40e58dc5031e07746f087611ba200047028d5e800302ec6f985bd071a32c41f08101096a0f143c387dd0e261e043fc86fb039637146bd80571a16018c000867e9af702ec6f985bd071a32c41f08101096a0f143c387dd0e26072c6e2818f0ec237446bd80011c0135ee65880bb1be616f41c683e1020212d41e28c078f021fe437d80628cff3e2c6bd4101817632c46f981cb1b8a063c0ee8de10ec2374470280bb196237cc1f085bd071a072c6e28d5f0cfe015c6858dfd09720f143c08d7b0ff2059c37d8c0702010b2e0c782cb0bb206c233fcd5f017632c46f983e1039637140c781dd1bc21d846e885df19f6381c2608dfd08063e3417a81af046a08dc33f41b5831e06d40d982bf1e3d380608182a91c0133ee0c78cfa9f2b1f4c3d3c7fd0f4d3bee1c585971df537fe76e83788c9f0e346ff44a78c9e142c064848a894b129c2524f8f892e0e9e1c583a69c0b0b2402d8e019c0206ba701c62d1c0506de02d818f05a206da700c23704723e62693c18f1a4d37fe25c83c49bdb01246f6818f1b891fb60c782cb0fd937b602480471b8a357c693c2c90fd933ee2ec8fa88ec3190405dccb11bfe37f43b085cd01760f541f48ded0b5217a23fac523095d1fbe2e485e88ec337cc05d8dfd07be32c232fc59f092e197a38ac5470acd1c164008761061902ee6ff80bb00861c1402f805d1b8a357c65887ef0d561ab46fe8e071c0a0acc2e284bb0c961a0c3f887f50fba1dac37f87151f5d301e00080628fdf017c6e28cb1038e3782069c0bd092600c406947059bfe02ec3828df319621aac6fe8e070b8612dc3c087f90f723e523c4c49509c91c166f08cb10f12010c02d80571abe342c6f98dfd097232c43f780011af63e2c2ae87150e0a139a3f7c4b900c61c043b587c11f291f9e2d28faa8f13071c6e247858b1218822b7c38b0add02ee05d8cb08ef3063c3f644b38d320b62258c4b109f212ca2b7c493006213943dd87bf0ff61f3c3bc87f3074e15bc34147118dde197a382c76b0f8119fe6bd8d5f180e342c0b9816714f502767c784d68007013c1c684b902ce0f14080878500061fbc382809c87730e4c1dc459b8af218822b9c5050a02133a2b6c7f90e210f4e05e8102879f08dc79b40bb9bfe02ec2b6856f0b2a1e24703859b1c020f4c6f086ad079e37f47028dc50b3e01246f685730b9a17246f98e031f2612dc366867e8ae701242f483f50ae637ca2cdc59b1c0a1ab46f081c719f637123c4c6a71a4e38142cd8e008cff1e243f3867e9f47045409b4f9f8bde3e6e30e86858d12164a2e1c04b1f2502ee6ff80bb0b4a349c1e98de10d5a37f470283cf1b8a01243428ded0b8637cc2e6865d87ea17a22e1c0bb1a4e381c1e98de1079e37142e280490d5a38143258dfd1f2612dc32e87890b921f3c70187f30d9a19fa2b9cf93096e1e243e787f31f4a19fa1e7c6ad1c0a37f4703818f0b9e06d479e82a91abe15cc6f98395079e) (ReplayFast.packedGroup 6 0x3f2e2da819e9f7b1bdc0a84fbb811a05827d4c4af09563e3e01e87f8833b00ec0ce4f298cea0b5a761c5ab033d3ad62908ef49d6314840b04ead80ba0f3274ec2fd026d0bc61ae82f1070519762d4865c82b300d407a814302b2142a744c0551d85398e3b387a50941396e06182769c5b08bc3a1870a9c1f0dbc2a786d499eb151c36a42bf892e3ca2081c2bf020633d411f8e2d037a396c707423f80ae08fa72dccf50092071c0e581c31cc63ac472d85ab1fa61ab47448fcb0d853a2667a8fa9007e3ef47444d118e02018a15fccf5057e38b468881bd1d3a00ec7074ea38e0a1cc41014e9d9a220afc7168cf5037a071c0e58e0f1cc63e3c75847858b061e12688c2bf1c5a33d468881c71cc5353e01383e9074d344667a8d4f1a223ac415f81cb1c5935ce2db8fd69a230afc7168cf51a2206f47074d118206172467a80271a2201142d58fd30d5a3ab475a849500c61bf437f8efd1e3a135c2748e890ab6340c75142bf99ea344402282bf1cb63eec7588fe31cc63ea46f086ad1ae63ad47ef8d4f039e383c6f683d500c63ab437e86ff092a3bf478e84e509ae12e474e4fdf9f763ac47f18e63057e396c67a8fdf1fcb00ec7c74fe399ea0afc0ec8e5a9fc315340bc4fdf839e383a328c65104ed3a7674483f51d391a0601a86809f0316dc01f8f809fbb00ec2da829b03453f6e3d884c29f8700e41da4fbb857e3eea766c5b7007e0eea2fbc06d1c050afe15f8d108b4717dc0fa42bf820608e42ea859b020608e42ea81b300b6017c00381b119ea323c2d18eb103ba075c7318e0f058a0afc7e145a39d3a33d40228103191e168c7668e6303a6383c0d081a3041a081c136832306d2188a766cd731d3a33d47d482f505e63ab426a84b9139a018c3708ecd0dfd168e67a83d507b6168c2f44fd9852e068a7ebc03f07711f2e2d483f90f953f5601f8fa48c4b00f431247cb80721f2a7e7c47d1f9b109c7e4c7930f853efe2d48fbe9f5333d40118029004e383c6a78f8f8b563d0e14a81a29e47017c7954eb380ba3c8a153c5cd054d340e1fc85e88fab102c2fc47bd84da0b5a2d1c5a91d11040e7598cf51e86008c7c78eb11faa040c6818039006e00d47448e0f1a9e06f40e785a31c5a396c1e78d11008a018c37e8efd074e3ab2081cf8f1d62008c0038cf51f52396c0e181d9039e38b47318e0f0b9e378401f803b030e35cc7448d4f0552011c05e80630dfa1bec77e856d020612d43ea8ea30f7a3a7425c8eac8fab11343ea8e9c9f533e3c7588023000e33d47d48e2d037a071c7078e63007e3a247d48e2d19ea01247decead00c61bf477e84d70d5a3ad2153c3f7054d1f567928ea308361f547564fa9879e344422a8fa91d393e3e011800719ea076c0eb8e5b1c1e00fc01d8e891a9e3e3c74e844d08aa3a8c0568d109f1f165c67a83eb03ae383c0ed8e5b03ba398c0e58e2d191e3f242ed8d11036a0114106829300c6067c37e85b51dfa3e3c75a4f439d6633d46478fbd1a063d0c7e78e0f1faa3ac40e581dd03b60f847168e631cb63f3474e4fd59f9e383c2d58fd39d5a0f5467a83df1d3a3f462e685e89f9f33d41ea81d7037a3ac47168fcf1d3a017c7914fcf99ea0f7c7564fc580b63e927e0cfcb036a15dc0d181a1051a081c78f8323058a06ba7a1ccf5004a323c7e28e9d1e86344402280630dfa1c0c7e08eb1039607740ed81d71c5a398c72d8e0f1f9b017c2ed81b51f970834149819c9f8333d40338fc11c1e06f4716805f1f5311447d44fc18b9a33d401285ab034207dc03e84111f7e3a2420d8ea307ee17a27dfc3f5076d3d0e67a80251f923ac47df8fc11cb63a8c1e78e2d037a01240e38e0f00c6398c2d586ff03463c7414a82971a9e3ad4756855b1e853f2602c8cf50396076c7168e5b046e3f1e2ed81b29f8b33d4647844d1d4611546888fc11d62072c0ee81db03ae38b47318e5b1c1e015c11b81af03660afc16285771f87068c0d08293040e0c8a7e0cfbf015a396a7dfccf5191e070c0e78e2d1c1e015c7d24fbd99ea3ef470781bd1c5a073c72d81d71d620f3c6888eb3015e11447514fbd99ea3f047318fbd1c5a072c0e18fbe9f8333d40ec81dd1f7f396c758820f1f5d3ef67598cf5191e3ef472d81db1d623e9402f80571d3a11546884fbd842e083c0d08f850aee15e414681b51e3e00440d881f5058a0c8a10bc293042d3eee3208e5a9f731ea43e24fb78b6a068a7dac4f709a53ece19d8ede9f6304240654faf8b5606822b1c4ff0ac53ea67928ea2874f124c1d34217842e06727d2c5cf0b563e060c381b303461d840d04f778b6e068a706c5b703411bae32784b901771bac3c3402d817a019c016838d0176193a002c031071602f400280d288971d5c15c4445888a13ec22547d580623e02112c0c1044a3dda11fc23f0fa935966b284b91c19193e028864e8f9319842c9420b8c96135c34187c90ef501ae10585f300d53e660f98592895312a41dd406b80d607d26bdcd7b1ab93e5e1b083849f1b17247d34f8b892613927c0c49307453df678e87869d9f3e4c25b8ece9ed7147c3604f5386260582160c2c1024d3d3e14c84aa9e93174c7854f43892a13a279ec36f0a9e05e2794c59f074d18fe31f80009e27374c25d8dda9e0f0cdc75c4ee386c205ca706c4c11c1935966b084b71ac93b3e3c38ecd9e3a))) (q (q (ReplayFast.packedGroup 6 0x13b623a85688897112c43a82bb09da0bf45038a1186c60ce41c14a0785fa0e1c1318a0715be1b6c57040e181c2056a503ca110a5a0d5c17e8387049204fc8378a070d72184c0f1833905e20e0c8198317142e05fc19890870cd61b0c150829f01ca2a562d881a0942f1b6c5174a1185fa0e1c131824914222a548378a0706720bc48199089065a0cc47fe8a16a113078c35c861306ae04fc362866b210e05fc3858a16a10f1c2c57f4a07956205fc503506f946205fc5a44a95866e3ae417880e1152a2c5436d8b16952b3ae40668161152a2ac436d8ab2952b01cc837906715fe1b6c5804a11952a2b7c0bf8a11066e058475c82f100e641bc06680e1159e419c56344ed88960aec2764de9832e0b8c6f444ed8ad2147c19c86c70d8a16b417884750c1616242c5858d0b0213b42f482fd1fde1a9435a508181363f5e1178fd708b541fe0f18ea2a0d3194c72d4ebb9eda1b3a4ddc0ff0d9e3aec0b749ad8e0a1cc40ff499da01e08ba4c5c2f90705112e83488750576262c22589d70a5a0cdc7fb899d049e404c4dd81611d7241bc03980cd20ce26b417c838306c61b6c4ec5067865a419a225c337202626ec1a985211d6a3fbc75c807313aa033407f898b20de3fbc4ea901313760964225506784d60b8c0cb828520e20812225c829104a13b436289d90cae19ac33e89ad04d60b8c1969067089541be2fd86c6a0d321d415d906f20fe0e1c17989bb06a6262c12c9081201a41a2842c5b1033d4206414882509d941fe8378339202626ec1a982630492209441484ed20d141be4b0817f13ad41a64c5899d12c227640f181a902fe150c30989d704561d0c40386cf0cfa40b44ea50118d261b52807c72b0e893bde19982f094f7146c7f74a7784b2065c0ff8307050d291e39b907890eb0aec5238875066227e41968a590a5a41bc53583391ff929462da85b10d9125de0478ef690eb41bc535833920fe29fc43a86db14f921d64bb906f14d60ce41c485290d8a17ec15d8a4710f221d42768a7f201e294480881e30c2e404c7f7866b14c629ec52c853b0cfa1da4834813d100627e43998ef700e641e24bbc97714ed41a652890110c2e1b3a4bbd08114fe41a439f906f14d60ce415d8a472026298c1aa897705fa0e1c1c1824906be2944841c1e30352184c1155081a0de29ac19c907f86c60e0c17e8976a0fb149419c8ff8a0f714442fe846f20d541e60f1824f040541a615d8a470bfa1ccc38c82bb148e41ec8378a6b067241a483c86c50a5a14944fc8a791fd625dc17b8a58a0f30aec523906f14d60ce4399907b20d21d2c32b907912ed41ee03980791dde27e283cc2df05e20bdc5318a5904d6065c1435069870e0e0c124835f20d2080a83bc3450d8d41d61a2815ea0e70a24838c74d0e69419e399874b20cd41be82f86e114f941b623c8000a0d71024213506983c62942833c203060e0a22832c5ad1f55417e28f90490dba29fa82ec7a909393de60d58f788577417415d905f14fa060c81a89f8a0bf0aec82f8a7f20c7151c830c51f0ac9417e36e905d857629ac81c8976a06310542505003866a0994801502f84ca0e12811c2f7070d0aee15d902f204640fc81850418a3e0d0c2a383690d8e1b5436b86012081414602e81368fbb11d43ee40838112020a818d0191442414409f856908c211d458f8519081215041a1851f20921b142b28b270a8a1ae41ad8611164619a43358b2115de11f481887670ec61e94401879b093a416e36784b708ad020e0418020a0af1404223502f82fa40bc15d9057203141662d783b8a05f40fc0c0817d205e3bba77ccef90571415e81f90558a3e15942a390538dba28c2828c657209f0d0c28f86c4a09b1024210504b81d212ba824c5470ac9408e1a19023203140c606680d114420d0481850478eb21c9a822c5d50361410e02b8244a07f0d0481f50418ba203da70bc1bd1c2d40fe2908fbaa03340645108181145d40f647d8181124540ee046815b0442086c06f903a857740e415d50218a82408281dc5b1034540e61329024a06f0d8c2a383830d521b527fac2fd0705097e19a825f1fe940d60468eeea0672c540bf8a1c856f06a415b5031811a056a817c08d145d40b628f8feea057102422d4dfb9bf6111a814c2b502ce08c2813c0570041409617e83868577099419a82bb13ae05fc4b090238a5a3eea15dc335200627643088385070e3fdc1ae899d1376026c28f825305be0d6c17c8fef135a275413581a901fe19f415d82310e861d6a810c09b02dd407e78b845a86ff0d74179837ea03b25844e3817d12ed406e2a48ec8a03305fc0be8b248e1709ac0d4870b202f1d0c11547698d7219f41358768a0270d74809501586ba0ce4809c2f3070540461ac835b14a1403e7f38a6b201b0ce47fb4fe786d63f9a805c5d7079512fe04d85410d72185c22d879b0f461bd43b1872d100e05bc25f86cea0131b1c2fd8426a00f01cc0ca821aa00b150407f83bf1e3205ba801c363070940062a38fe29fff0be41c34ffd8cd61b127fdc7651011109603c84249ff319a436247698ed21b3a7fbc2631feb0d7c1c24ff38a423c1a7f8c74d05113fbe2a28564884b0e747f58fd308493f267e484209fdb3f4c2114feb865a145403c8fe981a205527f3c0a70fc93f8e28d85649fbf3b943f74fd78e8e1e8a7e9c7930e39) (ReplayFast.packedGroup 6 0x12ac62184cf092212dc49c4281888e063c60b818d17fa0c540a38143063613f418f86c50d5a1a9c334866b185a0b5462180f5055a2edc14088be8c6722240be890e888f0104011844718622da461b83e90c661df42e785cd0b96305c6198c4300922ae660385c28efb2da46188c3707d216942f483f71866012c324c06307d21bf437d8efd1eb23e742e18c410d4e310a319c44718622da461b800d001e01042d28ab90c6617bc2c986490cc231042cf877c8c6730f43198c349573173459d8ab918652cee190831b029205142e485cf048602a2223c04106420c5401f821b088d2ae661a844f1735111e22385a5075a0fe41fa8c35186611347d58c3c888f2da401e84fd0a0e111c21b8dfd156b19a42574447986e30d41f7814501c62fb2020c321062a088422390b118762e1c0208c3116d200f45db8c37007e2ff40fe81430a06141c0eb81d3037a2ad461c8c2d182e33ec6f085cf1886134c5e88187097628244c88ab901a20bb454d4ab596d200fc5fe803d09fa141c25781d703a630e43568c2c808342c45c38c3b088e008c28484fd0a0e0e6c2ce841f089201040fe8bfd00762da45db8c37095a0fa46a7849313b61dfc59d870100c6012c02480471866305c5e88f09078e04540c3404189fa14241cd844921622e1c61d841f088e0c541908221008200ec5db839b09fa141c55a8c36808313f4284839b089242c45c38c3b088e008c18a832104422da402090b716d22ff40e98c2ca16f107c2ce90b7025a30dc5e883e9008e17b47ad50b7883e2632858c63d21622de285ac1452167038c5fb50b18c7a0c5419082212162190464150b1839e30342d581c303b2067c6128c4f0b9e0bbc0c34ab5895a124c55a50af863e141c67d90ae97eb05345fa50afa07a195284ecb6d007e2d92090c2c90241417602383d2a0ab41546064899829205140544447862a0c841108509028e13f40a4905d18762e1c84e8bfd1132111c22483930042063c60b85870afe06fc6818c3891332ff40fe81470292226420f8c31072600840c78c17213f06f45b4509d862a0c84110889b828e05240d0818d0afa008244cc1470292226444d8020a0ef41dc0dc81cf16cd41de5fd81c316c9417631e83150642088482e81470292309483b8021031a427283bc3150642088482e8c2520ee42760dc8c0ca0ef15f40d0505d828e05240c780210afa18f482a81a1181941560e78b788ce7149419f8672817712dc05d8f929f03176c02f8f80a07b0a5c0cf501d80f2054a80cc4650a2201e40a98fd31d151dc63ac87708beb17d42854ec79dde00d4490411d82320474010429b85364272745c51120d5047e1b3854d023e05da738c40507fa17347854ce986ce04340b948758a9a043c0ba45f388b20bfe37a87b4840b1534087817682370d9c08d81728403081417f82008a4f39c467483db1d150aee29382ba88971b744ec42bb8cd24152071c8750be6038c225901d0576275c29086dd2092276259ed05d0f2123de29085648be7112c07189c6857706044e340e3889621d415d80e3207a406447b81810be642ba56fc52d20ed2486296909e8be73bbc039808f0102021c2f9905315fd17ce5588b3d0bfa195c1948921028609e42968345213e033406b80211d8e1b743638b490b5a198430585ef0be63e1c58a827704d60c8c144836d0e9e291c56f4ec785be0b847638b14a15f4064856c52d20ab0d143624c2f8652093461748f791ee2c7c851901891ef406455290550bfa23da84ec5b5034941561968aef20a714b476848f7954a23dc81e90191dde0204043852d213e035c010834502be2c840398409164a11bc28884110a6e04fc213878d0f2e1cec83c8ad3014a414c3b3830b0406092423c80b6a0a711f459186db164e40261b68e2f8d22152c36a44bd8a961a4426940e1867a0382071c44b10ea0aec071851f097930be0f18202897b05f4552813f185e146403c8541081217f423384270f1a41243ff8799164e1ae41ad86110ece1b3c22b8fef097a2c8a617c17d09da2c7a071c44b10ea0aec82a80e30a420d14777815f011e2c8458f85690a2a01cc552813f08c217f42a08409084e1e348248fef164e2c8c35c86e788fa1d9a071c44b20aa15a436e887520a604fc15d854106ee1484824813901c62d1423a8b3f08121b9c84e851508c23bbc80480af0f1a30bc717848f1c6142ae6af8242a01314841a28eef00e64022247c48f0ecd42a604a80b2a0ab415451050a78a8e42961b686d6a0a70bec22588750576414a851c08f1ddd1c5628f8714a13f0d1475c509d84b62aca829d09d0a3e414c82486dd1601414e0be851f05be0bd48248fef213e0d14829509f8d8e1b142fd8657213e428407f90a3019a3ae482950a384d60c9c14487490eaa1e0c33e8a311566095c777807320cd428636e8b16a13f1b745a3509b868a426c777509d8a3e0b7c57782f520922c2c5938fef06a609ac2a18b2301fe19f415c8759100a1844367509b88760e2284cc617045d425e3c98728a12b0d8c83750938a3e1b1a762c6171d8a1b3a2ecc5d9036142461259066a11717ec84550378672147c81b86c4a11f0ce4178508d86723fd2845c3390d8d422619b8ff49377150c1ad867d1375421e2909048a0df0ccc17b8382a067015c0d74a17849e078c2fe80790405281e0f1809b045d)) (q (ReplayFast.packedGroup 6 0xfc2db8295178242dc0ee805700b6313c5d38be109a23f6425c802d191a12bc24a8934852b3c9460685b7007e01fc63b8bf716f20fe464181dd03460a546274f2580fe31dc5fb8b7907f243125fbcbf7216a3c945d3805921653c9685a8bf71e4a2f8402e90b29e4b2de485d80f917ee02540308f2518c242dc32ec5cd0cb942ee85a8bf700be42ce85d8c6e9e4b05148598b7907d231ea5fbcf25190605145bc8bf701c60fc463d4f2580fe31dc7928c6f028a2fdc07190bb96f20f7c63d5055991a1a9c647423f828e05240c7805f004101fe03f8ba7217e2de411f8c8b981a06f40eb81d3184a320c59d8c4e80ff01fc5c68c8b047e4152645c0ab187508fe5bc823f184a01fc5c684611916083c0e18c3a847f08fc02b805f217e2e9a645c0370a12050c27e814901263834220423f80fe2e3401b818d028e0524010839518de08fc2278ba6847f01fc5c68149006e051c0c68021072a31bc11f844d191501fe03990bb174e42f403f90c3184901fe5bc8049034e009485d8ba7038e42dc627807f00b201546378be100c61bec7ac82db0d56323a03fd0c11fca2f042d58b79004a051c0a48f2f18c2106c5fb814d00c61bf477e8703057e01fc64681f7207943065bc8c0d218243160eb8c82a187015c0208f9b846e3e6a860d0bb174e01cc8608c25079e015c01750c1981a06f45bc50bda17a2de259dcde10b9e140c283805f167542fe2278c6ea17b0fbc63d50bb812a01cc85cc461016542de61281cb190542c600380a8a15f05fc5364f9b8292051402b80a8984f30f40e18c269f270fac1f88c5a9f17017c7e34f838a06141c7b0c05f0bb6349c59d4c85981e075c6424ded95c22c9c1288c1703522c5a648c1d918350706017800716d232445ae80571bda0c5419081c104423ebc83b41c196d207046f6802f19222d742f785c9014a18826f9c015002e17242234ded96d219045bb4c9596de0f745b94c91812a02c244cc5ef0baa0c6c18f85a511323d8434682d698e71a4426746e58b9e1fea067cefd0dca033c1d14b878cc2195244cc18f088f169418f85070bde164c35686ab0ca900be01780b880a71984362402f970e111c01780530c6a32122e0c1d91899111e029802f038202c418a8321088e086c029831b0b820f546f68243113117061538149028e0c54190844704363cbc7c18053005e0c6c44c82430b9e3e2c2e0804b008e2f646f98c5783b2311a2e0c0630df63d646398c6318ae316c2e08f930c9e319c0808bd498e7018c37d8f590dfa3bf464a8f9d192231ca64ac6fd1dfa320444d8fe503b2312a648cf9d1f26324464a85c10202193c5f24f8b8b9e061c0a3850306360c7c28381450d5a1a9c7ee82d7099e04e40914f83804a00ac5c44bbb892602ea5c1caad140a05fc5224447862a13f422386c491370afc7ce8bba888f111c029802f06420c6c058889904860dd4356875f839e0764600444780a62dec31a802e87a70c5418f8ec3113600ec1504375862a0c7c2e78ec31136061c335803b05de0a820e0c63516f5014e02085ef0382014a174c029004a2e0a0e0c5c9062a140c18d84fd0c3a1b1435386d480a701040298b87005e07045bb429b80760a6a0e0c5ef0386073c0ec8c23181631340c785d50b62226c857800f0b25014e5c3802f0642051c18a814904363cbc7c1805303822e2c62f802518f2070c0ec82e91846313464485d5047e061c6f98ba505522f7c02284bb00c61bf437d8efd0ada135c1e98c871fba2efa174c1c303b2308c67d8c4c8383070402085ef0a060c6c36a85c90c3907062e480410bde0c54190821b0b6205240a38f2f09fa0c7c28381450d561a9c25581c103460a84223861d026e1a44349812a838317240c6800f1f35014e0178b87008217bc18a8321043616c47c18149028e3cbc0c68b6d16ee17247928b6f16e60704010859300762d7c24982e916ce014c7c58b7316de02ec5bf42e996e62dbc0c3823f0d1a2d745bf804f017507065b98f2516de17240a481471e5e2db42d88315063613f4283800f03822d9c0c381a3047e0bbc13c8b5d16d6013c17486a7070212ac5be837509222412174cb6b05522dcc5b78b7f1f261e1c12e875f05d107060078b7316de16c4281850703463e2c5bf84cf096e09740e0890b05f22daa7c5c6ab03822daa7c1c149028e3cbc1ea8781186e2dbc5b683d716e530de61b83db07d231a261bcc5707be316a618cb6f07b22db25dbc5af176d2fa60718be897db00f47c14bb7886e3eaa5c3c641005d111e0a38143007603ba1f6c5ef1ec100be0178c3907da30b40ee8b6887db01040178c39186e111c1f6814517da038c0a38149170e00840178c39031a063c5fe81bf182d2e1e1c983950801111e61b802f1872140c2838b87182e33ec62190b117a2134c22383d507ba0f44619444789762da422381470292075c5fe8f2f007630c45db8d4f1de63e2a858c1470a06141c0a28f4f859204ac69384ce986b051c0a184fd0a0e03bc7a780ec87db0f541f383ed186230d4140c5af05012e1e0e58b68967733ec2698f0a9273075c5fe45998b02182a223c5970b3230c401f8bfc850310dc1db402f970e05240a38447050200bc0104649892202ea017c39518662da40258393186230dc1eb802f0c911df661b839518660e4c618850309fa141c35686ab1882) (ReplayFast.packedGroup 6 0x34e02686ab16fe00143568b7d0c96140c6f08b610a0e134c37283d51f36034c02f8df316de2dec3668686809b00143728f9b16ba140c283804d16c2016c0808f9116f6034c26783f708a22dc2069cb5d0b9e3c2c7c88b7b08aa2dba026c0050b9e3e6c5ae804d0ef206c45fb8b6e809b03e418a831b09fa0c7c16b86a70d8900165b9831b09fa0c7c2838b67009a2d840028b5f01a62dac5d382d3026a06ec155807f017a42742568493137d034e5b08b7316ce140c18d831f0a0e1aac26982dd16fe0acc25d8131138100160268b6116ce2dcc281831b063e141c06a8ba70d56134c16e8b7f0b8a0acc25d80050eee37cc5bd86d90c222c6a002c6ab16fe2dcc011803d16da001409d404d96ce01340698ba701ab00ec03f40d396e6051c0a286ab1fca04b45bf8b650b8a034c15480d516da30d40028033000e048c25a813b8d5a082c5be40d5828e050c01e82ef01d9034e2818507028a3c3c092805d099d013618a84fd009a02f45d386ad0d8902f601f807e809b2d7c5b98b6d000a01343568ba700fe001c3538b6b16ce051c18d831f028a0b545bf812b055a171425a856e809b00145b98b5f092600c45be859f09ae1dec3f4804d0d562dfc325865a809b0c5418f8ba705420844761400596e60f541eb85b516dd000e0168147028a23ac00181950b6201fc108803b006e40f40038023007e067c13c8005009a42745bb8b7316be2df42cb83e7074e124c3bd870f1e3a1fa4069865f16c2192c5bf82cd1e4e04aa026c04d017a2efc5c58c8718be124c2cf8d4f0ef61c3c5fa80d4817b072c7c98b85176a30a460e8f9d09261dec38780d5029a2faa026cc7903963082002c02d000616c4108819f04f223ac81e807f007e00ec2588023000e00dc0ca82490a060c6c28387871f3633ec3ec86d909a6013409d8005174a2e8c5c98bab173e3e4c05e8f9c82772f7c5ea8baf17b62f9c5f285971a9e124c3258710800b01140028c7918b632047c985ed1135001600284bb1912319c5e485971a9e02f63a980d2800b04ec0a18145000a06240c5889f10ae22044a3833102d21ae44d64005817a2f240028b90817b01142588145017a2efc5e38bb917023e4c2dd8f9d0922082c1c580670efe2a1c07d86f0817b00145c58b8f17123e4c7ce864b0ddd00160228067000a317c6328f930f123cfc031404d8a06141c2698023213a2dcc5af8b5b16c22d745bf838b01a6124c05e8067009a12ec38689350dc5000e4758b790c9e2ddc7cd8b5d00062dcc3c38b6119f62dfc25d85030a0e134c0c78147029205145b1816712fa221c098802105ea00f478687791862038a001c8eb16f2193c5bb8f9b16ba2dcc3c38b6100be2dbc64a85bd16c6000c1138be28c9f23ac5bc878717f6193c54a805f18da015c6064a9591d62de43c38bfb0c9e302c0148c79008e140c2838cfb1912134c54a86fb00c60f541ef83d118d92a567ac85c31e1231b23c3c1470a06141c0a2805b02023d3a327c1d716f223ac32780070fb232143c38f8318091e1e2268455000202b45cb464f808e075c6048b7911d62a543c38bb3004e0e4c1f885090a0613f4283823f100216f4603864e8f0f16bc1c98c0907e2063c28481470a0613f42838149007a08fc010880100b616f45e684b90c9e1e1c78e8f2d20b20eec21b8402952b075c60483f116f2140c2838f61028a10045f448eb97c22a544758bc0952b2dac54a8b7697c316c403f82110076067c18a831f0cd60a821bac21106e92e9e5f08b6516ce06ec5b54b79974e2de45bb46ef8dde197a606cc01190a11545d281d7172d30062ea82391f4d2fee5ef81d717992fde11c8b8c97c72dbc22a8b7b0baa3e9a5f0cbe103a6071c5fd4be1983606f46004bc1989a075c60048eb83ba23aa5d3cba7184606f46054ba78396075c5fd4b8d88aa2dea5bccb67037e2d9254ac1d503ba2d92475cb7703a6302a10cc5b104320682474c8e902fa060442f48e990a205fc489488d90e6211c0c1888c8eef051c0a488e911d600823bacb9517b211545f145b58b4a3f4205dc5d10c4101fe1088a948083141c27e84ad0a0603e42688c21183e30745da84b90926278a016cb79005a31845fb83d500821bf477e86fb1eb201fc6378c7b01761002020c07f18de012c0168c61008230340198bf7046f0f5403140bb9f3a170c82a407f991601060168c6117ee0f5403f8c770b6a001c0118037007601045bc8bc1017631bc1fb8c7b19061dd43bf87010396018c61280451f8e08dc5d340bb98f616d45bc804b00462fdc1ea80630b6a2fdc1de802d0802318401d8bc109262de4025802307aa1bf477e82bf017632322dac7771fba2fdc1ea85b5190601fc63b8c7b07ee31bc5bc804b0eee2f040168c61092602ee35380bb02051dde03f8c7717ee16d46418b7907ee31bc0168c6118f616ac1ea8315063e32347ce87771eb2170c6478b8d03461aac1504b8d97ee01fc63b8c7b07ee31bc5bc83d5005a31846468f9d0eee3d642e18c8f0ef63c742488fe5189e071c2728c2509722e322dac5b516f12e360808be08b6b177c2da8c6f072a08fc85b45b5805a177c5fb83bd08010a562da8fd8805b2fdc03f8c7707f2320c5bc802d171a02bc0ed8c3a805b01fc63b8bf707e631bc5bc804b07f2320c2de8c7b07aa051c28184fd0a0e05247928c0d1e5e)))) (q (q (ReplayFast.packedGroup 6 0x3da383c70706f11dce3b983788fd3064c340478981f20b5a3c3c4f720ad1df60f783228eef042c6854775828e09bc769475f8e6e1c723a9c05b03651c462a78ec88e1f11f40e6470d830e091a383c76d0ddf3af4700459b8aee166a374c1a905ca384236cc31d06260c8432446a181b2008234ec403086e1002343c1771016049a138c2710ca9068614f82a100760682342c2710cc63d1a340c26f0041197e17288f08cb70cec7698ee104e2164a2b7c523075215bc255464f9c020d5c4ce45c18d421702324cee11f320c8a322c0371f5d18261a5834915a1180e75f83788be700e41dd40198032049a2f6ce0f01763d422f5c54f06de1b622e1c61b0b25170634e85928b7718347a845a181fe14f40b5456f8a0a1102295c0e90961141e34686970b25136621384d78ed61ce2254c353200911461989018888f0d84817420b8a62082a1e9c4651d150f462d48d028583031c16040bf828202fa1d3c1410e0d0e960a086e886eb0cc4140418b867e062a18fc3e91f390afe01882be85d30d047dd4217806e085a148c3610fc9024e1488092809b16cc02642db807e3832168c33921250ab602f83d0855700fc703429786c63d3416886d48503146480e423f8a3237fc80e42278a921592094c5470251086604680e0842b1a4c16b420b89b63b5a0e6c4090a2a13d20e0c4f709fe19bc825418b8cd61b0a0c4c33906c23fd20bdc17901c505a6121824500d2409a0abc6910d6504ee2958160826b18241c441218a821b5436883470c1a407c0b640d58d1e1a12069c36f02f502f62d683ec816b14e423e85f30989027601a81571f5a1a02049c0c30ca1013601e84a8808705f4596404187f20a02017c18303022552016c17f12bd00161f98280800700b400180050086024c014802f0b62001c02081a3052e0132049c093127230e2049c1db039e302a021c00503822da45bb802903a22d92020c04103ba076c61640418b8230e2002c5a5000a0634014802f002e01042e58f9f000a00a40e08093008630f40ec8c508087001401481c1012600bc021805f016a015c22a809c816b315c619409d973a07645cd40938d56010604e8005005200bc00385a5034607040208c4303b2070c62a8c2b1be6173c1778092813b001401481c1005e016c02e8055008637cc613809d08aa30cc0e18c1e813b2e6c0e18b9880a30bbc17d81248083001401481c1005e01045e881d903862f4c5e78df300be015c3ba404180820c7c18d85cf05ba140c2e486d9000a1694014802f000e068c0e085cf00860a5c7f285c9184e0c8418d82430b9a13f428385e505f212bc82c8c370d9a37b2020c005005200bc0038faf0b4a068c00b81c1031a140c18d84fd063e141c26980511fca37cc14b86d5095e19542c986030ff63b3417782fb0126309c366809d00b201040e182b31866130458d409d805e01841fb80b481270c8418d8057048a06c2028c5a5000a00a401780070346005c0e0818d06420c6c18f850705ae010c02b81b1048a17bc2c986630ca9010e0218c91182d010e0e181c7185900a601b8218800b00142e7802916d22d940e68b6b1bc207345b58b610d5a1aac5be8b7f16e61fec021864516e1010e1ea83f707f22dbc5b6805105b600cc04e4029800a173c284850309fa141c0148bfd0ebe37845e680470d5a1aac6048c13182a1fec1ea804307ee0fe440086491805010e32280008053074c0e78c2d008600a4190831b0596410c67d40298636140c02186d7187a37845e881850b9e063c2d2831f0a0e310c59d86ad0b7e1b3461984d9188219541c684c10c96168401440438b9e063c3be844680531f5c4a685eb0b25001683b8c17213e2ff2001c02d000600140148135174d00a618a84fd0d8a1694108866b033d0016002802901aa010c049805f167631440e98375181d010e06a8029000a19d435586a7008601fc108800707a5024e01480d518e21b940498c7d0a123e6c27e85030a0e2ea41ea8005017a0ba406940d58b9e1f6411c801700b622640d840d3808a2ae464940bd8dca0f547cd85090a0613f4283807f007602f40038f91175231f46388c931786318c0228bba805300a403f800706e900a62e78f9b000a00a435580d300be0e943bc40d38a12140c27e8507027500a63728f9b0a12140c27e850700522e5c06a8b9707ee114400040298a06173c3728f9b000a141c0a281d300520e5402f877907ee3c2c11f84d3022a04845ce8451189100a600281d31f3600a46f080d28053141c28184cf000a074c18d860d0db200a47cd80d302d231a463a8bd909761b3458d82f513d505a60028f9b0dca0f540e980d30d5a00a422a8bad172a2eac366864b0d0d024e0a18149042a02bc1fe8039087e024a014c5cf1f3600141548779030e06c4003823900fe00a40218169175a115463a4169800a173c15481b10472061c003807f0052010c28185070ef23e6c28484fd0d5604ee06981d3172e035622a880081a72e7422a8c468087303c64981d30d563142014cf9b05521de42e781b10472061c003807f00861b941ea800501a631f46078c710b8600a460340d38b9e0aa40c3805b0ef2034c15780d5188e04d6356804c81ab0abc18a84fd0d8a11543568b9c81a72e5422a8bd8809b13f418a86c4800b00147cd85cf16ba013406982a90ef2061c5b78df31719) (q (ReplayFast.packedGroup 6 0xcbc0a84c9180ae3cda647c35b02dd321e64383eb07c238da54ac2ef152930f61a18c3c98af0d4c62b470b8a36089a223c335088d0c8619080030bf60c5411040cf8716033a121c3510e1505a61218168897f0d6c25f4a77865a29da646c3412075089602a8224847f0cc411f4acd86aa2b32645c1d103723892633c81502fe2042423c553108d27ee4fd8c6681d30bec0744c8986ea2a7a137c0d904dd211e47488730306211a2f9c0cd025d10fe21f85f2990f38ec1ed8e4298ef31d466a8c7719d532166638cc107b2330a641cb2709c22cca640c17918fb0c5c187829e98f714b43644c7598ea39dc1ed8e8e98f331d466a8c7787b2337a63ac3e107d6399a638c5110a1e2ca2137c48904dd31be4e584db139928ce28985110a1e28ca636c2fb027131a62d089068117022c010426f84de3ec2633c86f02fe21324fdc1810306210a350c0350d4100be01790af144500be0c0818313f500b6017802d005e25d2391c5af076517ce2d785f283ab1c8c0b541c998ce072463481bf03ae07520e4cc6703ba07240ea4c69995e072c6e14c6798ce31a40dd81d303a931a670f81bd199d319e6f28dc9038e32d2632cc6518ce06fc0eb8cbc98cf32cc0e58dc698cb382467581bd1c510b4e02a805705a5318e56c85a11599318619e81430d033b8434083228277023c09d40198a62130a008c0110031317e5e48fa10b41316e009800701e9315e29e80ff02dd2e261b78b8897bf14945ef473780f217f439b8374850301e42fe8280989b092c6264c55a15a419456f4c518b5a182a612c35504b20cb435c8c24989f09648414c4d83c608aa624c73d0eaa40a2222c2db210a3e142224c4789fa422c0014c1b81a22f045e442098412306a621c19715ed2e2e2d285ad0d611dc61b78143068a3b845c5465386de24d47178126859f0b3c32942cd86921dc2104ce0f066e3dcc1b7854f02ee0b345ad8f3d1ea2050c329832300de08240ad8e2f1e6131067db81a30b621b0a5fac36317e90b760c9801d002a048c16e427784ee0c8a61ec6070cce1b0a5c4c1451dc22e225f4c5ff17d1194e063865304ed2efe1358b9386a62efa15bc3550cfa2e4c7b682b698770cbc28b8fe8987304f409f8a00986f14942554c35812a33a2619c6f909e930c61b09088985b195c3604c2b86aa2e4a614cfcb210a1b0a613c33906fd309630981e30e152ed61358bb498470c9c1444c2195920b845684c1f998a331c1ee8cc2983b078c196870898370cdc7cb4c178aa2142a60ac9211d8e03ca13ec7330e1209f40ff40538686014a609c2e10c05303e1a183228ee30b843b84c0d8c5a364a5dac32f176a2f22400c36f028a3b8440086c69817401c14248018c022002604c33520252ece5d986c2850f09ac14342bd86aa3aec15e464d8d6a193435b466d895a12bc33683b68c3b161c2c6861c972714ec5c94c078e322f2209ac3430269301676e8bc8980714947fc4bd3860e09a45e94bfb8cae1b0a5fbc6110c2a2ba25dac0d117692fd619a838497d70d241a78b1c97d303545f1c52917c52f9e33486b297cb0ce43624be38c0a199c36047c98a520e2436285ff0c0a1f225f0c31105ad2f7e33486c097b71b745844bd98dba2ba25a9c6dd16a50a0683c875f05012f561708b1c847b1b74521406f847a01ba3b4c3510c2614ec3b44bd385aa069c1154bd1835609025e7c2730645087610e8037046716ac0d142318466357a116c231060608b2259c699022a12cc7c584d4979b195c35947718f061dc41bc4bc9865e145c0688150978f17ec10e45a186a616825e1c03f1eed2f0638d874d05092efe07f853d0572411c0b54bbb8e9a1c9a5dccbb915da0b9c5874bb985c60b9457b4bb59de20a225d9c221043a00dc7db4baf8a02110a5d6c037006a0a7214cc33f05320e0a5d5c6dd13d92ea61af8ba7867e262a5d2c32903fd170e30c85c297470ca41014b9f854200ec14f4b9d96f21b0a5cdc54306b605aa5ccc61112a52e5e1df8dac848706440c78242972b411c15a4b938cfa1b3a5c8c4810a460ea42554b8f971e016c1204b8f848a09042ea8186971b14a444c45a3994e32740df8c9a85330a64856406f80de168a5c5c52d02862b7c40085ef1ea12e2629483890bfe20025c2c1a91a5d24c6244850a925b24b4498802097030da48084b7f8cd642b25bec1e316d12dee066892096f30a7c2d881a096ef14fc7624b738ed6109a5b8c75f04052dbe29c87990f5e2db622d84f1098d2dae1ac90988883148c2204b698c2a193a0eaccb91956075465f47378e3a1cdc1004ab99572327c6c381cb1b352d9e2a78ed885330a644904b6396c6375470b8cc696c72d8c0e581d71b812d960888f789003383c7a8854f0ba220025b1ccad037e32da5b0c3bb1d9a00e410d4b5f8b0a162c30e4671867619c430386c28cc7121c345866304e12d761ec8cdc85a709b41694b5b82ee01540bc4b3b9676074c0e38d74967732740dd8c9a95732ae40e481c7194d2ae66c581dd19392a56136869305a9267624585f4929b016c3ec4947a08a176436946279c9e392c3138e4c92730334152465b86da196a49ac6931c1d23ae07c8176913f17646e881af00b6135244dc5030da9226619f8ffc910f0cac1948a0a81d319bc07482a28cb7186c30c865a91031a4c7c486c490af1f9c35b48019db2) (ReplayFast.packedGroup 6 0xefc22b485f86861b1a41dc14516cd197e1b78e2e86fb065c68941b39c02102404d8465203d068e0d189130366340c42f41a39076068c46b82fb0cd60df44a98585003e005c007801b18f2248c4538137125a0974086888d11e2197c0c38e351c46098454a452b8cde14aa5ccc13b206a366a4a9c1a311ae0df419f86570b0a1b744a98f3d1ea21b0c0538fa6911b0cfc2c5857d0822182c361437d8346235c1b8837d111a414c41d48a788e6345a0d1c8a7034523fe81a858b0afa366a0d1c37106fa223441d8279127e23fc1be888d03462d7e2c5858510f123fe16f82e11955068e42f88ff03462d7c5cc8d449a2f0e541c98c7907fa248a327c1e30136193a681cd0315bd0df61be885f114f162c2be8adf206a229a681c58b0afa25dc64cd0350c152e16233906a914f428c30541a38296007c00781a286fb052c00f800f06fa068e0d1893f05f619cc077437d8366244c36e895302960df449f866b067e229c44088f0927f007c0078d86914f06cc48988a706920cac47f88990a1a054438c876f117309741bc48a78552197a1bec1b312260df432f81b312261b744a9837d0d263e2444c82e711ad0df647f8d168347068c17d883a834715f42c281b31226052c47f8395001e0e4c0d1825d06fa229c35685e9096224fc1fe80ad1172223479e86dd12a522e66818d1a914f0e541c98c790802248a1bec8ff1a460df469f81d719310df647f83931a761ab46a184b11a7a124449f41b3829623fc2c2801f002e003c6d48dc3117234ac1be82fd05e603b40d988f104a62e121becd2b06fa09246e188b91b52235c197814b027a23fc2c585850afa229a695c57d0b0a162c1c382490672370c45c8da911ae0cbc0a5813d11fe229e00f800f0c42185413281a3114e065c0f18c111a56090c07682f111e137260538f3c9b87098c1c382fd107536a641d82f9066615f48378387062e09940d0c66b034122c619988b09b37182c56f48ff91fe20ea475c33311d534661b78204995723c4086812e967719ac150c33f05410856136836904292a560d488b891ff033461b893f1242217c0688c6d11ad23ee1b0906e91d709b417582a091630d844c5439782860e5c1cc83fb186e42b428589050cae2484066889783a2244c287852f1a32136c23e849d08d632aa2d5cb3b0b55131e1b48a9487f7143427b81d1122614a4292852d11fe241423783fb123634645c0853108fa238444b85610fa23af43d785a110e60dbc707867511d6131a44bc1d11226162c2c2884710f33cf47a880a70c410fee0e889130a4a241426d8d1883a315a40e885850afa0fea414c22701c50fee23b85e883a307441ca8393105211dc1fd482998f223ec83186dd124d07460e88387105215a20e8c1d10ad120a663c8477049202b41318265052222c444b887901c62c120e8c477105106e60e881b91c5120a617e8c791051364e1b08fe09b0f30dc07a48f78a9223da6afc36b0409354e71c83db1c8134be36d884092371b8448d4c7598ea0f7c1f883e91cd134a61eb83dd19ad30de3348393073230da48dc6db1235346648586db123631ce2a58c7298f30e4c1ea85850afa31e468c83d707ba0f7c2f48cd69a3f0f9c6704d19872a34641c98c7907aa15f42c28cd107ce17a46704d1998f20e4c1ca83d50b0a15f41f883e90bd239a263cc393072a0f542c2857d18f217a463a4ca59b4636b41ed8ca498f30e541c98c7919d60f542c2857d0bd1342e1b5817896bb0fac5ae4c73872a0e646394c878f261082642c333070919fe39081cc858b0b1433f45998aee166225dcc871909058e21f804d02c512de25b8d53097636c225bc4b9096e355a681cd031a32124468f4d03892a124c6d448e9889e341a446c8e911192f9628f8be49a0333ec3fa4cfd9dd6158267dc03b1e851f3e01687ce99bb1a542674b7d8b46075c0e58d74960b026c5be409d813a2c12657c33f0a3e3ff264fc3630da9310e2a4836102ed2d0e19d8ed30efa1882265c4cb20152c162e585e895ff0094031464589721392107c20f0c892ac62e38f648bcf02bc11145ab9aee361c0de8c9e8507027465785a90b4a16ac2f386ab0d4e2b7c0c58bdf187a2f8c360851f050609745588aff0dc22c141738cdc960b2864581807908da0e742fe8d011ce602bc71e4aff95fe1b845824aff85ce065c6f385fd0dc22d2a558cab10dc22aea558cab10dc22ada558cab105ce1b8454e4ab1873a11b423c8e5c85072ac454c8aa9155a2a9c270839d1cfa397c1418dee956309645588af316622ca451281970bfa382c2ae873695632ac42fe8af1165a065c238906c95632ac41ce8af1165a065c2708e0a956339e46f884e11885027665785a50b56179c3538ab115be062c5ef8c3d0d862f8c5108aef16422a9458f80d1032e01e42fe8d29013a33f2558c6a70d56179c2d585a50b522bfc37082e717be30f4360851f16862ac466ec19719b92bfe370818b1ed62bfa66ecdeb1bba12446f14c05980a0de2657c6a70b4a32ba65dc1bb1975333e66083d7198532fe28284fb095532e629184aa8d330ab434c8778996312446584cb58a3632d23cfc79f0ac132de1df8e92996b12ac27f8564995f0ce43614cab9f2a1582653cfa102d52fa65ef8be91c1d32761b686d29937065c0004c958b9a0f2a3eac5ff0fa92da604d8b689927))) (q (q (ReplayFast.packedGroup 6 0x1876068851f2092187441e4591898220322b1c51f0cd212bc2b187e50b21187630e86111a951f965ef8669086e12c22c8c58d0afe300c5ef83430c15130626082f5117d130628f90491fde089c46582fd0982241c36e89488983147c7f782272092232c17e85870b221a9400e80150256210c78585690082003426087e5209e19a407a8130898321244348db709823552434c477077e038a424cd6d1b5a03fc46e817d10911f960c680150a3e3fbc2c38f0b10d215a425b847508ee038c3f284dd032e2272434cd651af637d2421c51f044e01047f790491086423446648439086003400e830f18061b1443e80f501a221a417a813890d3223c4418587031e16440c6886911961a9433e86ad1a5a35340df8d38919b21bc36e888e9197161c0068015003a164409586a502662f9c07a48bf801a00742b4847708ea1f9407a813890cb31a446e4817909a2f244804041917e0b7c28f800d1fde41242b488d9102e2f7c3348cb500821ada40bc51f0aca1524432813f0d7215a4230852f119e233423e8817068a2b7c0b085fb00e610ec4658515125b10247e64817902e003400a801d01ea04cc095908f125922fe45f8816924f19a476048c78a3e089a45fc51f117e089c43248bf8ad2147c2c38015003a16440b28fef2092233c49388d905ea3c2c45f86a5025619f407f8d6f077e231a493c927180623342b488cf127e1374463c477118d24fe467892702ca064400a801d0326312c1918953127e04aa4a9c191124e064c62583231ad603fc45f893f86d2423c46c892d8dba2302493c3391182147c82486dd11b1248e0a183451dc1246e1708bbe9217164c79c490585c22ed247fc46720552386193825d05ce0de246bcd2919a11f9628d86690d821f6c7c78cb48fab0dac3f2445d877e1172377c6ef0e2d07ce0f987d4918b0dac0538172914f1a3c30d8c9c9037206c36a4489866e148475888a71d710466244811909a51a7e34f869b0a09229e621800f0521086e0f5821a873307ac0e882610437090476f83990435225e2a38c9e90e712bc5f684aa90a314b456f90ad103e3142423c5470a3e1b5440d86d6908311dc2b440698d8a13dc27e86d51dc20352007c069006a003a41bc179061e0582418c33f0cd62e72411c51f0a920d1475c8eb11d8e1f940bb8069001d207e1a18053187a1b1c30085049037174436385ef01ed20563498128902317bc2e9850490171a4c79d47f588fa14c426247db8fb63f8a3f8c1070222022a0eac53703aa158201cc039087e0eec207c5b30d9101b62f8806d081d003e0078e888fd3003c5f447c9801e1fa2340c00f0d011dde0078c608d43003c35046d9801e1dda337c00f0f91170e00785c28cb7003c32d4649801e19222e0c00f0db1164e00785c082d3003c0b440d5801e035205ec00f0179141e0078506852f003c14b411d801e047206dc00f01b5020e00780828a13003c8204225801e08920f6c00f03d903de00780f68a0b003c2c94021801e0082218c54b0d221b4206ec0dd10163714218842d0fe202e405983cf1b1103766e2840d085a10c4284803f1ae62f0c28280dd1e5e20446e2842d0862016405945059ae637142828bc30cde1fd2408cca31b5e076c0ee81cb1b2236646c48fc100ae02ca3f8c1a71b8a141401f8d730b6e1fc44058ca3038e36647f282950fe9202e0078dc508162f0c2db818d0b9a164c33183ca8fe32ae414a8d008f7b00ec7d247618ec2328c1eb8ca08ec30fa41ef8d9e8e4f10dc7c745cb80960f7c767458f818a202c1878eb885a7003c1b281eb04da1d843ba814906422eb401082d317a1162e2e582830bd116161cb8b83141605f4525457d832e0802045c00f010a022a228c00f010e1fc21f6cc6f139d0e6600785b107d9010e0178a83008628da1cbc39702fe0604502439793de060c522439592da05fc4ab4393814e33a2122c7a90f2107460f582610489068e2a68276801f003c0e881a2802f151c368400f801e246c00b826517ea005c0e881a30db60994812884086ff153c7a642eb86ba0baa00bc1d10346005c0078d2e85d70bac3de42c185820c8a0d0c31105e1005e00b9025015e15f419c8eef05fa423418b8139034224fa179c3630da50a0612c8b62802f0a040e881a30db6005a140c393072a0ff213bc0a71a15007e1988280803717f4228401783a2068c63c8927001f003c1cb836f0a9e007c00b88a6801f0e5c00786e11045003e1b1837f04c632141b18397003e005c717812305e6006c00780ed0e4e09dc64f84f70732205441b881f1062206c62f881087330e4c1cc84ac86ff0e5c1b18e2f003e005c09182f30e4e162c2c286210da609de33a837f1029006e2c5801f0b1e006c13b47278b16007c2c7801b18ce09de0a183371e0a3fdc1c1826505f207d413b437f906e207c2d080ff0e4e1bcc105907d10610bce1b1869305e60b5c188858b0b0a1a4c7c382f306fe3d9c16c439796be0e5c639858b0b0a007c00b82fd070e098c09b862111ad0e5e63c839716be038c1c9839507fa11cc47f8846872f0e5c41dc36321190fee3cf8bc8872f30dc1cb86e112090e5e63983970dc2242a1cbc3970dc221441fd883b113221cc4628c5f01a2238434982f517021acc32b8896872f244c370839692270d8c84448f187c2334a46bcf870255229e3298176911b) (ReplayFast.packedGroup 6 0x355c02380331b063f746df859f00c61bf477e8f5b0832106c081802919ed00ce0308db303a600cc6ce40559bc236742e780550ea5018603285cf195205c41fb80611b6d05c66db8ca900ca12d415685cf00c312dc6f080610ea501960328ca9007e36ac077877b1e3a1ab46db8dbf07d2124427240ef807e36ac3568db7063e36fa06ec6ad1b7d00ce01f8dab07ca00cc3568db70ab632c46df4065995236740328db100aa3e2a032c5cf077a01946488f370ea606c4683811b026e13544d1809b12f9019665480619b3a01565fc81d303b2360c6cb803b1f5e08cc11a828f1da500fe654803f00aa36ec0328d831fca36745fc803d00c2355c7e280a880c300fc02a8dbb00ca360c7f28d9d17f203e40e38d8d0f7a015c03081d91b2d02a60e38d8c80cb01546dd80651b623c8c054406580aa36ec0e781bd1b2e36341e785cf1a0e0f440324055840e03bc06e8db70396363402a8db10b7a0f540fb8ecd00b612343758d5681df03bc6d981cb1b1a01546d8844f1a0e015c0b881c281df03bc103c1d71b0503be21a843901ba0eac1d481cb1b1a00fc01e81f719f6004c02d81370f9a03ba0fbc17103b6365a0b8c03f007a2fe40ee81d71b3a3f046c1405581ba0fcc6d9817100a9070e3218d9682e303741f98db30c86365c600863281bb00fc312807d8bbe1aba02ac62f1b7900fe02a8dbb17f232a401f8db100fa360c7c081cb1b1901f602a8dbb03ae32a201fcca900aa36ec01f81dd1b3900fe02a8dbb0b7a34846db8ca907e201f46cb8bf903ae360c01f82951b7e125437581cb1aae363402d8fc080fb01543208dba80ab01f46cb80551b6232a479181c280ab0154683817101ba36ca0b8c05511d101f6654805500fa341c2d4817107f21fbc32e8dbd08aa36c20b8cd071b66113c343407d80aa341c03e8d5700ba36c403280dd8b520fe43f784551b7901f602a80f900c2360c03e80a9837a363203ecd070b9e017c1e88db100cb113c6d94061800e083c03280610b9e0f440594065841e01fc1de85cd07ea3efc1e88d7301ba3cca02acd2100ca016402b8ca91b6236340138db700aa0f7c3fa8f5d156101966db8bf90e12360c7958db11faa363401f8d211952009c1ef87e51b2e01fc1078faf0466040c67b81f7041a081c3fa86fd0df61c0c7ac8ab1096e02b46d9844d083a36f403e823b00ca02a40b886808feb012403147e58e12360c6548bf91faa070e0e18d8c8e131c246c683cf1b2e073c6544709837a32a2343cf2b1b6118e61f48db68c6718e4081405580aa016425b46218d1a09d416b45c18a2e034424e4591868a31ea2c6c5a70b4a1b022c3c00b000e049a2bfc14701060c821ccc0cd02a906ae1b281eb048206ac1a183990106051c5e7439986860d940f583211e6a0e62281c2fb1675086610c8c8c897f136c3fa443b87be34a21f1c3e316b910ce1278b0486f7149449341198a9a0462186c9231045085617782148603150c64742dd86321702036c43300d90b361ab8c4884fb0cb413e429f96b61a1a114c30117a5033e01880ce832704fc25f419186a2313a0c7c327059906361ac8b7680830d0c400401d90363d3200ac3631c5d0036020855305ba063c0c9837b08760644006830f064a0d0c19f83451c5e224c4608633109a144c00a869310910056483886f027e005400e818d11ba04ac432835304d603fc3928bcb1aa21c6438481f902a5003616e80410aa610ec0c8850310de14dc006801d0326063460188bf1dc218cc1a3836d06d222ac46e829f109a240409f818f001a007446080f5065e205c13580d10e2e1bdc5d88d151d7a0c34114816c8a0721bc27e831b0a06050c18a88991c5e2e04319884d1806230448388dd18be24020c8c58d0afe06440c9833914220d8c03483230d52226a1bdc0410db6063c0c6887d067240343f29013117e22ec44788f310c2094c62381a902fe3b846c2837b0b55010616e858d0b0e063c0c98041121e0ce480687e5202622fc45a88ed1872094c62381a91dc20d8c4a7861f0c263864132837b114620c461288d2887716342c3887885bb16342c386e10dba01044a7887906e216342c3818f111210ec4918e2f10b618cc4a1832b119a0d0c19f88a311a6096c46788ed0d263e1c310859105ea0b72467c34d18261682466ce2f128616342bf8ee100d2140c3358b810daa234c47688cb8cea246a21dc88906e2064c0c6830f06d2300c476893b117e216c319832b0a2e10ec4a185a118be1c9446987190cd624e40a8443b8a9610ea45fc58d0afe2e6244ec2e104d6308a14fc66b053e0a9417d80ee91070b8411f487d8dc21b6c48b4303860608fa020ccaf00811f960a287e489670bd42594869865614640a8484985ba0bd416a443b8d2210ea301c5a105ca180a421c6151fad09361268378907b14b40ae48338496090a416c617104b026c4dd480d82fe2f223fbc72b02dd053667f814d1a8507166e381c51c111f961b083391dc118ce4fd863310b51d863b08ca4887716342c386d508761b4230ec51d1bf5168e5be85a31b1606f46be4591831e064c3fb45638cfa2e4a260c657051110ee1b686208083147c020834515be15a40b0843b15be16342bf8c98861304fc2a0892c81db1e441848ff080830104006801d098203b42b18591105a187428f8fef0ad220cc23b84dd1049)) (q (ReplayFast.packedGroup 6 0x1e943cc859c883b081c211853b086a0e341c7841d0f6a1bd42ce442389ca145442084dd0ad2214c84d891c883b139428682070a7604a41c58391071a130c33e833917ca195c20e80cd1e0e404c42542078d7204a4272902d088221642c982070a2a24ac84d8568840f40b40948207110a04fc75a8073086a0e2c1c8838f0f861e4c211808f1255110635c843509ca0e341c7813d0a2e14fc20d879b0b390bae09484e5101e207406882eb103104a6272902d088221041c8838d071e23e448484dd104204a448c86b90a7617cc43885492036237c33e84c30f6211642308ed50ace213c286848888b311040948919205a242441085f310e2406c46f84e5108223e426e8391071a14ec33e84c30de6201461587b50dea0e3c22c8617012a1f5445645f38882208409f902d121204a448c84e5108223e426e838b072215a431784830be217ca317c4e50882145428b88fd2136213a2f9c0f901fe1e9446f849b05ea17ca094c4410c5e21c438a846109ca40b4484884111f21374094809b115a0db48538cf509d7183433a82fe825340b422089090c5e21c429e871508c2139442088f909ba0e441c6838f08b212a43ce88df0de613ac094462f88821c5423084e5205a242442088f909ba0e341c782131e7a189607c8095016917c61c8838f0d7214ec3b344e58be2110427289192002240a2f8d07d0be10bfe1c8838d071e14e422b82ff0985128e1c8838d094517c627290371281170e83e88548b3b184422b4593a05a14ec2a18859040e2212272c59d0b2615a423085c3108241f448f887f0a3e4234847835f09c9170e2c982910b3a15a42cfc0ad204916762c9907d105d164e2208903205a1104484853b108223e41c6838f0e1621c41ad86690c2211a422b86f5100e30ac367882111be19d417a86b289071ae429d8482848b145421182450935163e1ab84948aff1e5c390837489070e441c684828ae30bfc22f450981b600841d884ac8883418c22085688a0f03fc2d08f4b0989110622084750dba24ca282c3cb079a15dc00383b689d719d426144a388363f6a24fc213053e004470144518a861d9a227cfb90935110636e849f08ce113c29090ad15be195c2fd8441057625042518fef129511062278adf0bf642b432b8345093e119c290845107160e441c78441041a0aec272851508421e443d48b7b094113961c788e71166026c2548fef126d128e1c58391071e145426e8421048a126224fc467089e11441a68165108224940718345041a1254457444f889e114683186dd118e2242227c6dd069a21041c5838f20c6218c492851f02fa14642368caf11b63fbc4a58451092a025445e844f11ea06ac45480791fda0dd2227c38b071e168403287250c7a113a24ac09b08a108361b6820c891304f43b1448388361ec4262447f8f4e126a228c38d071e150478c816c835709840d5444f8f1e1082226c391071a19f4264444186d2083221cc65717c910d62308568883b127c27584a2838b0cfc3358880837306e40e242a184da0a8220dc38f07221d8a20cc5230cd232fc2558441090617fc06743f98a3e1b221f2c1f51ea601c21e8c0d703e90f3e21b872287570434674812f013e028c06d437d8286163c28542d38bf62b7a00ec363067214a400e42c585f241f407841bb837633340de8de2837706ec0e38cb2857f371c0e98e1c852f0db41308ee8852b40d4851859915bd0a4e3df87f280af16b42f880ce801b003402b41ab801a06aa147c00d0afd0076006801c801f0034007428d801a242a11dc00d0fe108d600688108467003434f4225801a207a107c00d10a108360068846840f003424441f7801a0b4a0fac00d08a1022e006808a83b700343f441d9801a1a820e7c00d0db10736006866e838700342e141b5801a164a06ac00d01a905c60068506823b003414b4103801a047206dc00d01b5020e006808281ef003428440ef801a089206ec00d01ed033e00685048043003401040bf8d5a376205bc0d106f902a604d807b83c62daa033c2fb1061019619388ce80c705fc00f4061819a12ba02bc3390cdd015682285d90da100fe1fa8624805332a45fc80291b76076c6cb81dd1b3a072c6c681d71b0600fc31b8102807f16c4108807f033e00240038293051a06d478f858103ea0b140d740338b12182a014cca9007e36ac31c80331b3a00a46c68049007e36ac015805700aa348202bc0331b3a00a46c68fe5037a360a019c029015100c623f80bf039900a602b8ca9007e36ac0198d210062173c01483cf1a0e011403086fd0dfe3bf478e80ef1b3a074c6c18f4107aa0fdc6db8db10926191422a8d57129a36f2030c03f00c636aa014cca9007e36ac0198d210062365c0308d07008a00a43bf870100c718e403140299b2e01846548065020603bc6ce81d31b0600a40584065995200cc690803f1b5616746a78db680c3015c654803f1b5600cc6908031054e36c41ed804b00c61bf477e8ca901de07646ce405799522fe46d980611b3a074c6c1806500ce015c7d280370171019e05b80658066348401f8dab195236cc1f280611b3a074c6c18031079e083c6838cf7008a019c20d80630dfa3bf43818f5b00f615c40674061995237846ab8047007e36ac1f280331a4200c402ac0630dfa3bf415f80dc806732a40308db3007e36ac01583e500aa) (ReplayFast.packedGroup 6 0xe341c7892f05a600e422689450a7a20e421f895116fe244c46a90ad15be10a448886610cce1d9c62c82351f0e23bc07f82e117ae31140968920887f04a402681a1127a0bac44582d3125e217421f8428889b0684169804d025224bc175888b127a21742148799087e2544717843106da183445b8541013623fa21fc13f07220e3c35c845088532b7c2fd90ad0cae0e2c1c8838f0f1a1e9421484a100e6033441e42eb8252013442e82eb12220d84844883885d704a4026885d0ee20a4636e8950834304a402682bb10b9013602681a10522216426d843f10a90a460d0829103420054175443f834241f4148443581fe16847a584c8879310d441741a18db60aec02681a11282138426d883f124a252c22683c912420f4477741a1809a0aec22681a1083b10c456f85d308b106862998771034204fc21f8181083a058a21fceef15be10fc2fd90ad0cae01cc49080cd07160e441c78bf10aae156c3b38fcd1b421e9484d844f125111661a28431039a17bc107444f87160e4428784a0883b107421c444d95be0e2c1c68eef087e15746cf444183ea3bba21cc83f105e005421ac4db106910ae17d82a2883b058c489894b09b625020d0c88509b621fa0b1c90909b6240a081c54d077605d40818836811f0e2c1c8850f0935013602686db02c5013609481a102c6023c4a28129009a248406686b902520d74445813f0a8625dc83e812907160e441c7893d05a6113a1aec54d1b260d847778921001e05da0b3c60d02cd040e040810282c70684047816306ba24cc20e89771231107609486e112a10d76094841d086a42b456f834518060d7421f8eee883b0d146018163025210e420e850f05a625142158910883b0d146018439215a195c094838b072212643d28799083a10c400a860d122214cc0b34439925224dc481842b8a96007220ec90912ee24aa0b1c3450a5a04a41c58391071e104456f90ad180617ec32b816305a610ac1ae8945083a24da21ac6e1128910ae20882d302520e2c1c8838f12a2250420ec49908de321c3d5435d8cc216b41c5838d086208d473341a182522174148808f10b2068400a8862834304a436d885c82cf0e341c7846b08ad023e0b3808f0856213c0d08189108906860b3842b109e1074094885d0a62023c09f843510c61ae424184a305fa03e407f867510960d740d082d6886b059c215884f06c64234047441d82ce10d420e884e886b059c094885d0a1e170a215c167083b04a4370885c82cf023c83a81668837041c08881f482cf023c85181671dde2484763808101ae0b4c20e841b10fe1dc41dd81cf12823b8c36f89028837248477780cd00e60e2c1c8838d09361e943d587af0f26006420d87a110f5106e49080d71dde01cc763838b0ee2106c215867d0f422392215c38b0f4224ca20ec92101ae0334763812907160e441c6893d1116126c3b8841b0f4a254447787af0a7619f426142d382520b4c49e8515125d059e851808f083a059c169c50f0a2224a20b3c08f2146059c3c687a507160e441c78eef124201cc066849b12520b4c21441678a7a04fc1c8838d071e1ebc3b384c51dde24841e8803907160e340b3441d8a7a04fc094838b07220e341c7893d125e3bbc49080390a2a0f44066849b0f4a1ebc3b384c502cf2fc462c816700b22e821ddc0a30775106e674811b0777027c010416187220e34283408f825220e4407808f0a1e0aec417408f868a04a441c838d0722023c33a80190f621e9c1c590ad0cae1264601882e811f04a441c808f0db620fa047c129107214c41c8838d0ee2204c047836306d2208440e81810a0d023e56f85fb068a14b41c5838d071e1b4c30683bb08ae1e6c3c781610842023c41543bb825211ac41c411b8146046a175c6db10c50a8636d894085231b84427404d8dba244201cc3450a5a00e441e803d009a0eec2d7859084130bbc150420791620822094c41b083a0a4410384350252139417588630a423ad4783833700e60334122813b126509161c58391071e0912175c41d086a0bac094441d8522081c272884108361374492908710a5106e1488207205a252c84388588523081c094902d052240dc4a54291840e107441f8129040e0a4420d841d0a7a10ac07f908f11e910ae272851702520e2c1c8838d098a1ec43d384390931107681b81288837059409484e51082137449280e3104e425440a88c918be238a148c1291082106c43b82910ad2167c413441b89ca081c21a812909ba106c21a812909ca0e341c782910c4a310a20dc89105d710ac2758896840f04a4272838b07221ae4103853b083a04f428b85f10f4a0bac20d84dd0906128c24d849901f219f406680d10cae310c43588eb10cd106e29d86b908361ec4094884110ee310c07c844d11c6406c41342eb840e14ec35c84e5083a145c09e841b0e4a17c438b81291082059417580e3104e16845e488e31dee2322175c41d040e14ec35c84e50a2e04f42f887a5029604a41c5839109ba120c251849b01f203fc33a80cd05d60bf4097441d89da1074103853b0d7210d409484e5091a21041c58391071e147c16885fb0e46110426e8829123a2fbc7e4444182522f9432b82d10bf614ec272838b07220e341c784990f4a1eac3d785f10f26131409f842101f2310c43d442383c63f5a20ec2070a7610d41c6838f083a))))) (q (q (q (ReplayFast.packedGroup 6 0x38c40e38e14857f1b0c28386b283a71a543548590837b074c66581bd1c35074e0e98cba8377163c0dd82be8b2310fc3614147828e3c822b5cdd10ad613522c7c1bb19790fee28984e107f50486204809b024108ce2a586010c0e196c1198f448aff10fc0c545758c1a17e22b8ca6f14ae2f244fb45678a26143c512455796662be45e48a2a8a6b2c845108bc915dd149e0a389308a4314cc47f450d8cb605a2152c4f91f690a7615286a905390f8e29383e311e239921a7c34f06b22b32283c68b087d13ae08984ea84e709cc60742f785ee2e9c335818b204a084463e44f5802a3dd2247c7930812123c21044eb8212008220ec691083a1352272c6db0cbe2742266c6db1455132636d896a8067024c72d85910af600ca079c06d182d004e009800701e513165ef8be70bfe05c2186c343180509061b5830c824f049c12044c3987a0352251c0d51939125661e8f51092a383a029cc3d044a014c0e1868f1939126636e8a40892b1a240e14489868a2dfc60180f2890718547bf444f8a26144451a443f8c0e1804067438b8dc20e2a21cc61511fd0f2632b84a0871f0e3c1e444358db62902020c0410de110a602086e2879301043e34391808215d21c7c0410dd90e3602087d687171b6c59b42ff8db62b02169c6db13d50a861b1898a851b40cc0d7805b1dc509161b18f0082f3150430a809b1c023c5c47f41678a6a11942048e010136185c80f4161812a23fa093c0c700b6049a094c5d11f4e062a08ec5d70869023e04a8874809b0d0c09a83b30e4616cc36140418252010436d808e808301340948041030605fc08e88711076204a08ec129009a01040c1817f087e157c2ae8e0f06de3d441098f3d0cea183408e82ff1211047645882cf028a0ce4191844700dd023e02681290082060c0bf8161123101060478041009a04a4289833920fa047438e871b0e321c843c987a90fa605e44a08167126614a444c86c511b6195c1694167a0fa0134094851307160e3c237842102ce17f421c9039115105e602681290a2604f41c8838f0d7214d427a411d811e41f402081290542023c020804d0252144c1c5838f1792047446d818b05f2226433585fb0a5224cc1ba88a9187a180423784210f1e1f4c0b384db0d660a444a54167809a04a428985610a6e05864488189107d047636d8128811f010421481290db62462020c42900820054717843f068e0db41468495115901060948429009a01041b1816120fa24dc0b3808f1132062c17c866b0d0a13dc294811d0b6224ac61e82a308de228406680790489059e2148129008241f41b1816682c310a4094804106c6058483e8167a11a0f220b1c26320490586094846b0082113c02681290a260e342b086750fa2059c17940bd817a0b62020c041089e01340948513121221c4146816302c2158446f87d11f0e059e3cc816682c72424094804d0716137c0b188f90ce6300c5ef88c30686421444a819704b21cdc47e83a91af10106227804d0252144c1c5838f1c1e19d40bc8909051a0e340b1852517be076c02085fb11fa22542bf8420851b11ac09441798906153c1b7817902ee025407c828c871b0134094851307220e3467e80188907062441a444f8a6604a221fc0150cbe21c221acf0b099a0164069427584ea2e1a214c6e102510d2634a86b2834319ac0d0408f926e2344094804d1792034438d87a9011d0a4634a868b019d06d6066837a825304a41a48911036a0a421a4c129069241f449e4349825220e409483490312222a1a4c04d0252145c0da89510d7204f41c8838f0a8610a210ac2fd06664234812866b03160c5c1328b78836b04a40da891106c6423441c41b5825210fc445834d089e251429e8349036a24f4026843511de071446a8bc90e2e1c6475e876f02d6114410a4435886a04a42278945087e222c1a481b5127a013462f88d50cd61acc17d8838886b04a42278945087e222c29e834907220e3433a8693086a23ba21fc3490252120c4978f510c1a383c233843e890704a449a88ef1ea2383c1a481b5127a01342948be31132035446a85ef185a241221fc129089e251429c804d036a24f428b813d07220e341c784570f361d8c5f984cd04250d26094844f128a013421f817d01f2222c2a7836f02f20254146c53907220e341c78e0f1ea219d43068571099106d6094804d20fa300c5ef8911068606d40be888b03b63d446e4823f8b323e9a0dac12920fa24446018343114a096c187866906223d1c292889911aa2f7c2278945009a0a34445834d00ca23bc3498f87086622dc0da81c3125e2e2c16f823e851b04a483e891118060d0c452825b0a4a226446a804d03b624d449788ef0692220a0dac5250d8a1b0418886050bfe06d41468f69038511460be8e00889f1a442a581290daa0c3c1b1836d122222dc22781291c1e222c3628529125e01340be84670b1d113e094844f127a0134348854b0daa0d8c4888e0f111605f435188ef0cae241433588d4889f1a442a586d5061e300a226c4d720f110fe026812902fa084c4454215916e0db407c834d009a05f40948e2f128a03fc477821511c22352214c7650e8a04a441c90250492098c13288b7114a0bae30a8357140d0b4e026838b0722034425041a185f61aca026c04d025221748518129009a0bac445813f034224f442e838b0722) (q (ReplayFast.packedGroup 6 0x20544c382e106f21dbc38c8869179203342ee8c030cd22f7c2588e05176e1c52293c6dd13290c0e47b8302893f09042fc85cd102a096c28f844b003e078c5b489550cbe127c7a8444b8bfa256422585268b9b17e412085cd003e1a0636e896a8bf3090447b90630b9a05e4340430382f225b2120c241139226242fe83030a9b3f9c4ba813f0a3e0d1415d820d13963bbc7f789d10a2a01cc4e6840908ce14fc35c8fce860714344af424184820b7636e906313c109061208caf1fce1b7416e825b12da26144ca881520120db44c38991119633d216ec6dd1fce32bc16e896d130a265440a9009130e01944c842dd9fce32bc2fe832905ba1a044aa88150bf23dec18142dd86521b7428f834d05ba0de416f854d214e0db430c8cf501aa199c2c686b68a9b17f436e896b0a1b146431942dd8eda1dbc75e871906ea25ac40a850c84832b7c2cc90ad0cce198416e8345041a0aec1208caf0a3e24847f78c15028e0d9436e8681132a26dc4f589c504b60192225c71d0a3201e42a640f78d2a32bc82786690896195c4ed89c9133e26bc12a869b12c61a1c47b8979195e26bc193834b01ee26f434fc2e10e0d1a6e48289bd102a1a1a34ac343041a112c4e486878dba2782340c9750ccb1b744c0427383d60d94139444ba0c61a0442083431806147c36386c50b5a0ecc2258665073a188c2e686151b4d1a0683181eb0a3e08941a18c030d8e1b142d6826116c221042258665073a363c31a86411b4e17246d2466f98ee31d446b466593961b744f3465b92be272c06889aa8897112c4e34645897631dc63a8641087633822e6c99b0dba269a202c4050b9a0ff2321c17912e918e60d489868c670dd403c858f8e3a15363c98b848a1b25742d0900912cd127e2a7836f093d045e3708a22811b1b84595406f8a1a1582008c36f0a9e02341098b5b1e7a00442c3877700de3d42075c21302363cf408b81f501d60eea263c6930bd6131c2ea826d028a0da45a1449588d60752126c32906960932167c49506de3d447078213025202ec167877c8a1b2dbc3e842c1888e056a14cc36305320b0219bc3371fed0dfe36d8b1a868335c48428d6081df1cac4048c2a815702ac777408d86820234077412786de049c06942c38b422a7a160c33706c6050c56f89211dde403450882951f4e01ac1798323058641a20adc54f06de2d6c1098f3d028a0ce41bf8a1100de0b02077c2131e7a161c077815a80d30cec335818b187a180403444fd83e210a212bc32704ae065c5d2830705090826335820889eb09642be4381814e2e3c462435f9d8e3dc4490421b832e07fa0e9c6e11db5074613081d101060d0c773821a80db074c2a6827700d9074e0e9835f0dc225d21afc4f503a701b40e9818106be1b6c80489d086bf403403641d380da402429b806d0db61b844e8835f04c63c1419c907d184e32141c0896b13ce27144db82df06a609ac1978bc901a2163c38b871b0cae3af43a686c502d60a1427c84f701f2065c26981d31329121e2438b8689cb1b6c3708aae88530d947b143218ed61d42177c6db162108ce21486fa83ef0e7482641678dc2059a0ccc2ef03ed05a61b6854b214a1b5434d861b03d609841a18169087e2eca0b4c34306da09840f58775046613f400183210bf6022438f86c902d2066433281c284670db413081eb04663ecc38f80890332143219ec4e5145501b603680150679181e1a88606867b1b6c19e89e08c0f06a4626433d8c0e01b419e83370db62b7c8098b7f12423bbc81a85fb138a26dc06680730c5f42444ca45f1849e078c1ab84090c2a420219ec5f100da18946c980950db625ac299861511fe1e6c38c88b1067a111c4db89e71fd62652312c6db0c2d187e13582890e9e1e4c1e9461792d605fc4c045f180da00542f886078db6269a2f8c5f10c0e1b6c4f0460780da005436d806d02f2181c30b8b7f1162280a30bc61712d60ce41ae8adf202624847778a5f14d229342fd80cd00e6424230bc447206a280a303c981003e111c4ca45f986ea01e45b841b38a6e06ca2fbc1a91a6912b60d48e2a85b70b6c0ce84ac89c3078c41943058f160f1210fc7991d7a04fc2048457077a133c26a847b01f21d9c182816a83df0c5c5bc41ed93b213844f3419b810610fc110821f03de07b40cd80ce8be7184452a45f1802a01b22eec965003e263a2ebc34303a502a612780a885930b2444f407b849e01ea162c2fd058909d6346827485430ccc15045d18a361f6a0fbc33b03ed01b623586e113361b8403644e586ea2aba0b3c6db14e901b6272806d12ea27242e8816713a117462a589750d2204821c7c3a1073e0e3a2e1cc891435139637084e48a4f260c1ba895886fb1b6c56e41038db62cca036c37d00da060408186df130101b6036837d0306040c36f896a867b153419e437d82063b6a19ecc03090214943398669061e21cc0bb41038a9610c432f802d0a5a3bbc4908ec70bee149c24440eb867a03ac0ad406d8a9a2b7c2968eef1d8e01b41be81028b3f1b6c59741a59d1a3a841ec8e74806f069401d803710791676259889e8597152c351805485933e2c16582c909a906fe0df80008b270f1c2f286950bb916462f785c90c3d06fe6458e13037e39220dcc1b91ba638540df8e4a8b1f27144db8bb513cd074e34581d2843b08741104507998a) (ReplayFast.packedGroup 6 0x1bd4185872d0f8605bc23e80f9083a2afa190c3290bfa0c840638a010a5a3bbc4908ed10a0642b403980cd14ba299c32b8c2f05c209ac8394321942614b477789211da241d428190ad00e603345648ae515a2308432b851504d60a241908b848ac7050c29689211da20d1406b8275052a42b4107854d8ca23d7a29dc26b0b0a078c1338055032e06a460c89ac8a4f17ec32b8c2f20e2227206cc0d901ca0082281c29515be134e7d38f86893f0d0c61e830d16ae0c9c5e4890516b21c5c32b8ebd0d8a1b0c0b584f909ee180407c829109a5014e02984f7214a1b5430c84c28913087c38b8869179203342818ac888db0c340bc8ae715a22b942d08c5f0e4a2b2438c806905f621a418b80cd16750c26804832b069a11b413a8129157e0c24551448583864292236c129089705e454b427597021a4c7c382f509fe13dc30d861904ea033c3338b8b0d8110a65ea8b08884b198c33582fb069215fa1cccbc9019a0dec5ab435d8fce1aba19ac2a504490c9e19583098b423af43b682e511710c0e27c8601087e1afc2618654858b0cac03282e1180a2a2210ec4850041069655680791451064e57b81e1067e10a2076c95501fe2572061c39d1ce9004e009902d0185004e07680c3002608740d2844704ca40fc19a86cb1082302412f80e30c460e1c16f8385068e3ffc83e82c520c215a4308852f08c20c0c1848193133e20b44de430992de25cc22589708607259c4d189b306ba278a0c9c40908c61bd440386cf06060c9c28c8192834b087407680c30026231c42086cb01c606944ee83bf0c22178c80682d10c4616643fd83cb1d2d069642086cb06724034168907d202632bc31185fb0b321fec39183cb0c2211b40d28399061226444b68983104a261a184c46d0d721094244895512fa25ec18489708913150c2f8442592b2265c21289a087333ad40578644843b03b4061801307320cd4801826513d621046048fff088e097c1c280e3024a27144c089a7063203fc2f18253035235a46b386e504390e6606188c701da030c1cc903713c10e6681b898113d6265429e900d08ce17c44d340ed81da030c00988c70731116629c86e6873340fc1cc89c912ea257c09f851f0686146483189d10d720d6c2a186c5195e3fbc1868657135627344e5840908ce184423e87c50f861d943d486f51012416c2e04399a0c640fc340817d0cc903b606188c701d90c2629d845885bb025429c840908ce210a103c5fd084903b606182dd0186147c00980ed0d72081c184898912ea266c2fe813f0a8610242338caf0a9a3fbc4d5895f139a0cb428c807908b23f3421389cb08f61e5c3348721073212ba184c6dd01db03b4831898081db03b483189d081db03b4831899481db05f42fe832906ee03b4831896a81db147c7778921215a418c03980cd0cae32bc7f782bb08ce26dc4f589e708fa145418480ed1709081e10382dd85ba2722103c489093e081c36e89888a1b09541278988893f1b744ba4489a0c62654063898088c714e420484631119116609e8feb08fa19fa061c0c3028e097c0618147134a18541329035048a25a43118387058a41f417c89e5136a0d7612980d11a81051e0a3900d0185051e4c989a513be17f40a389690a320cc403c90790e721dac5c24147932626944ef80c3028e27b430980c308b225fc1ae901513d2270c61588070e86064222cc9df040f150c23385f0828f051c103897e828f26944c980c788ce15042f840c3939e2eac0618013206a0d0c3e781450a9e0dbc1098b5b0ca6383c063877d0985030e4e78bab028e004c6e480c30f9d051e4e78bab139e26941a5899304b6277c0a3897f03c63cf404a840908ce185432f8fd70a7227a20a3c9cf002605943e78bab1326273c4ef85fd134a0ca45bf83451dde3b1c4908adf215a26d40398489019a01ac32b9079028e1cd41b4874d113a270a225c26b056d0c9e4cc867d13450c0e4ae867d12cd03be07785a084a30d2c12882e506f10b9e7d08450849b09ac2b142418f661d120c7cbc905ce37fa0b4c6ef179103de3998f028027004c4ef80f7067205a47fb89a482d30ce40b48361088e22c48098f01132626d46148615138617f40cb81a91afe35d46008d8082d305e44bf41298a3217f431940f78026273c07b86dd13da37247078f51126a084c4d286750252270c07c8255031e26d207bc013139e277c4bf80f7132640d44b4830d13ca05e44d286dd13da0db40b4805300d227a427b89b51702317c4e140f7802625fc4ef85fd02f21b744d289ed018614344b440c386da050c1a289211d8e0a54107848901863d7a009c0f70026097c5f2903704ca0e1c31186ad048218d460642419b2a19046dc401385a22f942d6860b0bde166481b8caf20fa403400980f10482267c4f08963135e276c30980d11a390906657907d01e20ce480981b10482260c4ab8985131e18e40688d148483112c127801f03c62da41204013a01a41f465782d117ca16b42cc83391fe600dc00990131e2221043fd85a28483231c4aa40f781ee090412689891392266c00f895f11ee190a126c241060626344cf8caf135e1b744f08815137a0b84126876d0ede3af438c832712c62f244ed8c0317be08fc7024327902a26f447b8adf12f2166422c85a113b90c0e1208caf093e260c4c2825506960c9c18189570a4e))) (q (q (ReplayFast.packedGroup 6 0x28a41868b3103420bd42a182530c261ae40c9807b0e32053461d8af70cd61aca03dc7250fc201ec32341a1819a03441048af68327177c35a414d8a3204f43d38763082a2f34250407b85ea118409b80f90222041c18080832151000e55685fd00f6000c5398d5f118a0e4c29f8b35020a042c587867d088218441aa8a29034a1b3c28c81931005000e03d8aad04b217f41ad8543029a28a40d2851900062c3c0c988030c2206820c9c33104b2064a0d0c6cf185619d459a81b503422bda0dad06701a206d2001c3310a3217f417a80030e721bdc0eb414d852e053458741938e321ccc0aa84f50402033457b819505450536777892120a601cc066906715ed000e001825909ea064c101407b955a17f43658adb0c26053453982bf1452069419890790e621cf40c8807b186a2c3a0a6c6cb155a099c56d861303c60d6412c85fd0d7204fc2a182bf1452069428c8331003e41e475187310e7209a43ff86f700ce1b3c0aa8af70cea033413f80d104f62cc43348c0317ce376410b814c857f099c55682591dde414c56f82951f0a2bdc16381971bad0ad635c847d1ff630aa151c66b08550a5e777828785ea0a1a147c6dd00090a1e20d8136836b06d45984257871e126a10ec34304ad063e195818e83af05540668138800b004c00281d716720d0c10e8b0f0812119c1678c3d14e60d4c2a0805315b61854143845b0f461cb462b816f166a03e421886910f0a0eba143c09501363cf4539421d80fa0872139c47d1661075e59c81d704ea0db455685fd041e28a40d2851906622e143cb87210e76055406684f515ee226433582fb03161a1427b82a30b6212120ebcb39155a2b6c0f1824f03ae2c3c1a8827314e6346479e82dd166909ce55680c715b5075e5568adb0e22031c539419d87260dac1c04199815e000202ac19d0271001600290350026015452181d704e60d0c1a6817d0a82066458e849f161219ac17d832704ae2d620ccc34d04c206ac0cc8095161205b475e876d11c109ce54881d1918a0dac0538105021607420ebcae9069609541398a91050e2c740eb8b59021e21d431180a308ce18542b581a91c4e02b470c41d795d20d2c12a8287163a40d45218519027a0d0c311840908ce185417281a918062d5c18487490f1a1f7c0eb8b090cd60bec0c588991cc213dc7198211842202b464041d798062d5c17284670656146413580d1113a0a1432b86c30bf64134323849103ae33ba143d0351486146409e82f519d23b2408f80950a5e2d6420484670c2a10e47eb86f506161f0c23e83ab16ad09ce5749035050e290a12bc349057d066e17d8eca80ab0154029c36d00a501f61b6826103d60d0c0d580a5051e09cc79a819b035a186c14b4055a06a004c186821d059e01545098ae514a6119c2a0851902fa11b42a584311c5e1a44306831709110156304830d187a0d0c009825504ae299c5008a8908ce015452e80d105c209ac03e8a8d086238bc348878506320b2c0d48321075e03e409682b51a6a34e464b87570b961d2c6998c23046a2fea1d7c4d5054a08d436343218d661ad46988e1b1c223f747c685e680ab299c44c80690cd60bec0c584f718fa084402a86e880fb18542338409140214641868a8904aa30e41a180d105c209ac0d483090e921f7c61186570d8617ec3008647098601f2184c73d08b20c2c11542cf86860514167425784aa18241868257050f05f40bc4257827e28ec50f85150812119c30a8541013610e47eb87a30dea0c2c39687c302de315c23d80f9097a28fa10ec3430d263e1c7c486c71f1a202a0a5c09b087100160098321000a052c10e8ac31b92292c2c28308843b0cac28c813d08ce102412d85fd00f204a4213817d0f1a1e5c390873b02aa2e8c066830b043a2a446af827716b213fc27b8459156a2d5a10ec25b0bfa119c20484270f2e1cec5d1830b0f1a37248048a8d0a7211647e68a8908f6149455a4005864200145058ac306da158a002c32108ce102412d85fd000a290c2968eef1da241d40398b0916ae145421387970e7615f2002c36d04ea083c02d80051431016e44c866b05f6062c27b88572149001613a836d041e287c6e48a01201228fc07f8c3908ce102412b8a3b0a4a300c5ef86690626001404a80a5014212a406d8a2f096212bc1d7821c800b166413c836d065242140cb800108f20a1c5db83af000a091c0c3805b1a0a358c22a8d5c850f0b8413584b10956033427f82850daa1d2433a87550f05095e2a08467081211f428a82e104d617f4194819704ae1cd439c874d0ed60a1c20e828484af065c28a85fd04b60ca40ff830b0f8a1f0c3a6879304ae29dc20ec4970841083e0a1852d12423b441a28295215a083c06b854c8643119c204832115d22b0c19485fd083a290c28c8079089a109a20ec5fd1dde41d40398b5720f2145426c432188ce1024190854f1a321dc479e8ec9012a182420e813d0a32108c54b8abf0c2a095429c84391fae1bd418587c308fa2aec5ef823f1ea1108e19585191e7a025468c80790bfa2e143c687970f321cec83c8ae70a7216ec47f441d947e282c509853904b6185421143218642052c20e8a4b0b0a112a20ec32b0a3201e42fe8129170a05f43cb8a530e7641e2190c46708120c845058a4b152e150483a813f069a185412a809b157610e47eb85150f46) (ReplayFast.packedGroup 6 0x294c0f1834b033a28044bf8371000614a412d8a5d0d263e1c17a81b50c1a2a240a7873f034d053e068847d0a2e2e0428082f51f0e1a4c38c87a7187601cc0a784dd101629f47c684730f0d053e24d849d0736195c22480bd9f1a1ac2030c065033a221c05e818f02ba0dc400180a703b614a413b84ff11322fac12d837103562ee45ed876f0dba1c645218b1d027a2f241358b57029e19a403041db99d22eaa0c7c0bd031d06ae5f5825b06f21b74214418f84b60dc45ec86230c2a099c6ca40bd86e2000c0eb8371000614a444c8065033a02f40c78d19140206ac304813d00ca096c0ce888714ba299c13582e106f21dbc38c814f179203341bd8a8883571a8c05e418f8cbe25fa05ec371000614a444c806506e2000c294825b033a221c05e818f035618245f181b503b605142a78e0f1ea2084c34480d5020a26720edca8d14ba0b1453341b597c6300c3348bdf06220c3c7a385ff01aa033c36985c90d5d06ae0c7819d110e019405e8371000614a412d83690e22294c52e834b03c61a4c7c382f5034218345448bc90e2e1cf40d3c22b034e0b5418886c71f1a1ad20c7c19d110e019405e83710006096c4d289b512fe0d2c49a89c305c20de43b787191792076c4f240bd84b625a45098a0114320d2c3888f3d0c2a287c04a8f7f05c21d0c3b94065833a02f40d58371000614a444c86dd00ca02f41b88003033a221c52189ed161206d40c78b1c836b0d3409f825b04d60b841bc876f0e320e640a7418f96120674521825b031d01961b880030a5222640da80bd06e2000c5d586dd17b6096c032818f831e06845ab418f869a063a032cb591612019458e41b5817a067411e41ab82fa08f20d0c2f517c613120cac5290bfe3adc360839b079102f61b88003033a02f40ca900902fa0d3412d8a130136284c348843117c61e14717860d0a820c3c7bf83af0e8a03e43fb4195817a402405e834d06e2000c294825b033a221c0ca82011132068471781ab061e0de4601876f180e06d20a7c74b0e3205440a78285051213bc0fe81f904f9065635180bd86e2000c0ce80bd02fa28fc0ca8a1f03c2075c50941e1869a096c0d2c09b0c2a315c8078f7e832b075c0ce817d147e14f41b881650f9e0d3412d8a1306d214a43498f8705ea183404d8f7f0e8a1cac0f0816e817b0dc40018529033a221c05e889906e2000c0ca81d70355065612d834d06e2000c1bc876d03ae069205ec1c506e2000c0eb834d06e2000c0ce819505be02f407c8693170206845f3852f036a05ac3928719179208062198a12817b0b7c1b485290d2602f20cac369069a0dc4001852904b6067444383790eda3af43498b81032a14bc17a816b03c303e405ecbe10179075e1b68be303a2073418881d7038607cc06741d78cc23d1a0e8c5810c36128a0d5c4331841069675e81ab0b4206920dac43315c906ae2198ae6817b0da434988810c423e1c05e86c6834b10cc56841a188662b220cec34506e204ec0014195886626920c9c3710822000a0b0c6dd1585057636e8a90806f0d142968a51006d05367f580d1178104be04f80df81b204ba03ec26103d60862001c003165a004c03e8a8316a60b3c55b8b5304b6372479e82130e222b8c04a80f90c122c640f18615045e1d043ac8e0f1ea219d434787831f4e062c581407d80062cb45a9816500062cb406f9035008628dc195807d1632014c57184511d7a1db4128407da06a28dc03e8ae3061a07145a58b0305ce2f2206fc1650006004c55b80df06da09d40a6820f0085053613a8b19165a096c194834d2012053206fc003156e0594596801315c6037c58c815d00863bbc490905315be42b403980cd0a4e2c0a06fc00315c60594281804301bd057600180df15c505363018b4e81bf10cc55b407b84c207ac0ce400581be0572001c0050d96004c147800300f607445398611061a2cc42a1814d161e09840f590351452146409e834303262cd421281950f3605840d08089034a31045e341a595ee2cc4514851900e6163c61d41a184c202c20c9c543032506563a58719161e2bdc5dc832f04d630ec0688c0a8327102415a414da06a28a428c813d0d7206ac17a80950812184447f830d0f362cc43b1847d02333e8c59a407b800640d45148519027a2b6c1ac861304a601ec539853f029a2c3c0ca873f0e861d2c4038c2b0d9e2cd433a8875023210940c980a30105065658781a90a7e0d64116822b012a0c1c43a8b350cfa0adc15e8bb901f205d40e08409056a2cc20a6c53f206a28a428c813d0d72047c6748b35012a102421c879b0ec60c34139407b95b6094c3098003206a28a428c8343061a2cc403d8b0f0352053459a842515ee2ee4197826b01a206541448657043a1b142eb82a50326044c0848082832b1d243a882cd1f79064e2ce8adb161e06a41868b31027a0d0c36586b915ee2ee4197824304d6034414281e10512065432b8223043a1b1435782a50b2204b469b414d8a860d6407f867d18560af44038307202d01ee1868b310a862b6c3098359206a28a428c813d06861ae42598b3508fa06840a6807b0bf6062c3618af70cae0cbc0c981550e2e1c6c3b387a9082612820c9c519027a107c20b8e62829b0c3459881a10a3204f41a186b90cea1a5c34686cf0afe10fc4018af70d861c643d387631876195c818407ba06a)) (q (ReplayFast.packedGroup 6 0x46c47d80610db628ac289813d00ca2cdc07282fb0c4618542358b8d03362cbc59984db025e1cc40d58aaf113219ac0c584f70d663a7c2ec821104a6141a097c40918fe116208fc4db09be2c8208dc8b103a502ee29480ba81d7135c1e940e599d20bb4086811b025d021e19f836f0cd601a404340e1867e19ac043c6c31ea22e2411f401181d60042030ced101c2021c040806080cb01940728119821e04c2088c4db0f3d041e26d8560806b00d405840fd86ae408207dc13905361ada07bc5230a11032e13581a90b4203fc5ca40a989ea1d7c0a9408f8016001c0954077815a3cf2033c03d076d002600490b080731b5c36984ff09ee1aa42574003807204d401c80132072000a032c87504de0eea030c1cf09f213dc0bb8175062e028c1dd81d9019500e6030807702c601dc030806700ee018417e807700c240940308a1100ee0ce407d818920fa404c8468c29068e188c5fb8039153a2a5c5518a4b05c606a404d8d0d2066388201ccbf70c4600e45648de915a100e65fb86b90492078c01c8c39011e0cc40328a5d0486299a032c1e30d720194576819101361d140c68e2d0e560ac4180406583c61ae40cb824300ca02a41c480f70e7d00e685189211dde00e4856829507a202bc33381b1039217a482883fc81f709240308a1100ee0ce45618b0915d20cb40f181970312404c5488c29163a04fc3118bf71822090a03bc07700c2037e17c833902d101de030900d1326018406f815b00ee051c4bb89b512d227b409e80fa81bf01dc030814712ee30e44da80df048a03f206fc061028e25dc4da8c3900ee092406f801501fb27b407dc9a5184a270a06fc97f134a27a44e180a586a60692047ca131432290c6128a1e80ef4054030406595a2031c58c406182c2047c0308af700ca064c0328061023e000c0478b39014a184457b8b0f04d629cc8518a290a522ab45dc819700ee2cc433480df166a12045c882db19722c942348001086e2f7a06fc35b01fe19f47b78c2a80ef065c12c826b0a860d6c35c8331027a243406882850e921d3c3a88ebd0ffe1c1439787e30dee1b3c0f381e5187619ec33b807300ee07ec06f809502de03f407d82b30082077c2f0839081bf076c59285e32172191a052cb390c22068417a8119214628a4598851714e62ce42a186b9027a14a425a847d0aa2044404a80a1014a037c07c823b020e0c0401087250e521d8c37a840702ba2c9423983ad0885037e25a80de82232ab457b84b5032e2f8c0cf80df047604440ed83cd164a0efc2f18df90fde37da06fcbe305ea0d94294862101be1a5c0b881cd03e60c542fa81338916031409940df86ca0b6416b81ad06220732047c06503ae000a032c06115ee2ab408f8003214628a4198813d15b6093c0f181e101be2ce435c83590c260194587826b0ed2023a032c3590d7233a40868367012a01920f0c061155a2b6c0f1824f15ee000c8518a29066204f4539835703c22ce435c861303f22c3c135809b1c5907e60308adb03c22ce43098a730d720d5c55681e3049e2bdc08f8003214628a4198813d0152026c39f8745031a38b4399872b0cea09a418082f501f20b5c18783890bf6086a0f7c2f51f4507860308adb14e60d5c55681e3049e2bdc00190a314520cc409e81e1161e09ac2a081a50c2a026c59a8f7f1c5a1d14279872b0f2a117c0b783bd01f21a4426a41e18d46018456d8a7306ae2ab4127811f166a14f430a809b1efe1d14395816f01f20bd409b41ab8662285a0d3c3310bfa01e421c8eff20f10676127907e832737240d18277118a0e4c59c8b350a5e03e4587867d04d60d5430886cf100a2ee4776408f9c5a023c59a415b802a056a0b4c66b031607bc5d34067974e0c5c0334161971a000a0a7c4730add047e03089ce8177383c7a88689017606d44ce406585ea38b40c682691e510186030816100c201940c981d7156d0196030816100c2264c032806103262adc06fcd19042604142a781450a5206aa032c06100ca2a8c54b8255033a064c55b888706e2292c2c28b8d153a0d2c34f406580c2064c55b819d02c2264c0e283710e2216145258a9700ca06d455d4065953a05a45054061833a0dc4001852900c2053c06f8065014e068c13b88c50a02047c5d5810b020a022c0ed889906e22ee40f086dd14862c240cb81a683c30aac842844883b711cc05941a796b22d2475683bf1bbe33e40968d24823f029c0ed40df829e0dc4001852904b6067444380df0c461b7444c8a4315d22c74584813d03c618541338c3f0485037e0a7806106e2000c0ce81a700ca33a408d810d013e047c17680de823f188c6748095021a047c1b3825b0dba0ddc1b98be303420bd45218ae916b22c245ab813d0906185428b80d108fa1cfc6298e330f4e30740568269032a05c416b415d88d21172032c14f00ca05720d3cbab029f0dc400181d7029e24d432f82130a9e05141b880030a52069c08281ab836a2f8c7078f510d12267406a41a786de153c294829f08162f8c06a8e0e829f0dc40018529113201940ce888704b6294c0a786a314ce152c1a58c3900c20dc4001852914ba38bc18786c70bf614ea0a7c371000614a444c8065029e299c52981e3033a30e41b8800304b6221c52e8be30c2a099c0cf819717fe090a0c7c4f308ad053e1b880030a5222641b48065151a) (ReplayFast.packedGroup 6 0x16242968f071dea0a640a184b50aa641d461880d7091603ca02bc05703a6428c15d8005206a0a540354057a06a0014851907520a60a5403584e5215a2b7c33080571242035c77784b50916056406680730bf6195c2a985510dc20074196810318e2136c23e849d0db61eac5238adc80d724840668adf1dde01ac03985fb215a195c1a281430ee2134c0498323068e1b8463881e5028a2b545538149161905160fb809b07a607c43c680ff0e7a051454f41e598e229b40f28a6e83ef2b5c0f2c3d309b611f459e407d913a2eec2d04005800a428c56f90ad0b5a0d141b6814316fe229c02986610c92315464e8f8720d22482019c07d2146414c019415f881211643c681f6800b2b7c85683450a5a001419b8143096a154c0e9815f0cc20a54490805701ae079210acb8d01c1001619b80051b92074a0e4c02d042205fc4ad40ab81563b8c83e835e8333268c4b389e30392264201bceef006e06620c1c95b030626aa108c02d003a25c2107c69310163e242f2822484130d3c56e83511621054e17d815283eb17940fa412f8a2a04ba101c32f183508061b290aa83f70c0c11241df869a077a0a0c68b090d00b613c802c80c709e40314031828200c20fcc53702fe329c40640c185fa04e462d8137018204aa099d08d06360bf45088339001a14a41c485830d8a10bc2a884a70266142a0fac3c7080107c61e9909701f9079e3bc8b6283a3315421840338a5a0d1436286670cc2050c13a836d03a21924019892083cb122c60b41e18c2a17ca0efc35b06ae2b720ecc06117922b5a0e7c13701eb030407a4127a01209d4093401f93ee2914536801f149d07267f5875f035505be0b78aa917922a620b7c37502de2ca40688af0834b27dc61d818a830304642a98585088a326a08cc11914ae05fc50a415782ae05fc0c08a26823306040c189f281cf170c58640db81ce0ec425840a39ea217b42f78bde813f21d4051809f01b604620cec1891619066e289813d165e01e42fe846f0356067439c84f316e5064e56a807920f5043617a810c829f2cbc03c85fd170903de334814f075211cc20286050831008613b88c500ee13fc085810501ed001613b88c5014e13dc280810b020a07d41f2800500410436086813680cb14cc5888aaf08d609ac30a824f03c601920c8c10501750636530818313e905d60ba8a74831727f40c18a6e82eb060c501415782ae29c20a4c24f0349049e50d85a1144d046e55484db1555028617d833f0142082206cc2c31555034e59584db165102861368b6501b2052427e4069867a2cba028c0a104f2014412f81d306da01a2050c27900a219ac5d48b8d215a021637089c91312006c4af407783e20284206808500e100460368ba9014e0dac0e9801101a63d4449a8e0f0d0a070c093858708d6046c1418077047222640c5843d0b620f8c1ff89d502ea3192093c06d06d6074c19f818b126a034c7a88e0f0d0a070c09385b10b0e3d5414e417798ee19bc63a843b1a3d05d626d84df13a505be198851302a1049e18e826d024d058631381610c5618c475241619d5618ec753411b80ba046a016c01d00a200b40b0817f05422dfc264416185423dd2016cb7f0059014603f805082b71b6c4e2407f831619ac17c8333174e0e1c18b8c7d173e01fa06ac57b0aee1a92028c15b00c614c425a801d16fe074c09a86710ce6062c44c866b02a60714519860109f213dc235805101aa09c43688235096e15843e88ebd0dc225d42d089b882b701845bf8b8d0dc2257c4e4801f1311037e4be817f12cd018e0ad8063003a05840b7817f01be0994811903512cd05be030801d00c6056c0ba82f702c205e40b7417580c2018c0ad817502ee414c36d818d05422b020c6c6db003e4254520417793221b6c00f89eb0532259a0bac06302b605d45c686db10762d420bac15b02df2e344ee4169886628220b0c6db05422a3a0aec6150959056e0ad821500c5056e5c6806c82af060c4ff406380c20074370806314e22dfc5c68a27011a05fc0bc4063971a01b40ad806d05f61b6c370866b084a055c8568aaf0b3e018c515415b85f6059c3358156823b09541278a4480c3047403086e1158a0bf436d8a111595051e07f81d4825f0e84013849a823b018400e812f042a0472097c061042a01840a3812e82a719ac44c8069031630f427b83170c020c0c06a86b10b921b42097c061003a054c09786e1067e19ac362852905f62a4c5078ad50db60dd456e8717038a055c75e8c6282a7414c030414786760bec33586c3187a180437086db15ba0354359412f8dc2293a08ec11d030205fc8298a0e823b293c0c1905313e101864cb806105f21b6c50889a680c31b844cd401d8dc20074030811d0312021c1be411d83122b12030c01d0dc2265c458899a803b1b84030811d003a04bc0c48f3d012a1c4468c8af515d62bc429883510c2a23fc3d18747028a0b3c54c4145849e120a097c11d003a084c0828d190177153c0a280ba803b0474097801d00da0b0200ec11d025e153c00e412f80c21b844d5411d823a062403080e4823b018437080e081cb1b6c4db40e18db62be2030c06101ca038208dc11d1e9217aa072cf3d013e0dbc2a78b5b01b231b2070c06101c20cec1098f3d013e0dbc2a78b5b028a197c26385870f921df42f640659fae13cc71640618dc2)))) (q (q (ReplayFast.packedGroup 6 0x15740128a250cd22f7c13c80e7210a0b8c6f18341000204b42588bb7007100966e489f704ea286c07f835304ea286c135805303ae0db417180250cea327436a861909ee00b40e1860b0cc21b02016c6670b1a1aba012cef9041500660378025005a039400c83392026001400c802500de1b6c4b5802d20fa03c40ad89e70126185c62f8980812741f44f380d1134e0cbc09e84470c4618544ca8bc509c101be0379015003101be012802d00de26a40378019004a00b4002907d12b6144c0e4806106a200b410889b101fe136c24a406f80320094002806f0126266483e89591eae25bc62f89a0812700641b18947000a0094016907d01e20ce40378a11048a0994614809312ba028c4c380b7137d028e0bf89728127006419c8025005a30a416f800520fa09ac04980a301960514101897a81470ce40168c290aba0e540d481971b8d024e04980cb12a9024e25a8125072a06a40cb80ed1ab101be00c8025096a0b02012c019211e006400284b5004a007483e807f0181009600c8005096a09e40c4907d0181006600c86e10db627440028019004a1b844af806f01263e1c306899b014604d432189c881472624286864f12e9024e25a85531336024c18683ed018625d2049c9b913121434052897480df001400c8025096a0b3c707868f1ea21b840168553010a028c7d3852907da03c432d86c10d4e352431b8d46804b006400285530f9e1b840e9899b059e24d47078f511e7a084c05189890a1a26e433a860d012a03e44e583510285006637080190db6009456e806f02ce021e0bc84330b3e04d4272406f8db6009400c8005003a09e4037846b05ea0eac02c406f803a0094177826b04121b6c0028a2b065e09e456e80190c4618542358059061a13946da819b09be03dc59340599456144c29881030222155a012c019000a14c4012871105ea1a4c5f3856700de016409a80870179016617a869317ce01642b381c50a6211ac049820f023e02ea049c531010e1e7c0b740598ace14c42358a250126041a012c019000a009428984b500b203ac29281b5061a19a45ef8c03003e166418783251f4e1b5c27f84af019a054438b871d1d7a1e4c06c8433032503ae28984b500de030c26d808715ae05e409a80d28187144c29880bd88d602ee0498560810f12d426d811b08662b5a037c53108d629bc26d85610fa61c642b88b8d02a6007a02cc5130a6212d47078f511e7a084c1678087014619d4306809501f2041405d846b02de1c5c037879911fe034a012c005141e006401289f702f210cc08b8135140900962358a0f059e028c07984db14490066370855f0aba001400c86db004a01d45c08f8700b213dc11285c91015016602c8099941e05fc527407582ea05fc5154059872e093c17a853106d22e043498f87038a13dc5f3860d02320cb402c817f031611f406880750cae17043d287ab0f5a1cf43f187210df208a40d2828b03fa191c2ef880a80eb02f43604059849e078c4fb813f06ae026c1758fd70e7e1d142798c1d0e5609a43c480fc8087031c4fb4025821a006600285310aa600640b2817f141e286c07f8025026a010c018c14b1e2e03f2012c17f1436283c1ab816502920e5a00cc55f0ab21574002855300b2059c4fb886d031a293c00c8153068604d41868c3d0232010c0c5832f04d6034430a802501f204c409b8c5b035e33ec0d48c651c561ab47c686c2804b1854061847d08120d4409e8531096a01d404c8097004a1e6c3d8845704160f0433c803117ba2ef405ac08f01e900c620487130ece00c40f487a504ad009609e8719074a1d8c0aa8b75004a08cc57f407588fa102409e80b511fe0f0c1e0879b0e321e9c1d2876302aa126c35d86bd00ea0e3a061c47d08c60e7423f879a803327dc08e8397027a1854032802f036a2e340c5811900320efc071847303010066135847d03c60d442988159097e0064159822b0e7e1d1460e8795031d019603c81ab0bfa03aa02cc55f0aba001425a86db00b2283c56e8e0f1ea23cf410982cf0cea183404a80f9020a2a4c5b780bb0f1a064a02cc6db003a157c2ac855d000a016409a82cf061a167c10482ef1456040c13580d108fa0cbc09e8915061a14c42a986230c2a102403283d519de31fc38987670ec607a43d2879b09361704097852108ae0e7c32c8099078234441c84065826a2c9c02684790185016636d801d0abe15642ae8005096a03cc10482ef09ca28ac1358331049e04f40cd85290c46185403281731666300c07b830f164e016465b4173812a04f40f1833104d614c423e80d102e6114c63f871282e711f40f1826b0a62056425f801901f20acc157817304560c3c39f86c50e9613020acc7b10f6a307437a818e81e714c425a8f3d0426025408280bb01e6286c0ce81a7153d03ce7a8821301f23cf404a860d1c1e19d400e853106a209ac079815881970b8c065415985c60ae20a6c26b05c605320a2c211032e25b2065c357019501661e68ead00b205ca037c53100dd050e10582411efd03ce3ad875d0dea1ecc5b640938fa21f4c75e87191c02024a073ca05032e285206bc7d10fa63af438c85a101cd024e0ec8a0e80d70f3402bc05901610016002852d15be17ec02b8299206a3bd47838073019a01ac016901502b61b6c4d3862f136d01ae56f90ad0b5a015c4bb90350c16) (q (ReplayFast.packedGroup 6 0x74055819913b900360088005002a006c4bb801906720b040eb8b8d001a04d41c480df0d1e17ec179860d003e2a6c030843314b5007e4d180df003e40544c8824b03c60cbc0cb81ff0e621cf430389c0803f05a44ff401b802200540028019053241f4160844f13ba259c4f180df12fa01444d98bc90e2e3af400d899100a638044d1401b865e01e42fe80a8803320ec008c6e1002200640708b7f099a00cc10a81d3084a13942cf80210035004600c8033000a40240318e2f061e300c579850f0cbe295c29b84310c1a402403086910a9626ac02181090226110408c801108662bc409a8a98803300640e98019003e428c26685130a5200cc29980210046059c0178041020603445e487170e361c6475e87990f521f4c23580310ac20094239803903e617fc0ca860d0d8213c422b83bd09aa1a9c201404180ee2f8c3348bdf01ee036c2ff84eb052213542da86ae80732f8c14884d5078e07340678311028100be043837c8047006400f8033034604341028875013e188c177830f20660734011859300490086019855d02fe059c6af810d10ea0bbc8198022803f0064010830d020630f41a1801f099a167c288803308ca14cc0178d5f04c207ac0b38b6102fe203438b87191d7a1e643e98561004a07d411284f909ee13ec2048031054a134414883bd0c0215d422b403181f204540b5835305dd00be00c853300420c34081801f099a167c0178167101a1c5c3cc814b06f900be00c862300420c34019810d021e21d417790330046009409b85930bae0cd2011c6230db6057456e40218032007c266859f006613940108d5f02ce05fc00d40218032139400f859f099a00840118166804b1b6c641402382fe0dd438e87930e2e3af40ef853302da026c0c94021865a00cc00c810d013e0bbc0128102803f00642cf80330a5a42b456f82e91d8e3bbc49086570bf613940398081019a0cb42758287026e0bbc16f861e803309e401985532012197c717830f1806006403680212146159c4af865b19261c5c75e89751c02266a00cc0331c5e0c3c218900904f2010c08481130032022c09a81cd071217542e985c90d3a30a413380b9086e05dc1408aa4803300cc0218113021203e4717830f18060d1c32f900904f2001402c802f0032020c235801f0062008c59481f914d900c652781f915ad008e0218e2f061e300c18c86910a96197c090853301f210c430686910a961a8c13c886d0ae2298453784090e2e1c6c13580d107f61e6421c8457012a013c04b83bd0ae6133c038847b09f213ac1d38225004601042dc8304803f14cc08b8031141d006602180f91c5e0c3c60183470cbe4024299801f007200640b540439c5e0c5c0a0830f0d2210c41d782a50cce1b1201cc117141e010c502402f80660164717830f180631c418b814106321a442a5865f0d4610c4804855d0aaa02640178039187a0ebc07c81090226020c018813d065e05fc5308a6f081209ac068805b03f63e3411a86b50d5e337416f812d0cae11ec1448bbd1865016e11182210d861f647ee85f6806300c44fb40398cbe0164017900901320e5c021817f0071016629682e903a100ce3708005071600cc09a8aab139a075c56c824f0c2a428c02d864f00b229c202dc1d702ae01660c88212806700141c5808d139a00cc513805915b2014c6e48aab02ae04a202cca2700b201945554059859e29c40ab817880671dc4019852d05d229c456c80c7155500b61968025832e0532010c13b0f9d00667d0816e802311940d9821f141e1c5c0ec4005803240340088019000a14c437086db1456144c010821515f2074c2cf88990ce6028423784f702060bbc26d80250ac21f443e98ebd0e321684034807b14e9009613b8074804300440e98011004a300c189830f17be0c3400286e10db628ac28980190042059c03a802d01ee068459382ef09be11c41a98146805b001400886e10db601d42728a2b0252167a012c01103a6001400886e10db6040c13c802508d60162012c005002228ac068832f003201d4462839300f6029c07c810b020a0bbc272826b004a022c0ed8b2705c6065c1df82850f6e12fa012c5130b3e053c7e98fea80430e4c05388c50042042c2cc8f150e190046008900d003100460128019000a004401681d700a619cc0c18084805b00443708025003200146e4802d023228540eb805315e204a454c40118dc2009400c80050aa6016c0eb8053010a26ac00887ce80b700143708567004a006429884b51b92075c029827508d6016c037809301ae158408d812901a5024e5368129148901be2b3853113ee289406b810680b7014c0eb805b023100b61b6852b01d21a140e085b70909009600c900d004a0064002855303ae014c0428dc90f9d009600c8163003237240128513000a14c437081d704ea014c235803902fe035c2b084db00de19a45ef802d0cea024c5868129153d024e13582e3172501be5948129155100e62898a6d148a17f403c8b850f2e1cec27a402d80a6075c1ae8c9c804b006400286e1004a40344af40258032058c00c8dc90dc209e4002846b13ee075c13a80531446286c50285110bfa09ac1a980ff065a009409381d50e4a136c3a5878f144a4134334839b0962039c06682e30509009637080191b9200144fb8275143603fc0298a0503ae288c2fe846b06da) (ReplayFast.packedGroup 6 0x26006803b001200d2026c0630006015423b834308ea016c81f80310a8a004465786ad02ee00740024031a0c2000a017c1310009002600680890fd60022016c7f9009a0eda014c4bb002100962f482830b4e1aca011c3bf002100660bb80118032008c017801120c62c9a008c0230032271c00c8023005e147c7f7856908ea0042011c02509da008c0024025805a008e01180e3000615a481283610a920142011c2fd00461acc04e86b6804740940068023003e0bf47e585a70bd2173c2d54023a04a098c17e86b5204a003409b80fb036e168a00fccaf0005006600c90630005006600186dd205a0062008c6cb0a3e089c071802100222b7c856903f0b321984777828700621a94014867d003e2c8a008c6dd0d96008428f8227002229aa010d02505fa0b445f2908f001a166433385e90c990046365851f044e32bc02c80230042004457e40238a3e0164012813d044e038c65780690a6a2f24806802280d3150c35c87170e423af45cd80f91d3a2c7c3878b228023038c816801120fa423c5a08a7900620b8c126402381c632bc57d8a5902f22b1a00fc51f210e1b747f7801993b200644638022803329fc0718011164e2d1c0118019215a3bbc49090530cae0334580807d050e00c2008c0230026038c53f85690046004423a801e80cb0ecc3918068804b009428f8065044e27e2032c0250a3e3fbc516816512c2038c8248a310dba184451080ef211e00c202cc66917be174465a87270ad100c602c801314c600c403285470fba2c4c0bc8acf041a0d141a18a1d02522a82032c06521422c2a032c06d162600c40088acf0026038c032406d89da00c2034c6671ed501960bc8a628023098c812801080c7147c0014061801a099a02dc3b30e46103a006c00d0005016600980e280a302b423b817a801b0034008c4ed00090036001884100060164009830d04c20994028801108d200345278a6d0c2a016c3ef879908c640b4538404d8b660fe200cc51f195e3fbc00c40118022003681f83430a3e1b147f7866b00190046130830d0026014402c8265009a2ca456a809b0c2a147c83186230ad23fbc05680111655013602c826504c20c340308ad7073a147c831862315ba18440268fef1cf6137456c406180b211a4030405b8bc6092402d40618bc6092430a854102961e643ef805b8c8e17ec28f885e80b3004c186826104ca038c02c805100b62b4c0bc8b1e80b7418c36e801e80a311d4048861d00a202cc004905880b3417c53540558ad2000a029c51b0005014628e8baf0fb9013e0278ccf1989013e6a983e907be38da021cc1f008639041f88e4280870f7c1f08e4a8027231c0014005800a004a020c0050b9500e600284e2806f00142734033800a13a2018c005162900be0028b24805b00144eb4025800a28ba011c0051691008636e8b2080370db467a4003800a000a00cc005001a000a00ac6ab1bb50036831800d0a3e231c2b4856508c211d423b84ff0036007400c86dd002a05f40718a5f150a081c545401582522d445a68015167d006636e8a411462280c51c8a3d077e04fc2fe851509ba31ac0af400d803204f4006851f118e15a42b2846108ea11dc27f852f00361b745608b07151e2d445a38b55068601340be8519073a2f243638bf11b461c5c38e85fb091d003600c851f118e15a42b2847508ee13fc00d801d0dba00345268ab3157a05f400a400d8a3e15a423b84750aca13fc00d801d118e30f4112804d00420984006802314fe2a2c1df84dd04ba3902011c17d0ec22c045a28c5f162d00362c082f5001a1a5c0d685c90401008623b84750c4600840f08a8514fe2a2c1df839d1cd9008623b847502fa1d8400fcae102f22cfa00ecead079a316c098401b8cd23ea45ef4019918e126400c86dd1405006609f851f0ad2118423a84770dba283451c8a3106860c34363804d147a17ec28a84dd073a31740af401589ba2e5a008c4dd1a1d003617a81710d690016008800d070e00340088015003201b44bb801b000a09941318063067207246148263202a0082006c011002a006403682f9067241f409a852918521b14356801d001a4034164401d8036004417c8339002a006403685290d8a1ab409a8c2912ee098c16481c90b45006600a8011000a409417e826504c6018c2ce8055003216aa006c01500da00340dc855b037e11cc36d81ec803700740089015201a005400d806d04f204d45f1819f003e008644f85aa803f0074008900d0672005400d806d0a521b1413c813517c6067c35682c90b450076008900d0672005400d806d0a521b1413c813517c6067c4bb800d0aba00741c183610c49007635682c918c9006e00d8011002a4094806833905e2227c17e826504f201542d5401b80220054812900d06720bc444f82fd04ca09e402a80198aba06ea00ac00d000a0b4c00a8011000a003419c902505fa0bc403f826518520bfc00c81971aee0b8c1bf40198db62c1a00ac011000a003483e85530aba157c03f8015003225dc5f1813501be10d40cf813302fe000452d819714910066006800505a60014008800d0aba157c00a901500fe403483e902505fa099400c843502fe2a045248a65150e00b452d4019852a3bbc01b81b1015e06f200ad01500fe403483e8339088e0d840c4828d18520e141c180150a521b143568c64802b))) (q (q (ReplayFast.packedGroup 6 0x1b342d885ad000239540c2864b0c1e0e3425a80230796390a00dc6290c7a18dc72940198b4a169c025401581120a0c0068ee50072001400d8015079e006200dc577003900362bc8577007a006c00686d7061e018c06e4015802a010a00dc02d0062166c00d8283003100c601c80891bfa0ed40038781001d00b60088089006900760088089006500460448005005a00c401e803f0022325400b80470c7a18d40228f150039011e0448031005a00fc0088c95000a005c2e48036802300c401f802d00720224002801100320f2c028863d008d013e00280170c7a011201dc017006f18d400ec03b003a01a4027402b8c8200aa016c08900721f2c007802d1f85003e01c8089001d004601b8e3b1c960044663404f80de33ba01dce93003a0044672402d80821412010c08f02560ed401d804e802b00540b0863b0c563a5c0398cf2801f003c00c401f803e18a401040278c7a009a001c02d000500360068002801f003c001404f810e000a00dc01b0005012e7b580028093089c001404194f6000a01fc545000500f62a38002807311d40014037806e38e403d8cc4806f016c03c8cc08033100400c40358ba600ce78d800500ad005e00b8035006638da01ac01700660044661402d8b9217a47ef82830019009e0138037007201c473540279cf23a940368e90804b3aac74d80691d0d008671e8e4500d2393200fce471c7e01a47274017806a3902006c0170036166a002c00309da000c002800d003e015423b80ad03de009401080610006418c01382ad001e0062013c365004e00641db803f0059009e8058efb1d5a1ff2012c007079a006401e82f50099007e00185690006008423b80ad0b1601841b2881505ea3f7c1188247035a009200ece7b1cda01cc66d400d801a01540578eee801b000c816800c802b012400a807100ea33b200acce300b63a42006c01500060034007c05900c90036001800d000a007c00a801d20c6147c042804b001e0104027802700b601ec7334027804e337a027c07100ea01b466a4041809e0104675806919ad0106020806f1ced013e7348e8f00223382025c6ad0b1a17a402886c0801f003c74c8ce700f639ba00ec2fb00b20072024ccf11d4a01cc74a4047808e33b466c807919e1011e0238e7900b63a02023c07b00223a92022c04519c633b40348cd8808b011473c80731cd50116008806f1d21007e00f902d0005007e00f8004807f0c4c7728246803f000c009801f0ad221040578059026e013477780b480733a0401bc07900d23a5201accc500de38e2019c07300d23302015c08300da01e4720402799a201e4670400f801e01c40348e84801f3aa40368e7e800332b40008dcb001e07746ea400f995a003c6ad80471ba6009c6ed8f130082373c019803707ea1f046e68701005608da019cdd3195a009c6ed80411b9e004432e8dcc804f00046e58cad1ba6071c6e0801500e61a646e740159082000a000ccad1ba6000402d8dd50022373400a865d1b9d000665680151b9e374c01380151b9e003c6ad800100963c4a000ccad0002348c00a8dcf001e356c6e980370f7215b4019905c800300546e78cad001e356c6e980011baa016c01c83f31b9a00ac2cb81cb1b82017c2ed803f1e2600dc3dd8efd00fe104401a8004807f00046ea8dd3195a00546e7805b00720fcc6e6808d012900e6000863f1ba900ce15481e6800300546e78dd3195a003c6ad8bfd006601dc008804f000237342d4803f007a10b46ec8f230772370424684a50996376c789864b0b8a0acc01c82930d0500ce00a8dcf195a374c013c3f51b9a023405f4015995a003c6ad80471ba601cc25c8041006e376c3dc8f5900fa16f404b400f995a003c6e780271ba600546e6801107fa11cc002400f9ba632b400a8dcd002202446ea83f70172374c65680151b9a00440488dd50056017404580330f763bf40408411195a00ac6e98011046e01140248d091b82003c6f0804c811732b40158dd30022124c691800f1a12011411b405d9ba632b400a8dcd002202446ea83f700ba1bfc78e8037096a39c200ac0911baa32b46e9801500e63acc6e740158122375465683f51b9e022c6e081c71b96005465680411ba5022e0488dd507ea373c6568dd30202022a048ccad1ba6177c5b181dd0202372c6ed8d270082373a025c7ed16c5009e6e980731ba6024401384b91ab604046e08b63038e1aac6e540278122012c04c81011b82071c2e38dcb00fa024c3c58d230e02009c11b4099826e04c4049c0910096374c0968d5b0972024c04bc6ab1ba902563548dd8812716f401b8f7d00f902460458dd2811b124418f8ef30065022e0208dda811311dc001404f80b600446ea804f1b990086001903700062104816856908ea008400240878a3619b2042c0d50d523dac2cc860b0b121a92041ce3900e238da01bc3d5006d02061ea83a280ff0f547ad403387aa00ca03ec3d5078900461f4801080f70fac008407987ce004203bc3ef002101d61f0801080e70f7c008407187ba0042037c3db002101b61ec801080d30f5c008405b87e20042028c5810aee0024305404f8b52019a021c011009e37f4021403585ea061a004c343180600d4001805508ea40fc1a180310a9201340048caf039e0012026c139000900d60018035209d00ee06280c9005d00d61a18c030099) (ReplayFast.packedGroup 3 0xe400083b3003e18f431a8024802b00540088005054e02c200ac005002a0064013802d0037008c00d8e50804f0064044803900020ecc00280270051008e00d86351d5d0066044803900020ecc00280510032007401440198072014400e8001001200540448039076618d474b80231d050056044803900020ecc00280190bf60054004c03900123eaa00cc089000a0064016802a80330014006c01b000a19043168e58800300140068ee50032006c0448001002b19043168e59079e38fc03d8cc8800300140068ee50032006c00a85770112000475783cf1d06007474b802380d23a9a000c5770b2a18d472b8e510b7e)) (q (ReplayFast.packedGroup 2 0x6a003c08900720edc003806700020104026802f0012004c17a8020801300e4044806700020edc003800b008200bc02980490245000e044802d0006003a000c015005a0224000800900720ecc027401580720054028801d011200041d98005002e00e400a8051003a022400083b3006d005600a80050112) (ReplayFast.packedGroup 1 0x2a8089000a000c003803b000200440448005008201aa003c003000a001c2d485af001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26343 : (runProg 6 (evenMask 217) (s26343,get4 s26343 0) p26343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h39 h56 h64 h68 h72 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26343 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1118,Z5068,Z1118,Z1118⟩,⟨(R (R Z1868 u68 68) u108 108),Z6358,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u126 Z2769 126),Z7541,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u72 Z275 72),Z4229,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1321,Z5279,Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R Z6642 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3022 u60 60),Z7754,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4526,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1473 29),Z5616,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6996,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨Z787,(R Z4936 u12 12),Z787,Z787⟩,⟨(R Z1654 u128 128),Z6034,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),(R Z7407 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4079 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,Z5138,Z1145,Z1145⟩,⟨Z1945,(R Z6422 u108 108),Z1945,Z1945⟩,⟨(R (R Z2836 u103 103) u120 120),Z7584,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4347,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1356,Z5444,Z1356,Z1356⟩,⟨Z2161,(R (R Z6783 u68 68) u80 80),Z2161,Z2161⟩,⟨Z3043,Z7804,Z3043,Z3043⟩⟩,⟨⟨Z559,Z4570,Z559,Z559⟩,⟨(R u93 Z1496 93),Z5710,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R Z7200 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3458⟩,⟨⟨(R Z932 u84 84),(R Z4972 u12 12),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1730,Z6131,Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R Z7445 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3686⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4120 u12 12),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1195,Z5182,Z1195,Z1195⟩,⟨Z1971,Z6482,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7653 u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5498,Z1389,Z1389⟩,⟨Z2209,(R Z6819 u68 68),Z2209,Z2209⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4671,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),Z5768,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7234,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3539⟩,⟨⟨(R u20 Z994 20),(R Z4996 u12 12),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u39 Z1782 39),Z6214,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2587 49),Z7489,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3732⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4186,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u72 Z1230 72),Z5247,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2030,Z6550,Z2030,Z2030⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7708,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z497,Z4472,Z497,Z497⟩,⟨Z1414,Z5550,Z1414,Z1414⟩,⟨Z2253,(R Z6850 u68 68),Z2253,Z2253⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z721 u80 80),(R Z4911 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5966 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2457,(R Z7313 u108 108),Z2457,Z2457⟩,Z3589⟩,⟨⟨Z1042,(R Z5028 u12 12),Z1042,Z1042⟩,⟨Z1828,Z6274,Z1828,Z1828⟩,⟨(R u56 (R u20 Z2641 20) 56),Z7514,(R u56 (R u20 Z2641 20) 56),(R u56 (R u20 Z2641 20) 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,Z5096,Z1124,Z1124⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6374 u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u126 Z2780 126),(R Z7546 u108 108),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u72 Z285 72),Z4234,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1330,Z5293,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),Z7761,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z542,Z4531,Z542,Z542⟩,⟨(R u29 Z1479 29),Z5646,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2326 109),Z7083,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3405⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4955 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6062,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z7414 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨Z1949,Z6438,Z1949,Z1949⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7612 u108 108),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4367,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1360,Z5457,Z1360,Z1360⟩,⟨Z2182,(R (R Z6791 u68 68) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3082 124),(R Z7821 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z563,Z4595,Z563,Z563⟩,⟨(R u29 Z1502 29),Z5718,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7210,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3464⟩,⟨⟨(R u20 Z941 20),(R Z4979 u12 12),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1749,Z6154,Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z7450 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨Z1975,Z6502,Z1975,Z1975⟩,⟨Z2893,Z7661,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),Z4431,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5516,Z1394,Z1394⟩,⟨Z2215,(R Z6825 u68 68),Z2215,Z2215⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4690,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5782,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R Z7273 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3563⟩,⟨⟨(R u20 Z998 20),(R Z5003 u12 12),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1800,Z6226,Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z7495,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6574 u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7735,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z501,Z4490,Z501,Z501⟩,⟨(R (R Z1436 u12 12) u60 60),Z5580,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6857 u68 68),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3323⟩,⟨⟨Z741,(R Z4916 u12 12),Z741,Z741⟩,⟨(R u93 Z1592 93),(R Z5982 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7337,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3596⟩,⟨⟨(R u29 Z1057 29),(R Z5042 u12 12),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R Z6294 u80 80),Z1833,Z1833⟩,⟨(R (R Z2677 u84 84) u120 120),Z7518,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z5105,Z1134,Z1134⟩,⟨Z1924,Z6387,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7567,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4251,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1343,Z5306,Z1343,Z1343⟩,⟨Z2150,Z6690,Z2150,Z2150⟩,⟨(R u124 Z3031 124),(R Z7777 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨(R u93 Z1485 93),Z5662,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z7165,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4960 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7425 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1173,Z5156,Z1173,Z1173⟩,⟨Z1957,Z6454,Z1957,Z1957⟩,⟨(R u56 Z2847 56),(R Z7636 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4384,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1376,Z5468,Z1376,Z1376⟩,⟨(R Z2186 u108 108),(R Z6798 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7835,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4604,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z5733,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z7216,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3527⟩,⟨⟨(R Z984 u84 84),(R Z4984 u12 12),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1756,(R Z6175 u80 80),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z7459 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1206 20),Z5225,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1987 39),Z6518,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),Z7673,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4447,Z478,Z478⟩,⟨Z1406,Z5527,Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z6839 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z694,Z4707,Z694,Z694⟩,⟨(R u29 Z1564 29),Z5806,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2433 u103 103),(R Z7293 u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3569⟩,⟨⟨(R u20 Z1002 20),(R Z5011 u12 12),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1815,Z6246,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7504,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩⟩,⟨⟨⟨Z244,Z4211,Z244,Z244⟩,⟨(R u93 Z1287 93),Z5262,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),Z6586,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z2990 126),Z7742,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z508,Z4496,Z508,Z508⟩,⟨Z1445,Z5599,Z1445,Z1445⟩,⟨(R u45 Z2306 45),(R Z6869 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3327⟩,⟨⟨Z767,(R Z4924 u12 12),Z767,Z767⟩,⟨Z1606,(R Z5998 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z7378 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3616⟩,⟨⟨(R u93 Z1082 93),Z5059,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z6311 u80 80),Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z7526,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4071 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨Z1936,Z6403,Z1936,Z1936⟩,⟨Z2828,Z7574,Z2828,Z2828⟩⟩,⟨⟨(R u39 Z319 39),Z4334,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨Z2157,(R Z6752 u68 68),Z2157,Z2157⟩,⟨(R u124 Z3035 124),Z7785,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z551,Z4551,Z551,Z551⟩,⟨(R u93 Z1490 93),Z5675,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z7192 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩,⟨⟨Z927,(R Z4967 u12 12),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7435 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4103 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,Z5164,Z1181,Z1181⟩,⟨Z1963,Z6470,Z1963,Z1963⟩,⟨(R u56 Z2852 56),(R Z7645 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4404,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1383,Z5488,Z1383,Z1383⟩,⟨Z2198,(R Z6807 u68 68),Z2198,Z2198⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4652,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5746,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7225,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3533⟩,⟨⟨(R u20 Z990 20),(R Z4991 u12 12),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1762,Z6194,Z1762,Z1762⟩,⟨Z2575,(R Z7475 u80 80),Z2575,Z2575⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5237,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u39 Z1999 39),Z6535,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2956,Z7678,Z2956,Z2956⟩⟩,⟨⟨Z488,Z4466,Z488,Z488⟩,⟨Z1410,Z5536,Z1410,Z1410⟩,⟨Z2241,(R Z6843 u68 68),Z2241,Z2241⟩,(R Z3263 u125 125)⟩,⟨⟨Z715,(R Z4907 u12 12),Z715,Z715⟩,⟨(R u29 Z1568 29),Z5856,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2451 64),Z7307,(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3575⟩,⟨⟨(R u20 Z1006 20),(R Z5020 u12 12),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1821,Z6258,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7509,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩⟩,⟨⟨⟨Z267,Z4216,Z267,Z267⟩,⟨Z1307,Z5270,Z1307,Z1307⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6630 u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3015,(R Z7749 u108 108),Z3015,Z3015⟩⟩,⟨⟨Z512,Z4515,Z512,Z512⟩,⟨(R u124 Z1452 124),Z5607,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),Z6950,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨(R Z774 u80 80),(R Z4928 u12 12),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1627,(R Z6010 u68 68),Z1627,Z1627⟩,⟨(R u113 Z2507 113),(R Z7401 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨Z1101,Z5063,Z1101,Z1101⟩,⟨Z1856,(R Z6342 u80 80),Z1856,Z1856⟩,⟨(R Z2731 u125 125),Z7535,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,Z5072,Z1119,Z1119⟩,⟨(R (R Z1869 u68 68) u108 108),Z6362,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2770,Z7542,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z276 72),Z4230,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1322,Z5280,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3023 u60 60),Z7755,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4527,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),Z5620,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z7029,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨Z793,(R Z4952 u12 12),Z793,Z793⟩,⟨(R (R Z1655 u80 80) u128 128),Z6046,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z7409 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨Z35,(R Z4080 u12 12),Z35,Z35⟩,⟨Z1146,Z5139,Z1146,Z1146⟩,⟨Z1946,Z6426,Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u120 120),Z7585,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4350,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1357,Z5449,Z1357,Z1357⟩,⟨Z2162,(R (R Z6784 u68 68) u80 80),Z2162,Z2162⟩,⟨Z3044,Z7810,Z3044,Z3044⟩⟩,⟨⟨Z560,Z4572,Z560,Z560⟩,⟨(R (R u93 Z1499 93) u125 125),Z5711,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2360 109),Z7203,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3460⟩,⟨⟨(R Z933 u84 84),(R Z4973 u12 12),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,(R Z6142 u108 108),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R (R Z7446 u80 80) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3688⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨Z1196,Z5186,Z1196,Z1196⟩,⟨Z1972,Z6486,Z1972,Z1972⟩,⟨(R u56 Z2859 56),Z7654,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5502,Z1390,Z1390⟩,⟨Z2210,(R Z6820 u68 68),Z2210,Z2210⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4674,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5769,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2398 45),Z7235,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3540⟩,⟨⟨(R u20 Z995 20),(R Z4997 u12 12),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u39 Z1783 39),Z6218,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2589 49),Z7490,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4187,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u72 Z1235 72),Z5248,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z2031 39),Z6554,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2976 124),Z7725,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,Z4475,Z498,Z498⟩,⟨(R u20 Z1415 20),Z5554,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6851 u68 68),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3317⟩,⟨⟨Z722,(R Z4912 u12 12),Z722,Z722⟩,⟨(R u93 Z1583 93),(R (R Z5970 u68 68) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7316,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3591⟩,⟨⟨(R u29 Z1044 29),(R Z5036 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z6278,Z1830,Z1830⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z7515 u108 108),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z5097,Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z6378,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R Z7547 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4235,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1332,Z5297,Z1332,Z1332⟩,⟨Z2133,Z6674,Z2133,Z2133⟩,⟨(R u124 Z3028 124),Z7770,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z543,Z4532,Z543,Z543⟩,⟨(R u29 Z1481 29),Z5653,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7087,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3410⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4956 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6078,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7417 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4087 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,Z5147,Z1170,Z1170⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨(R u56 Z2844 56),(R Z7614 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z382 72),Z4378,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z6793 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7823 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z564,Z4599,Z564,Z564⟩,⟨(R u29 Z1503 29),Z5719,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z7211,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3465⟩,⟨⟨Z979,(R Z4980 u12 12),Z979,Z979⟩,⟨Z1750,Z6158,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R Z7451 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1202 20),Z5217,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1976,(R Z6506 u108 108),Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z7667 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4434,Z455,Z455⟩,⟨Z1395,Z5520,Z1395,Z1395⟩,⟨Z2232,(R Z6831 u68 68),Z2232,Z2232⟩,Z3211⟩,⟨⟨Z671,Z4691,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5797,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z7274 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3564⟩,⟨⟨(R u20 Z999 20),(R Z5005 u12 12),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1812 u103 103),(R Z6235 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z7501,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4207,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5258,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6575 u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7736,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z502,Z4492,Z502,Z502⟩,⟨Z1440,Z5587,Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R (R Z6863 u68 68) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3324⟩,⟨⟨Z747,(R Z4920 u12 12),Z747,Z747⟩,⟨(R u93 Z1593 93),(R Z5986 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z7346 u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3613⟩,⟨⟨(R u93 Z1070 93),(R Z5046 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z6298 u80 80),Z1834,Z1834⟩,⟨Z2681,Z7519,Z2681,Z2681⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z5110,Z1135,Z1135⟩,⟨Z1930,Z6390,Z1930,Z1930⟩,⟨(R u56 Z2796 56),Z7570,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z298,Z4326,Z298,Z298⟩,⟨Z1344,Z5420,Z1344,Z1344⟩,⟨Z2151,Z6694,Z2151,Z2151⟩,⟨(R u124 Z3032 124),(R Z7778 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨(R u93 Z1486 93),Z5663,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R Z7188 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4961 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6102,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7428 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4098 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1175,Z5158,Z1175,Z1175⟩,⟨Z1960,Z6458,Z1960,Z1960⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7639,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4395,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1380,Z5472,Z1380,Z1380⟩,⟨(R Z2188 u108 108),(R (R Z6799 u68 68) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7844,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4619,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5737,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7218,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3528⟩,⟨⟨(R Z985 u84 84),(R Z4985 u12 12),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,Z6178,Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z7466 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5230,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u39 Z1990 39),Z6519,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),Z7674,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4450,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z5532,Z1407,Z1407⟩,⟨(R Z2238 u108 108),(R Z6840 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z695,Z4708,Z695,Z695⟩,⟨(R u29 Z1565 29),Z5810,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z7298 u80 80),Z2435,Z2435⟩,Z3570⟩,⟨⟨(R u20 Z1003 20),(R Z5014 u12 12),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1817 u103 103),Z6250,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7505 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩⟩,⟨⟨⟨Z247,Z4212,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5263,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2069 72),Z6590,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u126 Z2991 126),Z7743,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z509,Z4510,Z509,Z509⟩,⟨(R u124 Z1446 124),Z5601,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2309 45),(R Z6870 u68 68),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3333⟩,⟨⟨(R Z771 u80 80),(R Z4925 u12 12),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u64 Z1616 64),(R (R Z6002 u68 68) u108 108),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u49 Z2496 49),Z7390,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3617⟩,⟨⟨(R u93 Z1083 93),Z5060,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R Z6315 u80 80),Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z7531,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4072 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,Z5127,Z1142,Z1142⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨Z2831,Z7580,Z2831,Z2831⟩⟩,⟨⟨(R u39 Z320 39),Z4336,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨Z2158,(R (R Z6779 u68 68) u80 80),Z2158,Z2158⟩,⟨Z3037,Z7787,Z3037,Z3037⟩⟩,⟨⟨Z555,Z4552,Z555,Z555⟩,⟨(R u93 Z1491 93),Z5697,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R (R Z7195 u80 80) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩,⟨⟨Z928,(R Z4968 u12 12),Z928,Z928⟩,⟨Z1712,Z6122,Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z7438 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4104 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,Z5173,Z1184,Z1184⟩,⟨Z1966,Z6474,Z1966,Z1966⟩,⟨(R u56 Z2853 56),Z7646,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨Z1384,Z5489,Z1384,Z1384⟩,⟨Z2199,(R Z6810 u68 68),Z2199,Z2199⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z618,Z4654,Z618,Z618⟩,⟨(R u93 Z1531 93),Z5754,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z7228,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3534⟩,⟨⟨(R u20 Z991 20),(R Z4992 u12 12),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1763,(R Z6206 u108 108),Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R Z7477 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4170,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1216 56),Z5241,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z2001 39),(R Z6542 u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7680,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z489,Z4467,Z489,Z489⟩,⟨Z1411,Z5537,Z1411,Z1411⟩,⟨Z2243,(R Z6844 u68 68),Z2243,Z2243⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z718 u80 80),(R Z4908 u12 12),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5954 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2452 64),Z7308,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3577⟩,⟨⟨(R u20 Z1008 20),(R Z5022 u12 12),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1822,(R Z6266 u108 108),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7510,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4219,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1315,Z5271,Z1315,Z1315⟩,⟨Z2083,(R Z6634 u108 108),Z2083,Z2083⟩,⟨Z3017,(R Z7750 u108 108),Z3017,Z3017⟩⟩,⟨⟨Z524,Z4516,Z524,Z524⟩,⟨(R u124 Z1455 124),Z5608,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6951,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z776,(R Z4930 u12 12),Z776,Z776⟩,⟨Z1637,(R Z6014 u68 68),Z1637,Z1637⟩,⟨(R u113 Z2508 113),(R Z7403 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨Z1105,Z5064,Z1105,Z1105⟩,⟨(R Z1865 u108 108),Z6350,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,Z7537,Z2734,Z2734⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z5091,Z1121,Z1121⟩,⟨(R (R Z1870 u68 68) u108 108),Z6366,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u126 Z2777 126),Z7543,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u72 Z277 72),Z4231,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1328,Z5284,Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z6658,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3024 u60 60),Z7757,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z539,Z4528,Z539,Z539⟩,⟨(R u29 Z1476 29),Z5633,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z7054,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3385⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4953 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6050,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z7411 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4082 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1147,Z5141,Z1147,Z1147⟩,⟨Z1947,Z6430,Z1947,Z1947⟩,⟨(R (R Z2838 u103 103) u120 120),Z7606,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4351,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1358,Z5454,Z1358,Z1358⟩,⟨Z2171,(R (R (R Z6786 u68 68) u80 80) u108 108),Z2171,Z2171⟩,⟨Z3051,(R Z7818 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z561,Z4587,Z561,Z561⟩,⟨Z1500,Z5712,Z1500,Z1500⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7206,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3462⟩,⟨⟨Z934,(R Z4974 u12 12),Z934,Z934⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z7447 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4123,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z5211,Z1198,Z1198⟩,⟨Z1973,Z6495,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7655,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4428,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2211,(R (R Z6822 u68 68) u108 108),Z2211,Z2211⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4675,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5773,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2409 109),Z7244,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3542⟩,⟨⟨(R u20 Z996 20),(R Z5001 u12 12),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z6219,Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z7493,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨Z194,Z4202,Z194,Z194⟩,⟨(R u72 Z1241 72),Z5252,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u39 Z2032 39),Z6558,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 Z2979 126),Z7733,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z499,Z4479,Z499,Z499⟩,⟨(R u20 Z1418 20),Z5567,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6852 u68 68),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3319⟩,⟨⟨Z724,(R Z4914 u12 12),Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5974 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7318,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3594⟩,⟨⟨(R u29 Z1050 29),(R Z5037 u12 12),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,Z6282,Z1831,Z1831⟩,⟨(R u124 Z2662 124),Z7516,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4050 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,Z5101,Z1132,Z1132⟩,⟨(R u109 Z1906 109),Z6382,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7550 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z287 72),Z4236,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1335,Z5298,Z1335,Z1335⟩,⟨Z2136,Z6678,Z2136,Z2136⟩,⟨(R u124 Z3029 124),Z7772,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z544,Z4533,Z544,Z544⟩,⟨(R u29 Z1483 29),Z5654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z7124,Z2329,Z2329⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4957 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7421 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4094 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,Z5151,Z1171,Z1171⟩,⟨Z1951,Z6450,Z1951,Z1951⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7625,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u72 Z389 72),Z4379,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1369,Z5459,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z6794 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3093 124),(R Z7825 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z594,Z4602,Z594,Z594⟩,⟨(R u29 Z1505 29),Z5720,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7213,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3467⟩,⟨⟨Z980,(R Z4981 u12 12),Z980,Z980⟩,⟨Z1751,Z6162,Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R (R Z7454 u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨(R u39 Z1983 39),Z6510,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R Z7668 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨Z1396,Z5521,Z1396,Z1396⟩,⟨Z2235,(R (R Z6832 u68 68) u108 108),Z2235,Z2235⟩,(R u64 Z3216 64)⟩,⟨⟨Z682,Z4692,Z682,Z682⟩,⟨(R u29 Z1556 29),Z5801,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z7281,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3566⟩,⟨⟨(R u20 Z1000 20),(R Z5006 u12 12),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1813 u103 103),Z6238,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z7502,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4209,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5259,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2042 56),Z6578,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2986 124),Z7737,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z506,Z4494,Z506,Z506⟩,⟨Z1442,Z5593,Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R (R Z6864 u68 68) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨Z748,(R Z4922 u12 12),Z748,Z748⟩,⟨(R u93 Z1594 93),(R Z5990 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z7363 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩,⟨⟨(R u93 Z1076 93),(R Z5050 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z6302 u80 80),Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z7523,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,Z5116,Z1137,Z1137⟩,⟨Z1931,Z6394,Z1931,Z1931⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7571 u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨Z1347,Z5421,Z1347,Z1347⟩,⟨Z2152,Z6702,Z2152,Z2152⟩,⟨(R u124 Z3033 124),Z7782,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z548,Z4549,Z548,Z548⟩,⟨(R u93 Z1487 93),Z5667,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R Z7189 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3430⟩,⟨⟨Z883,(R Z4965 u12 12),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6106,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z7430 u80 80),Z2522,Z2522⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4099 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1179,Z5159,Z1179,Z1179⟩,⟨Z1961,Z6462,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7640,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4402,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1381,Z5474,Z1381,Z1381⟩,⟨Z2189,(R Z6800 u68 68),Z2189,Z2189⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7846,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4649,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1528 93),Z5738,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R Z7220 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3530⟩,⟨⟨(R Z986 u84 84),(R Z4986 u12 12),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,Z6182,Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R (R Z7470 u80 80) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),Z5234,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1996 39),Z6526,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2942 u125 125),Z7675,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z485 u12 12),Z4451,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1408,Z5533,Z1408,Z1408⟩,⟨(R Z2239 u108 108),(R (R Z6841 u68 68) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z696,(R Z4904 u12 12),Z696,Z696⟩,⟨(R u29 Z1566 29),Z5842,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2445 64),(R (R Z7300 u80 80) u108 108),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3572⟩,⟨⟨(R u20 Z1004 20),(R Z5015 u12 12),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7506,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩⟩,⟨⟨⟨Z256,Z4214,Z256,Z256⟩,⟨(R u93 Z1293 93),Z5267,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2071 72),Z6594,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2999,Z7744,Z2999,Z2999⟩⟩,⟨⟨Z510,Z4511,Z510,Z510⟩,⟨(R u124 Z1449 124),Z5602,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2312 45),(R Z6876 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨(R Z772 u80 80),(R Z4926 u12 12),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u64 Z1624 64),(R (R Z6003 u68 68) u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2505 49),(R Z7398 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩,⟨⟨Z1091,Z5061,Z1091,Z1091⟩,⟨Z1847,(R Z6326 u80 80),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z7532 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4075 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,Z5128,Z1143,Z1143⟩,⟨Z1940,Z6410,Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7581 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4342,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨Z2159,(R (R Z6780 u68 68) u80 80),Z2159,Z2159⟩,⟨Z3038,Z7789,Z3038,Z3038⟩⟩,⟨⟨Z556,Z4555,Z556,Z556⟩,⟨(R u93 Z1493 93),Z5701,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z7198 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3455⟩,⟨⟨(R Z930 u84 84),(R Z4969 u12 12),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z6126,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z7442 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4118 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,Z5177,Z1190,Z1190⟩,⟨Z1967,Z6478,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7647,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4419,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z5493,Z1386,Z1386⟩,⟨Z2203,(R (R Z6811 u68 68) u108 108),Z2203,Z2203⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4655,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5756,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z7231 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩,⟨⟨(R u20 Z992 20),(R Z4993 u12 12),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,(R Z6207 u108 108),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z7484 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4171,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5242,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u39 Z2002 39),(R Z6543 u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7689,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z495,Z4470,Z495,Z495⟩,⟨Z1412,Z5541,Z1412,Z1412⟩,⟨Z2244,(R Z6848 u68 68),Z2244,Z2244⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R Z719 u80 80),(R Z4909 u12 12),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5958 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2454 64),Z7311,(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3578⟩,⟨⟨(R u20 Z1009 20),(R Z5023 u12 12),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1826,(R Z6267 u108 108),Z1826,Z1826⟩,⟨Z2626,Z7512,Z2626,Z2626⟩,Z3823⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4226,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1316,Z5272,Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R Z6638 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,(R Z7751 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z529,Z4519,Z529,Z529⟩,⟨(R u124 Z1458 124),Z5610,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩,⟨⟨Z780,(R Z4931 u12 12),Z780,Z780⟩,⟨Z1643,(R Z6018 u68 68),Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R Z7405 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨Z1114,Z5066,Z1114,Z1114⟩,⟨(R (R Z1866 u68 68) u108 108),Z6354,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2750 56),(R Z7539 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,Z5092,Z1122,Z1122⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u126 Z2778 126),Z7544,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u72 Z284 72),Z4232,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1329,Z5292,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6662,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3025,Z7759,Z3025,Z3025⟩⟩,⟨⟨Z541,Z4530,Z541,Z541⟩,⟨(R u29 Z1477 29),Z5642,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z7080 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3403⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4954 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6054,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z7412 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4083 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨Z1948,Z6434,Z1948,Z1948⟩,⟨(R u56 Z2841 56),Z7608,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z334 72),Z4352,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1359,Z5455,Z1359,Z1359⟩,⟨Z2180,(R (R Z6787 u68 68) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R Z7819 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z562,Z4588,Z562,Z562⟩,⟨(R u29 Z1501 29),Z5716,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z7207,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3463⟩,⟨⟨Z936,(R Z4978 u12 12),Z936,Z936⟩,⟨Z1736,Z6150,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z7449 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1200,Z5212,Z1200,Z1200⟩,⟨Z1974,Z6498,Z1974,Z1974⟩,⟨(R u56 Z2863 56),Z7656,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨Z2212,(R Z6823 u68 68),Z2212,Z2212⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4689,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z7272 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3543⟩,⟨⟨(R u20 Z997 20),(R Z5002 u12 12),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1799,Z6222,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7494 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4203,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5253,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6562,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7734 u108 108),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z500,Z4487,Z500,Z500⟩,⟨(R u20 Z1424 20),Z5572,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6854 u68 68),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3320⟩,⟨⟨Z729,(R Z4915 u12 12),Z729,Z729⟩,⟨(R u93 Z1591 93),(R Z5978 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7320,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3595⟩,⟨⟨(R u29 Z1051 29),(R Z5041 u12 12),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,Z6286,Z1832,Z1832⟩,⟨(R u124 Z2668 124),Z7517,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4051 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z5104,Z1133,Z1133⟩,⟨(R Z1920 u103 103),Z6386,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7559,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z288 72),Z4250,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨Z2138,Z6682,Z2138,Z2138⟩,⟨(R u124 Z3030 124),(R Z7776 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z545,Z4534,Z545,Z545⟩,⟨(R u93 Z1484 93),Z5658,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R Z7154 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4959 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6090,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7424 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4095 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,Z5152,Z1172,Z1172⟩,⟨Z1953,Z6451,Z1953,Z1953⟩,⟨(R u56 Z2846 56),Z7633,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z395 72),Z4383,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1370,Z5463,Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z6795 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7833,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4603,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1506 29),Z5724,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z7215,Z2382,Z2382⟩,Z3512⟩,⟨⟨(R Z983 u84 84),(R Z4982 u12 12),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1753,Z6170,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R Z7455 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4147,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1205 56),Z5224,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1984 39),Z6514,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R Z7669 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z466,Z4446,Z466,Z466⟩,⟨Z1402,Z5522,Z1402,Z1402⟩,⟨(R Z2236 u108 108),(R Z6833 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3237⟩,⟨⟨Z692,Z4706,Z692,Z692⟩,⟨(R u29 Z1557 29),Z5802,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),Z7285,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3568⟩,⟨⟨(R u20 Z1001 20),(R Z5007 u12 12),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1814 u103 103),Z6242,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z7503,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5261,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),Z6582,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2988 124),Z7739,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,Z4495,Z507,Z507⟩,⟨(R u124 Z1443 124),Z5598,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),(R (R Z6865 u68 68) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3326⟩,⟨⟨Z750,(R Z4923 u12 12),Z750,Z750⟩,⟨(R u93 Z1595 93),(R Z5994 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z7368,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3615⟩,⟨⟨(R u93 Z1077 93),Z5058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z6309 u80 80),Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z7524 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4070 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1138,Z5117,Z1138,Z1138⟩,⟨Z1934,Z6402,Z1934,Z1934⟩,⟨(R u39 Z2807 39),Z7572,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z316 39),Z4332,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2156,(R Z6751 u68 68),Z2156,Z2156⟩,⟨(R u124 Z3034 124),Z7783,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z550,Z4550,Z550,Z550⟩,⟨(R u93 Z1489 93),Z5671,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z7191 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨(R u20 Z894 20),(R Z4966 u12 12),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7432 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4100 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,Z5160,Z1180,Z1180⟩,⟨Z1962,(R Z6466 u108 108),Z1962,Z1962⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7643,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4403,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1382,Z5476,Z1382,Z1382⟩,⟨Z2197,(R Z6806 u68 68),Z2197,Z2197⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4651,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z5742,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z7223,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3531⟩,⟨⟨Z988,(R Z4990 u12 12),Z988,Z988⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R (R Z7472 u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1212 20),Z5236,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1998 39),Z6534,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2946,Z7676,Z2946,Z2946⟩⟩,⟨⟨Z486,Z4452,Z486,Z486⟩,⟨Z1409,Z5535,Z1409,Z1409⟩,⟨(R Z2240 u108 108),(R Z6842 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z714,(R Z4906 u12 12),Z714,Z714⟩,⟨(R u29 Z1567 29),Z5846,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2447 64),(R Z7305 u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3574⟩,⟨⟨(R u20 Z1005 20),(R Z5016 u12 12),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,Z6255,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7508,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩⟩,⟨⟨⟨Z264,Z4215,Z264,Z264⟩,⟨Z1304,Z5268,Z1304,Z1304⟩,⟨(R u72 Z2074 72),Z6610,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3012,(R Z7748 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z511,Z4514,Z511,Z511⟩,⟨Z1451,Z5603,Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z6944 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3337⟩,⟨⟨(R Z773 u80 80),(R Z4927 u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u64 Z1625 64),(R Z6006 u68 68),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2506 113),(R Z7400 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨Z1095,Z5062,Z1095,Z1095⟩,⟨Z1850,(R Z6330 u80 80),Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z7533,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,Z5133,Z1144,Z1144⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R Z2835 u120 120),Z7582,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z328 72),Z4345,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1355,Z5443,Z1355,Z1355⟩,⟨Z2160,(R (R Z6782 u68 68) u80 80),Z2160,Z2160⟩,⟨Z3042,(R Z7799 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z557,Z4563,Z557,Z557⟩,⟨(R u93 Z1494 93),Z5708,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7199 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3456⟩,⟨⟨(R Z931 u84 84),(R Z4970 u12 12),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,Z6130,Z1729,Z1729⟩,⟨(R u49 Z2530 49),(R Z7444 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4119 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5178,Z1193,Z1193⟩,⟨Z1969,Z6479,Z1969,Z1969⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7648,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z429,Z4422,Z429,Z429⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2205,(R Z6812 u68 68),Z2205,Z2205⟩,(R u126 Z3201 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4656,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5760,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7232,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3538⟩,⟨⟨(R u20 Z993 20),(R Z4995 u12 12),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u39 Z1770 39),Z6210,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2586 49),(R Z7486 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4172,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z5246,Z1229,Z1229⟩,⟨(R u39 Z2003 39),Z6546,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2970 u60 60),(R Z7690 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,Z4471,Z496,Z496⟩,⟨Z1413,Z5546,Z1413,Z1413⟩,⟨Z2247,(R (R Z6849 u68 68) u108 108),Z2247,Z2247⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z720 u80 80),(R Z4910 u12 12),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5962 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2455 64),Z7312,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3585⟩,⟨⟨(R u20 Z1011 20),(R Z5024 u12 12),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1827,Z6270,Z1827,Z1827⟩,⟨Z2628,Z7513,Z2628,Z2628⟩,Z3826⟩⟩,⟨⟨⟨(R Z273 u8 8),Z4227,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u45 Z2090 45),(R Z6639 u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3020 u60 60),(R Z7752 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z531,Z4520,Z531,Z531⟩,⟨(R u29 Z1470 29),Z5612,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6979,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3355⟩,⟨⟨Z781,(R Z4932 u12 12),Z781,Z781⟩,⟨(R Z1653 u80 80),(R Z6022 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R Z7406 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨Z1117,Z5067,Z1117,Z1117⟩,⟨(R Z1867 u68 68),Z6355,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u126 Z2768 126),Z7540,(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26343 ok26343)
