import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s36471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10938990620) (lf 1108015265201700972) (lf 57349)) (node (lf 61026049777679) (lf 918828887084204060) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513254010252525640) (lf 9298059832039456702516) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8389566549) (lf 936849887965347896) (lf 8389566549) (lf 8389566549))) (node (node (lf 145140366778372) (lf 13087014942) (lf 145140366778372) (lf 145140366778372)) (node (lf 9076653869361651925142) (lf 783720896249823262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 117654187327552) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 140751448006736) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 954862087049461892) (lf 918841538447507508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592313) (lf 117653516173342) (lf 4362592313) (lf 4362592313)) (node (lf 1990891) (lf 138001863180296) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1071964470836232200) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 109964249645128) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 810743594733699118) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 1130494775867523092) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 7674728330355460833316) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 4496818204) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 1135002771930857500) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1144013269855109172) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 891820488761327684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9887797121270128132100) (lf 107213926957100) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1007677) (lf 918829986595848222) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 963880277863219272) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1071984265065775208) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 100066497396790) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412128261) (lf 783720897457799212) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 135250333057032) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 140753461166088) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298439) (lf 1144026468625399884) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 9371765740242601426990) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 882790749182656534) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 1153030367398641702) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 138551552344092) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337380) (lf 963870381587218460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9371864823832450269238) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050111280365782) (lf 140754334285892) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9961593105864873598986) (lf 1135001672419401772) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466523) (lf 1144013269854748702) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 117654187327566) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 140754334613612) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 1135014320695902262) (lf 1269907) (lf 1269907)) (node (lf 47834058006599) (lf 7527091331768779194412) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986864231) (lf 1130517865075179532) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 1062968268711362572) (lf 3506491) (lf 3506491))) (node (node (lf 11611234443) (lf 117658683703382) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 918829987938271278) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 936838890701586468) (lf 17114718439) (lf 17114718439)) (node (lf 3244399) (lf 8560181070686570725444) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 107214597963806) (lf 4764852231) (lf 4764852231)) (node (lf 34638441930775) (lf 112155421147164) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856248573974) (lf 1144024264971190336) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040507) (lf 140750777180230) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 107214061436974) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 138546787123230) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 127553751703656) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 891790796242665480) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 117660831105088) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 900814489917128748) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 882790748645785614) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 9002839851673342902292) (lf 3342663) (lf 3342663))) (node (node (lf 130303739076749) (lf 98959536406556) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 819754093462863924) (lf 61028331806735) (lf 61028331806735)) (node (lf 1153052362330144976) (lf 118758397141030) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 3506557) (lf 8781587036667273412678) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 90119) (lf 107213926793244) (lf 9076870070726705397868) (lf 90119)) (node (lf 855780147877691534) (lf 94564442800156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712329) (lf 9298077846437966217268) (lf 1712329) (lf 1712329)) (node (lf 68727329169461) (lf 1130531062167699512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2885804043) (lf 139648916504606) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 900814488306286622) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 139646433230912) (lf 778323) (lf 778323)) (node (lf 14093884496544902398014) (lf 138004548747372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832446984211) (lf 963869282075697204) (lf 47832446984211) (lf 47832446984211)) (node (lf 565315) (lf 963886874261880862) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 138002668584968) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1044943972181000200) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 1135017065582231619) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906181) (lf 7822230230848925761582) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484331) (lf 936833944576983060) (lf 16980484331) (lf 16980484331)) (node (lf 3359063) (lf 8560226089090658467876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 5235040284) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 900818886352863260) (lf 16308936883) (lf 16308936883)) (node (lf 1531287650685304900) (lf 100060793143350) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8523800663) (lf 118760410406980) (lf 8523800663) (lf 8523800663))) (node (node (lf 13758472325) (lf 918828892922937388) (lf 13758472325) (lf 13758472325)) (node (lf 417835) (lf 95663954444318) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1144024264971386952) (lf 2056403) (lf 2056403)) (node (lf 3260675) (lf 1108013062084804712) (lf 3260675) (lf 3260675))) (node (node (lf 12416376981) (lf 918841538581725238) (lf 12416376981) (lf 12416376981)) (node (lf 97926681115943859833552900) (lf 783720899605282860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 17181925384) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 6789140486433576091660) (lf 3277107) (lf 3277107))) (node (node (lf 15637880999) (lf 13087014990) (lf 15637880999) (lf 15637880999)) (node (lf 1679437) (lf 954858784151830574) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1044920335768289302) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162467) (lf 1153055656166457382) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221601413) (lf 94560953065502) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 109955995140124) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 9298113876334496874550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050110474928310) (lf 118760544624710) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 95667109314694) (lf 810743593928343587) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056347) (lf 100060793061406) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 139646433230926) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 1130538762373087342) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 109964249595968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 9371765739143089799212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 1130531059214909452) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 7674584203072756809742) (lf 3408193) (lf 3408193))) (node (node (lf 15771984011) (lf 1135024762163740739) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 954858784957300782) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 1071946881670430756) (lf 140203773452463) (lf 140203773452463)) (node (lf 3252619) (lf 972891881875308612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 13086752798) (lf 10134610055) (lf 10134610055)) (node (lf 65424633258007) (lf 1144026463994478620) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 112156629106752) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 1044949473161969744) (lf 2089211) (lf 2089211))) (node (node (lf 46731190509587) (lf 1144009971319816227) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362592303) (lf 954873077803057182) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 137998104625160) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 118757322309640) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 13087014976) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 9371864818334892130348) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 118757658837006) (lf 1908967) (lf 1908967)) (node (lf 3457357) (lf 140751985082388) (lf 3457357) (lf 3457357))) (node (node (lf 1062944631225090188) (lf 112155286552604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61029271330887) (lf 9371765743541136310324) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753462165712) (lf 1130533259983028262) (lf 140753462165712) (lf 140753462165712)) (node (lf 3408255) (lf 140751985492038) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 98966985670684) (lf 548883) (lf 548883)) (node (lf 1071961176664227982) (lf 819750793317302300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151123) (lf 98962489589812) (lf 5839151123) (lf 5839151123)) (node (lf 139104664461525) (lf 1130534360702631992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476787339) (lf 878297596391964716) (lf 11476787339) (lf 11476787339)) (node (lf 4362543157) (lf 963864884028997662) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 918844281589432392) (lf 1007691) (lf 1007691)) (node (lf 9445881521099734106334) (lf 138005085618292) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256632915856606773254) (lf 107214464090164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1614019) (lf 117654187327518) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 138004279394312) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 118761215098888) (lf 3227943) (lf 3227943))) (node (node (lf 12282355879) (lf 963882483530252364) (lf 12282355879) (lf 12282355879)) (node (lf 1044949476249747652) (lf 9371756733043346669614) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 1071941933398343700) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391835) (lf 9076734923155465437220) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 117658683621404) (lf 872488965) (lf 872488965)) (node (lf 31339638579237) (lf 963869282075574300) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650685190164) (lf 1135007169977516086) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 69826975031351) (lf 1062957274601717828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 954870334929666092) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 98960341893150) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1135019264605536332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 1071986464089030764) (lf 3350935) (lf 3350935))) (node (node (lf 1515669) (lf 954870335600754742) (lf 1515669) (lf 1515669)) (node (lf 125908377247941) (lf 7379508371979579588652) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 738675560435449868) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 7231952416195958210572) (lf 3424565) (lf 3424565))) (node (node (lf 127555698213028) (lf 963886881576763476) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535388872717) (lf 1144009971319963694) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808201775) (lf 1107970730551590934) (lf 61029808201775) (lf 61029808201775)) (node (lf 3211625) (lf 8560181064089500958776) (lf 3211625) (lf 3211625)))) (node (node (node (lf 882795696851353733) (lf 95668450738206) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9002857885867424759972) (lf 117653516058652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1144014369366736950) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815033) (lf 1062958374113345606) (lf 7986815033) (lf 7986815033))) (node (node (lf 1712269) (lf 107214061174830) (lf 1712269) (lf 1712269)) (node (lf 4362575901) (lf 1135007169977434142) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 1144030862041153620) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 140753864188020) (lf 3293453) (lf 3293453))) (node (node (lf 10551816850382935736334) (lf 5235015715) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023044231) (lf 954857684640202796) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 7674674275065304383502) (lf 3547567) (lf 3547567))) (node (node (lf 7315234859) (lf 138549404860512) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898132620) (lf 9298122879135705120814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960209) (lf 140754334023716) (lf 16040960209) (lf 16040960209)) (node (lf 3539321) (lf 1153035866970128452) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355901063) (lf 13086867486) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 139646433083420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 117653516173376) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 1071971070926241872) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182981059645083369476) (lf 878301994975412276) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309023) (lf 1144024264971190302) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 85222217662472) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 882806686598234120) (lf 3490077) (lf 3490077))) (node (node (lf 10773348923200854310916) (lf 138551552344128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 1135001672419491884) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1071941932995690510) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 7674737329858134196246) (lf 3457359) (lf 3457359))) (node (node (lf 1433647) (lf 6442696732) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 954862082686713908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 1107976778201088038) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 1153052359779008582) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 100060054863900) (lf 1204357) (lf 1204357)) (node (lf 167130062766124) (lf 95662746484764) (lf 167130062766124) (lf 167130062766124)) (node (lf 14295916691) (lf 954862083492184116) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 1130538758749208632) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 42333143932939) (lf 878300894926897196) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515701) (lf 810743593928343582) (lf 1515701) (lf 1515701)) (node (lf 1810635) (lf 1135017065582280776) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 17181638779) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429642899) (lf 1144013272338382900) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 139646433230878) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 138004682096648) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 127557845188616) (lf 3244331) (lf 3244331))) (node (node (lf 15503646887) (lf 1135019264605519907) (lf 15503646887) (lf 15503646887)) (node (lf 5302231115) (lf 819750794927980590) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 140754333892628) (lf 16980484301) (lf 16980484301)) (node (lf 3318163) (lf 1153056755543883812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 6442999836) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 100059853537308) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 900819987475267638) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310323415) (lf 1130537660042870852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 43432789794823) (lf 94564442988588) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564843) (lf 954862082686615582) (lf 1564843) (lf 1564843)) (node (lf 138553297895628) (lf 963882476886474828) (lf 138553297895628) (lf 138553297895628)) (node (lf 3514795) (lf 1108015261108060268) (lf 3514795) (lf 3514795))) (node (node (lf 118759605059732) (lf 100066497658934) (lf 118759605059732) (lf 118759605059732)) (node (lf 8412634141899923931268) (lf 810742497369554988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 882790748511567884) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 8707691942095406694412) (lf 3408183) (lf 3408183))) (node (node (lf 3154485291) (lf 1135023665269669972) (lf 3154485291) (lf 3154485291)) (node (lf 12248998395249496195084) (lf 900815589428756526) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13503584176538449985582) (lf 882795697320525860) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3195245) (lf 1153051259327840312) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 98960543219742) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424645268) (lf 918844280247222300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672326) (lf 954873077803057216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105818168) (lf 1098987171132375110) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 5570207763) (lf 107214061289518) (lf 5570207763) (lf 5570207763)) (node (lf 8389107765) (lf 5235015710) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818512) (lf 1144052852273938528) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178773) (lf 828739301008310280) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572064459407374) (lf 116561319460928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486466154191170060422) (lf 1144008871808335916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 698140415144149006) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1153049057485979662) (lf 3342661) (lf 3342661))) (node (node (lf 4094009357) (lf 139651063988320) (lf 4094009357) (lf 4094009357)) (node (lf 61028331806795) (lf 9372080992216517935150) (lf 61028331806795) (lf 61028331806795)) (node (lf 17248919785) (lf 891803996086911014) (lf 17248919785) (lf 17248919785)) (node (lf 3391869) (lf 1153052359644790852) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1188989884648439812) (lf 117653516083230) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802102669479) (lf 1144031961552699420) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 963886874261880896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719069) (lf 1130537660848177232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12147925125) (lf 107214463828020) (lf 12147925125) (lf 12147925125)) (node (lf 8523341855) (lf 112156629106718) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 137999849668616) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 936856480001851400) (lf 3440927) (lf 3440927))) (node (node (lf 15369347237) (lf 139651063988288) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 9298122878036193493036) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 140747891392526) (lf 16040960235) (lf 16040960235)) (node (lf 3195219) (lf 1153055655092715542) (lf 3195219) (lf 3195219))) (node (node (lf 7449468967) (lf 810742494416699420) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 1144013269854847028) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 882806692436803640) (lf 2007157) (lf 2007157)) (node (lf 10939293760) (lf 140751985573968) (lf 10939293760) (lf 10939293760)))))) (node (node (node (node (node (lf 90117) (lf 4496539676) (lf 140753864687732) (lf 90117)) (node (lf 91277957943849737030778894) (lf 94563234840604) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 7822338320538517733428) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 1130517868027969592) (lf 8389566517) (lf 8389566517))) (node (node (lf 1138699) (lf 138549404860446) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 810742494416699422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1135024762163740736) (lf 14564384969) (lf 14564384969)) (node (lf 9335178535360133824700) (lf 127557845606504) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 107214463942708) (lf 1237015) (lf 1237015)) (node (lf 4362575929) (lf 6443089950) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 108862053597192) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 140750642249736) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 7379508373079091216430) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 882790749048438804) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424597) (lf 7674737337554715590692) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 13086752796) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 1144009971319816220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 9372080995515052818484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041811574325428) (lf 1130512371275055172) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11610988683) (lf 900814494413422636) (lf 11610988683) (lf 11610988683)) (node (lf 516147) (lf 95662746484766) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 9298122893429356281928) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 100060054945846) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926090784102505085681668) (lf 7379481350381815316524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 138005219033096) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 140753863868424) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 117660831105102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 900815587818078254) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1130511268676403222) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490145) (lf 1153049059096592422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 139648916504604) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 100062001020956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 100062001217590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365750) (lf 936857584546742342) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9961593105864873598982) (lf 1135014320024813612) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2056371) (lf 100059853537310) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1135024762163740750) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 1099009161364930670) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 1144014369366392867) (lf 1269899) (lf 1269899)) (node (lf 56630687948871) (lf 819749695416352812) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927751) (lf 118757658820620) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 9076861010750892507148) (lf 3522875) (lf 3522875))) (node (node (lf 15772000427) (lf 117654187327555) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 9371864819434403758126) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 118758262923300) (lf 16040911023) (lf 16040911023)) (node (lf 3285391) (lf 8707755023276515573828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 4295254046) (lf 2617434119) (lf 2617434119)) (node (lf 31339772698647) (lf 963882476215304220) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 112155421147200) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007731) (lf 140750776918086) (lf 1007731) (lf 1007731))) (node (node (lf 7748434236364146507923) (lf 1135002771930857507) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 139646432968734) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 129752774959212) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 936826793187459080) (lf 3162391) (lf 3162391))) (node (node (lf 417827) (lf 6442975267) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 918828887218683948) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 891797947900542990) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 7674737328758622568468) (lf 3457353) (lf 3457353))) (node (node (lf 130304812884109) (lf 100059182252060) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 7896026217641687826484) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753462198504) (lf 138003206160422) (lf 140753462198504) (lf 140753462198504)) (node (lf 3539325) (lf 9076734941847163109446) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548871) (lf 95660598911004) (lf 9076897092324469669996) (lf 548871)) (node (lf 1071961176664260774) (lf 1135001672419213340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 9371864822732938641460) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1062950677531951160) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5033287691) (lf 139646432993310) (lf 5033287691) (lf 5033287691)) (node (lf 35737953558581) (lf 918828887084204062) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 1144052852273938496) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 130856380489838) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30238650327047) (lf 98962489376803) (lf 30238650327047) (lf 30238650327047)) (node (lf 581699) (lf 116554675683358) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 14496784392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1062958370958917640) (lf 3326245) (lf 3326245))) (node (node (lf 10846928735012479320070) (lf 1135017070347386952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668971721) (lf 7896017207143898185774) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726093) (lf 1044920335634071572) (lf 15906726093) (lf 15906726093)) (node (lf 3424599) (lf 8707800041680603316260) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 13086867484) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 918833285130780700) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 954863182198341686) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 138003206406212) (lf 8523800631) (lf 8523800631))) (node (node (lf 13758734477) (lf 918841537910636588) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558540946620442) (lf 1135002771930857502) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 9372081006510169096264) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 1130538761970434152) (lf 3293443) (lf 3293443))) (node (node (lf 1515671) (lf 107214598160438) (lf 1515671) (lf 1515671)) (node (lf 117111747322053) (lf 9371729710346070769708) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 698136016963354636) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 7674584201973245181964) (lf 3309875) (lf 3309875))) (node (node (lf 15637880997) (lf 138551552344142) (lf 15637880997) (lf 15637880997)) (node (lf 42336231399437) (lf 963865983540789294) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076637231) (lf 1130531059885998102) (lf 61030076637231) (lf 61030076637231)) (node (lf 3195235) (lf 7305793459875714990136) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074183301) (lf 94568939094046) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025301) (lf 112155286831132) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 963870382258569270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 138003206422598) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1171597) (lf 878300895061114926) (lf 1171597) (lf 1171597)) (node (lf 9224227824150015983770) (lf 954863182198259742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604047) (lf 1144052852273938510) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 140754334629998) (lf 3178765) (lf 3178765))) (node (node (lf 1279055281468424212) (lf 112155286831139) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 98531217821732469624815622) (lf 900814488306450476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1062934733606715404) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 1153012773601722382) (lf 3440961) (lf 3440961))) (node (node (lf 1417261) (lf 1135024766928781398) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 9298113871936450363438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 1098968479434702884) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3375481) (lf 8560226106682844512324) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208351879) (lf 109964249595934) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 117653516173340) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1135019264605519936) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 1130531063778312272) (lf 2056435) (lf 2056435))) (node (node (lf 29139004465157) (lf 1144021519413788718) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592287) (lf 963880277192015902) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 85221680726024) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 891802890870751240) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 138546787123235) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 954857684640317484) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908965) (lf 1044920335231418382) (lf 1908965) (lf 1908965)) (node (lf 3490125) (lf 9076861015148939018260) (lf 3490125) (lf 3490125))) (node (node (lf 1062952877763674252) (lf 5234737180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232104501263) (lf 900818886352961588) (lf 52232104501263) (lf 52232104501263)) (node (lf 140753327947984) (lf 1071947981182058534) (lf 140753327947984) (lf 140753327947984)) (node (lf 3441023) (lf 1153049061244076102) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98960543219740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 95661806960668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1135006070466002996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 1098979474550980664) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 810742494416699427) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639157) (lf 94564442800158) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844098957338) (lf 9371864833728054919240) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9445881521099734106302) (lf 135254427000950) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777031044682629126) (lf 1135006073083625524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630403) (lf 1135024762163740702) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 129752774836232) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 1044949469739221000) (lf 3260711) (lf 3260711))) (node (node (lf 11745419399) (lf 112161125564492) (lf 11745419399) (lf 11745419399)) (node (lf 1044953874766045382) (lf 819750793988456494) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16980484325) (lf 1130534358286712852) (lf 16980484325) (lf 16980484325)) (node (lf 3473755) (lf 1153035864822644772) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 117653516083228) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579221) (lf 98962489376796) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510599237829) (lf 1144014369366474806) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204310421719) (lf 1071964473856475204) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 25840603750411) (lf 963877534184423468) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548443) (lf 900818886352863262) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 1144026463994495052) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1099008061853302892) (lf 3416479) (lf 3416479))) (node (node (lf 1777813) (lf 963870381587324982) (lf 1777813) (lf 1777813)) (node (lf 117111747289221) (lf 7527082324569524437036) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 747682759690207244) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 7305739392490930634764) (lf 3506485) (lf 3506485))) (node (node (lf 15570763942) (lf 116559172075604) (lf 15570763942) (lf 15570763942)) (node (lf 59928820162573) (lf 7527172397661583638574) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 1130538756467507222) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309929) (lf 8781541992974418231352) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 107214061027358) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759956) (lf 6442975260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 9372080996614564446262) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597305) (lf 1130533262130511942) (lf 7852597305) (lf 7852597305))) (node (node (lf 13959807116) (lf 900815587817930787) (lf 13959807116) (lf 13959807116)) (node (lf 8389140541) (lf 1144014369366392862) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818512) (lf 9372081013107238862932) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162383) (lf 140754334679156) (lf 3162383) (lf 3162383))) (node (node (lf 10551960965571011592206) (lf 13086867520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575462789314) (lf 963864884029161516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 7305793436785970806798) (lf 3195205) (lf 3195205))) (node (node (lf 59926403964941) (lf 138546787385411) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936169) (lf 1130504672680280102) (lf 17248936169) (lf 17248936169)) (node (lf 3187075) (lf 1044953873959944260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 116559171977246) (lf 13356032135) (lf 13356032135)) (node (lf 93696104703966975552176150) (lf 116554675683356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 6443089984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756220) (lf 1071971068778758224) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12147925139) (lf 98960341893155) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 112155421147166) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 137998775795720) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 891813885987192840) (lf 3522845) (lf 3522845))) (node (node (lf 10773348927598900822020) (lf 139646432968739) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 1144008871808450604) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742795) (lf 1130534357884059662) (lf 7315742795) (lf 7315742795)) (node (lf 3178833) (lf 1108004265656238102) (lf 3178833) (lf 3178833))) (node (node (lf 3154468903) (lf 138546786844700) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644900102929465358) (lf 963869282075672628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1130538757541249062) (lf 16443662547) (lf 16443662547)) (node (lf 107214061027363) (lf 1153055658313941062) (lf 107214061027363) (lf 107214061027363))))) (node (node (node (node (lf 1335429) (lf 107214597963804) (lf 1335429) (lf 1335429)) (node (lf 20401618990) (lf 954858784151683100) (lf 20401618990) (lf 20401618990)) (node (lf 16309215443) (lf 963869282746941492) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 140749837656120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 24740957888517) (lf 878301994438541356) (lf 24740957888517) (lf 24740957888517)) (node (lf 516157) (lf 819750793317302302) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1144024264971239496) (lf 2056413) (lf 2056413)) (node (lf 17249067261) (lf 17181925592) (lf 17249067261) (lf 17249067261))) (node (node (lf 12282159239) (lf 1144013269854871604) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 1144052852273938462) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 134150821412872) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 135254426697736) (lf 3391789) (lf 3391789))) (node (node (lf 15503515783) (lf 1135019267223158860) (lf 15503515783) (lf 15503515783)) (node (lf 7181295691) (lf 7896026214343152943150) (lf 7181295691) (lf 7181295691)) (node (lf 16980484269) (lf 738675561106538518) (lf 16980484269) (lf 16980484269)) (node (lf 3375457) (lf 7305793449980110340134) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 13087014940) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 918834384642424860) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 9298059833138968330294) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323383) (lf 1107993270875504708) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43433863667727) (lf 107213927219244) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564827) (lf 963869282075574302) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1135019264605683788) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1108015258960576620) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 100062001127478) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 9297969755648862617644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 891797947766325260) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 8781478918390379118604) (lf 3424567) (lf 3424567))) (node (node (lf 3154468875) (lf 1135023662652096579) (lf 3154468875) (lf 3154468875)) (node (lf 12249124497688531386380) (lf 9298059828740921819182) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503584176538181550126) (lf 891802896575283236) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3244397) (lf 1153055657374416952) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 107214463729694) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 963880277192015900) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 963880277192015936) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105719864) (lf 1130537660177088582) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3422740499) (lf 963877534318641198) (lf 3422740499) (lf 3422740499)) (node (lf 4094009373) (lf 116553870213150) (lf 4094009373) (lf 4094009373)) (node (lf 23623114832) (lf 10402881544) (lf 23623114832) (lf 23623114832)) (node (lf 3195157) (lf 882782497342062600) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 117653516058659) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 7527172396562072010796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 738675560569667598) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 9076861011850404134926) (lf 3162439) (lf 3162439))) (node (node (lf 7315234829) (lf 1144052856904466556) (lf 7315234829) (lf 7315234829)) (node (lf 61028331806791) (lf 819754092523339828) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906709713) (lf 1130512369261789222) (lf 15906709713) (lf 15906709713)) (node (lf 3416479) (lf 1153055658179723332) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989884648439812) (lf 117660831105054) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968320663) (lf 138546787385372) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 116554675683392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131228) (lf 1107999867945271376) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14295408773) (lf 900818886352863267) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 1135019264605519902) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 101165472088072) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 118760409694216) (lf 3473695) (lf 3473695))) (node (node (lf 12148056197) (lf 918844280247222307) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125765) (lf 1135001672419639340) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 140754333843470) (lf 15906726091) (lf 15906726091)) (node (lf 3277139) (lf 7674593222366639472676) (lf 3277139) (lf 3277139))) (node (node (lf 7449600047) (lf 819749693805658140) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 7527172400960118521908) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 1130511270958104632) (lf 8389566579) (lf 8389566579)) (node (lf 13086867491) (lf 9076861048134287851600) (lf 13086867491) (lf 13086867491)))))) (node (node (node (node (node (lf 155653) (lf 13086474268) (lf 9076861061328427384936) (lf 155653)) (node (lf 131404458746023) (lf 954857684640038940) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 7896125296833490157620) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 138003206307896) (lf 7852433461) (lf 7852433461))) (node (node (lf 1006739467) (lf 138546787147806) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 819749693805658142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 1144031961552699456) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 138004280311912) (lf 2089087) (lf 2089087))) (node (node (lf 30238650327059) (lf 954862087988478004) (lf 30238650327059) (lf 30238650327059)) (node (lf 1441187619047702584) (lf 138546787237918) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 138001997414408) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 936857579513495560) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 963880284506996808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013061) (lf 7527082325669036064814) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792233005) (lf 1130511268542185492) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490133) (lf 1153030367264423972) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 109964249595932) (lf 1204363) (lf 1204363)) (node (lf 12282405043) (lf 819754091852234780) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 900819985864589366) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 936856485035114564) (lf 2023543) (lf 2023543))) (node (node (lf 13758472331) (lf 900827139401121836) (lf 13758472331) (lf 13758472331)) (node (lf 516123) (lf 954858784151683102) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 9371909869724328706120) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 1099005862830047336) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 107214598045750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 7527055302971760164908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 17181138952) (lf 16443580645) (lf 16443580645)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 12416508069) (lf 6443089955) (lf 12416508069) (lf 12416508069)) (node (lf 15772246155) (lf 918829986595995694) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 891797948437413910) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3514795) (lf 9076861025044543668262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 139646432993308) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573477) (lf 1135007169977434140) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 1135007169977630774) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280234678) (lf 936857582399258694) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11745222795) (lf 1144008871808172067) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 900819985864507422) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 1144031961552699470) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 1130537662861443182) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 1144014369366499382) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 819749696624312364) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 138003205947404) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 1153002877996924942) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 117660831187030) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 95663954706478) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 1044925283906158628) (lf 17114718383) (lf 17114718383)) (node (lf 3342703) (lf 8781541999571487998020) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4764917767) (lf 10939269150) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508519) (lf 112156629106716) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 954875276826345536) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007723) (lf 140754334302278) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 918844280247222302) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 130852286586990) (lf 827427) (lf 827427)) (node (lf 3211543) (lf 140747017928712) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 10939531328) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 7822338316140471222316) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 936833944174329870) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162443) (lf 8707800032884510294036) (lf 3162443) (lf 3162443))) (node (node (lf 846771849111306380) (lf 4295213084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43435743043599) (lf 819754094670823476) (lf 43435743043599) (lf 43435743043599)) (node (lf 130857723298000) (lf 1044926383417786406) (lf 130857723298000) (lf 130857723298000)) (node (lf 3359103) (lf 1153035867104346182) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 95662008287260) (lf 1153056760375722092) (lf 155659)) (node (lf 1071952929991475342) (lf 1144008871808172060) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718215763) (lf 954862082686828596) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576181) (lf 1130533261190987832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 139651063988254) (lf 9597722763) (lf 9597722763)) (node (lf 3825655861) (lf 94563234840606) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 918844280381472840) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 138004682965102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47830836371463) (lf 98966986031156) (lf 47830836371463) (lf 47830836371463)) (node (lf 614467) (lf 1135023662652096542) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 16846094344) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1071965570347876360) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794593103878) (lf 1144024269602144328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8560262142083443769540) (lf 810743596881182766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 1130531059751780372) (lf 15906726061) (lf 15906726061)) (node (lf 3539287) (lf 8781587017975575740452) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 116559171977244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 98961281417244) (lf 16308953267) (lf 16308953267)) (node (lf 1531287650685304852) (lf 963870381587300406) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986667575) (lf 1044942876092203076) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552835717) (lf 94568939372588) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564861) (lf 1144009971319816222) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 963882476215320652) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 140753058881640) (lf 3318163) (lf 3318163))) (node (node (lf 1777815) (lf 954863187500105782) (lf 1777815) (lf 1777815)) (node (lf 112713432342661) (lf 6715425585324827770924) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 698139315498287116) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 972867688861040652) (lf 3375413) (lf 3375413))) (node (node (lf 12349391012) (lf 139651063988302) (lf 12349391012) (lf 12349391012)) (node (lf 59928551710733) (lf 95663954591790) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291535) (lf 1062934734277804054) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309923) (lf 1153029269094957112) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221666949) (lf 107213926793246) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 5235015708) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 9298122883533751631926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913385) (lf 1044943975603830854) (lf 7986913385) (lf 7986913385))) (node (node (lf 14026924173) (lf 95661806960675) (lf 14026924173) (lf 14026924173)) (node (lf 4362575925) (lf 963870381587218462) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 963886874932985940) (lf 6375989279) (lf 6375989279)) (node (lf 3195149) (lf 1108019659154571380) (lf 3195149) (lf 3195149))) (node (node (lf 1279055281468424204) (lf 112161125400640) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 127008023060679) (lf 918828887084367916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1071941932861472780) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 7231952417295469838350) (lf 3506497) (lf 3506497))) (node (node (lf 3020251173) (lf 1144031961552699459) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 9371900848231422787630) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960233) (lf 1107975678689460260) (lf 16040960233) (lf 16040960233)) (node (lf 3424633) (lf 8707800059272789360708) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355835527) (lf 112163272884254) (lf 13355835527) (lf 13355835527)) (node (lf 93694038668630720082395158) (lf 6443089948) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 1144026463994478656) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 1062963871671484496) (lf 2056427) (lf 2056427))) (node (node (lf 46731190509573) (lf 819754099167117364) (lf 46731190509573) (lf 46731190509573)) (node (lf 8523358271) (lf 109957605818398) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 137998238859272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 936838887815544840) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 138549404860480) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 963864884029276204) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 1130531059349127182) (lf 15638241481) (lf 15638241481)) (node (lf 3539277) (lf 1153055654958497812) (lf 3539277) (lf 3539277))) (node (node (lf 8707709974640019669132) (lf 116553869934620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 918833285130879028) (lf 61028197523471) (lf 61028197523471)) (node (lf 1990771) (lf 1098969578946330662) (lf 1990771) (lf 1990771)) (node (lf 3473791) (lf 9076861042636729712710) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1106053) (lf 107214463729692) (lf 1106053) (lf 1106053)) (node (lf 4362461229) (lf 900815587817930780) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 1144013269854961716) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 1130537659237564472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155085) (lf 810742501865848876) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 1135001672419213342) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 954873077803106376) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 138005219836022) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044238822162438) (lf 1135006070465912884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1663171) (lf 1144031961552699422) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 138004547862536) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1071971067906097160) (lf 3309863) (lf 3309863))) (node (node (lf 15503581351) (lf 112156629106755) (lf 15503581351) (lf 15503581351)) (node (lf 1044953874766045380) (lf 7379517380278345973806) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15906676941) (lf 1098963531162615828) (lf 15906676941) (lf 15906676941)) (node (lf 3490139) (lf 1062968270321975332) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 117660831105052) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412501) (lf 1135006070465789980) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 900819986267308086) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421687) (lf 1130534361507938372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 43432789794827) (lf 94564442800163) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056381) (lf 918833285130780702) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 954875277631717452) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 1130537662727225452) (lf 3449251) (lf 3449251))) (node (node (lf 14564139157) (lf 963877534855512118) (lf 14564139157) (lf 14564139157)) (node (lf 8412670172896167502018) (lf 810742496161595436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130494775330652172) (lf 15369543845) (lf 15369543845)) (node (lf 3522869) (lf 7674674273965792755724) (lf 3522869) (lf 3522869))) (node (node (lf 15570763940) (lf 116554675683395) (lf 15570763940) (lf 15570763940)) (node (lf 59928551661581) (lf 900815588220796974) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 140754333909014) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3342697) (lf 1153030368606601272) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1006706695) (lf 98959536447518) (lf 1006706695) (lf 1006706695)) (node (lf 9002839869819446395028) (lf 138546787123228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 918844280247222336) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716105818216) (lf 1071965573368102982) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1543675923) (lf 900827139535339566) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 109955995140126) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 1135024762163822678) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211535) (lf 140753998143606) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399830) (lf 116559171977280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 963880284776317062) (lf 94564442964012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 140747891376140) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 7674728318260832927758) (lf 3227973) (lf 3227973))) (node (node (lf 3020201997) (lf 138551552344160) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 1135002771931267118) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927441) (lf 882796796832153638) (lf 16040927441) (lf 16040927441)) (node (lf 3219847) (lf 140751985475652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995751956615) (lf 116561319460894) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93696104730989123407757334) (lf 117654187327516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 138546787237952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 1130534362313244752) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14295408787) (lf 98966985769012) (lf 14295408787) (lf 14295408787)) (node (lf 4228243487) (lf 954875276826345502) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 90170355646472) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 140749836845064) (lf 3359007) (lf 3359007))) (node (node (lf 12148121765) (lf 139648916504640) (lf 12148121765) (lf 12148121765)) (node (lf 12101424440460528091144) (lf 954857685445673004) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315742763) (lf 1098963530759962638) (lf 7315742763) (lf 7315742763)) (node (lf 3244369) (lf 1153049058022850582) (lf 3244369) (lf 3244369))) (node (node (lf 7449468971) (lf 139646432690204) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644899552838074382) (lf 98962489475124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 140748629696550) (lf 16577880275) (lf 16577880275)) (node (lf 98966985793588) (lf 1044953874765250640) (lf 98966985793588) (lf 98966985793588))))) (node (node (node (node (lf 1597573) (lf 4295254044) (lf 1597573) (lf 1597573)) (node (lf 20401618988) (lf 963865983540641820) (lf 20401618988) (lf 20401618988)) (node (lf 14430134419) (lf 9298122882434240004148) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 140749837393976) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 42333143932933) (lf 94562295316515) (lf 42333143932933) (lf 42333143932933)) (node (lf 499763) (lf 95661806960670) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 954873078608461896) (lf 1810587) (lf 1810587)) (node (lf 17249059068) (lf 1062977065811017832) (lf 17249059068) (lf 17249059068))) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 42336097181701) (lf 6641611587432091074604) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 134148673929224) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 17181638664) (lf 3457327) (lf 3457327))) (node (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302214667) (lf 819750796135940142) (lf 5302214667) (lf 5302214667)) (node (lf 15906480301) (lf 747682760361295894) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 7674728331454972461094) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 138549404860444) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 100060793061404) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 9371846809433940754486) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 1130538759554515012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961448981879698046982) (lf 1135001672419213347) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056383) (lf 98962489376798) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1144026463994642508) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 1130538762238869612) (lf 3383707) (lf 3383707))) (node (node (lf 237595) (lf 107214598307894) (lf 237595) (lf 237595)) (node (lf 8412670172895966150788) (lf 9371756731943835041836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1130512367516958732) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 7305793435686459179020) (lf 3359035) (lf 3359035))) (node (node (lf 90068884478223274941366282) (lf 1144030862041055299) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124496039062568972) (lf 9371846805035894243374) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718443) (lf 1130512369127571492) (lf 17114718443) (lf 17114718443)) (node (lf 3309933) (lf 7674737355146901635140) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1543626759) (lf 100066497314846) (lf 1543626759) (lf 1543626759)) (node (lf 31339772796951) (lf 109957605818396) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856248672278) (lf 109957605818432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206715971502136) (lf 1107994370387132486) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5570224147) (lf 95663954444323) (lf 5570224147) (lf 5570224147)) (node (lf 8389107757) (lf 117653516058654) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 85221547401228) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 891789696731021320) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 117658683621440) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 900814488709169196) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 747682759824424974) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 1153052356020912142) (lf 3227975) (lf 3227975))) (node (node (lf 59926403915789) (lf 94560953024540) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 7379517383576880857140) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248919761) (lf 936839992360697894) (lf 17248919761) (lf 17248919761)) (node (lf 3441021) (lf 972891882009526342) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1188989884648439812) (lf 10939531294) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7010591510958326464662) (lf 139646433230876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1135023662652096576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 1130538760359821392) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14295670933) (lf 900827139937992756) (lf 14295670933) (lf 14295670933)) (node (lf 17114325175) (lf 1144026463994478622) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 138001057775624) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1044942872669356040) (lf 3490079) (lf 3490079))) (node (node (lf 15369412773) (lf 918844288233209928) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147973) (lf 1144008871808598060) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 738675560972320788) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 7674674287159932289060) (lf 3342675) (lf 3342675))) (node (node (lf 7449468943) (lf 94562295316508) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 900818886755680308) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679221) (lf 891813891691561016) (lf 7852679221) (lf 7852679221)) (node (lf 116561319460899) (lf 1108013066178445416) (lf 116561319460899) (lf 116561319460899)))))) (node (node (node (node (node (lf 548869) (lf 94568939094044) (lf 1153056760107286632) (lf 548869)) (node (lf 131403384938639) (lf 963864884028997660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712333) (lf 918833286473154612) (lf 1712333) (lf 1712333)) (node (lf 68727329300565) (lf 1044936279022436408) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5033271307) (lf 138551552344094) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 94562295316510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647496) (lf 138546787385408) (lf 119311374647496) (lf 119311374647496)) (node (lf 14093884496544902529086) (lf 129756868862060) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47830836371475) (lf 954862082686738484) (lf 47830836371475) (lf 47830836371475)) (node (lf 1597507) (lf 139646433083422) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 114359611817992) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 118760543928328) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 109964249792584) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 810743595673223214) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 891797948303196180) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539285) (lf 972891879727824932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 112163272884252) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 98960341893148) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 918834384642506806) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 1130517868833275972) (lf 8523800691) (lf 8523800691))) (node (node (lf 11610988677) (lf 918828887084204067) (lf 11610988677) (lf 11610988677)) (node (lf 1007679) (lf 963865983540641822) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1135017065582428232) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 1130537662458789992) (lf 3227907) (lf 3227907))) (node (node (lf 1237141) (lf 900827140072210486) (lf 1237141) (lf 1237141)) (node (lf 97926681115941660810297348) (lf 7895990184446622285868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 17180876808) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 7305577262904345001996) (lf 3195187) (lf 3195187))) (node (node (lf 15637733541) (lf 6443089987) (lf 15637733541) (lf 15637733541)) (node (lf 1053954476615417994) (lf 95662746632238) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 936833944711200790) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 1153052357631524902) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 139651063988252) (lf 11074117765) (lf 11074117765)) (node (lf 101716973625493) (lf 1144014369366392860) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 954863183003811894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 1130517868967493702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 1144021519279570988) (lf 11745222791) (lf 11745222791)) (node (lf 2056363) (lf 918834384642424862) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 138546787385422) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1108016360619688046) (lf 3293449) (lf 3293449))) (node (node (lf 10478020865789331144716) (lf 1144021519950659638) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98530627489893313900199942) (lf 9297978762848117375020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 1044920335097200652) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 1153003977508569102) (lf 3375425) (lf 3375425))) (node (node (lf 15772016811) (lf 1135024764781297750) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1135002771931119662) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 1062939682415673380) (lf 140203773485231) (lf 140203773485231)) (node (lf 3482023) (lf 1153030369411907652) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 4496818206) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508503) (lf 1135019264605519900) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 963882476215304256) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 118761215713360) (lf 2072827) (lf 2072827))) (node (node (lf 29139004465171) (lf 1135014320159031342) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592311) (lf 109956397858846) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 85221546491912) (lf 876647) (lf 876647)) (node (lf 3277079) (lf 891795194289242120) (lf 3277079) (lf 3277079))) (node (node (lf 1368227) (lf 6442999872) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 918828888426643500) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 1130517865209397262) (lf 15638257865) (lf 15638257865)) (node (lf 3391821) (lf 1098997066267262996) (lf 3391821) (lf 3391821))) (node (node (lf 1062952877763674276) (lf 109955994861596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556239) (lf 9297978767246163886132) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753462198480) (lf 1062940781927301158) (lf 140753462198480) (lf 140753462198480)) (node (lf 3383707) (lf 1044953874094161990) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 107214061027356) (lf 286731) (lf 286731)) (node (lf 1071961176664260750) (lf 810743593928343580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933395) (lf 963869282075787316) (lf 5704933395) (lf 5704933395)) (node (lf 134706483601589) (lf 1071957876786708536) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13624254603) (lf 783720904101576748) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 954857684640038942) (lf 4362543159) (lf 4362543159)) (node (lf 1007699) (lf 7822338331533634011208) (lf 1007699) (lf 1007699)) (node (lf 141304358953199) (lf 134154915373172) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832447049751) (lf 98962489499700) (lf 47832447049751) (lf 47832447049751)) (node (lf 680003) (lf 1144030862041055262) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 127553751547912) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 140750776483848) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192639614982) (lf 112163272900684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972891882211819716) (lf 9297969756748374245422) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 139104127639757) (lf 1062934734143586324) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359067) (lf 9002947946860493013028) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 116561319460892) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 954862082686615580) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 100062001102902) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826975260759) (lf 1130531062973005892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 918828891447050372) (lf 107213927071788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548467) (lf 819754091852234782) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 112156629123148) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 140754334580840) (lf 3326211) (lf 3326211))) (node (node (lf 14564139159) (lf 954863182198366262) (lf 14564139159) (lf 14564139159)) (node (lf 117111478853765) (lf 810742495222071340) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 698140415009931276) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 6789149493632830849036) (lf 3391797) (lf 3391797))) (node (node (lf 15570616484) (lf 963886874261880899) (lf 15570616484) (lf 15570616484)) (node (lf 59928820162629) (lf 1135002771931004974) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 1071941933532561430) (lf 69826438291503) (lf 69826438291503)) (node (lf 3178857) (lf 7674737348549831868472) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 95660598911006) (lf 13221798021) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 116553870213148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1135007169977778230) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 1130531063107223622) (lf 7986913337) (lf 7986913337))) (node (node (lf 1712271) (lf 95668450885678) (lf 1712271) (lf 1712271)) (node (lf 4362575917) (lf 100062001020958) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 1135023662652194900) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 1130538762775740532) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 112163272884288) (lf 34636696838159) (lf 34636696838159)) (node (lf 118210990497927) (lf 94563235004460) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1098963530625744908) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 7305739393590442262542) (lf 3522881) (lf 3522881))) (node (node (lf 3020251149) (lf 1144031966183538774) (lf 3020251149) (lf 3020251149)) (node (lf 8707800064226900869260) (lf 963865984212058158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936173) (lf 140748495478820) (lf 17248936173) (lf 17248936173)) (node (lf 3449251) (lf 8781587035567761784900) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 5235040286) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 138546787237916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 116553870327872) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 1130533262801600592) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 819754092724666420) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 1135017065582231582) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 85222083428360) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 891803990382395400) (lf 3473693) (lf 3473693))) (node (node (lf 10773132750418740527108) (lf 138546787147840) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 94564443078700) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908937) (lf 1062934733740933134) (lf 1908937) (lf 1908937)) (node (lf 3359055) (lf 7674584207470803320854) (lf 3359055) (lf 3359055))) (node (node (lf 1062952877763625100) (lf 117653515780124) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 98961281515572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896979) (lf 1130537658029604902) (lf 7986896979) (lf 7986896979)) (node (lf 3506559) (lf 1153051260267364422) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 100066497314844) (lf 1138821) (lf 1138821)) (node (lf 20401471532) (lf 918829986595848220) (lf 20401471532) (lf 20401471532)) (node (lf 16309199059) (lf 7896161325630509187124) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 1107986673805738040) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 24740957888523) (lf 810742495423397932) (lf 24740957888523) (lf 24740957888523)) (node (lf 1515703) (lf 1144008871808172062) (lf 1515703) (lf 1515703)) (node (lf 1810643) (lf 109957605867592) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 17181638811) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 138546787385374) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 130852286480392) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 140751447654408) (lf 3326247) (lf 3326247))) (node (node (lf 12282290311) (lf 112163273048140) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 7527091332868290822190) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1107970730417373204) (lf 15906676909) (lf 15906676909)) (node (lf 3539291) (lf 9076861023945032040484) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 10939531292) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 1144013269854748700) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 7896107283534492270646) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 1098986071620747332) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603750407) (lf 94568939520044) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564851) (lf 98961281417246) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 9371900864724097204300) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 1108015258624950299) (lf 3482023) (lf 3482023))) (node (node (lf 1777849) (lf 100062001020963) (lf 1777849) (lf 1777849)) (node (lf 7822338331541218279556) (lf 7822230229749414133804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 828747552983023628) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 972878683977482252) (lf 3359031) (lf 3359031))) (node (node (lf 1400875) (lf 116561319559252) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 7822320302841473335342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503516619794991923246) (lf 747687708499165220) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178861) (lf 9076861034940148318264) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1543577607) (lf 98966985670686) (lf 1543577607) (lf 1543577607)) (node (lf 9002857884217955877012) (lf 139646432968732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 109956397858880) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 1130534361642156102) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3422724115) (lf 918841538044854318) (lf 3422724115) (lf 3422724115)) (node (lf 4094074909) (lf 112155286831134) (lf 4094074909) (lf 4094074909)) (node (lf 23623114846) (lf 1144031961552781398) (lf 23623114846) (lf 23623114846)) (node (lf 3244303) (lf 140754334695542) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399822) (lf 116553870237760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035937878814244998) (lf 1135001672419377196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 698139315632504846) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 1153030365788028942) (lf 3293509) (lf 3293509))) (node (node (lf 7315234853) (lf 139646433230915) (lf 7315234853) (lf 7315234853)) (node (lf 44535523139655) (lf 1144009971320225838) (lf 44535523139655) (lf 44535523139655)) (node (lf 17248936145) (lf 1130511269750145062) (lf 17248936145) (lf 17248936145)) (node (lf 3375485) (lf 9076861041537218084932) (lf 3375485) (lf 3375485)))) (node (node (node (lf 145136138895364) (lf 117658683621406) (lf 145136138895364) (lf 145136138895364)) (node (lf 101717107859607) (lf 1135024762163740700) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 139646433083456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719085) (lf 1098992668690514000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136283283) (lf 98960543318068) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 963882476215304222) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 91269867290632) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 891820483057057800) (lf 3408159) (lf 3408159))) (node (node (lf 11611185285) (lf 139646432993344) (lf 11611185285) (lf 11611185285)) (node (lf 12101532530700077006856) (lf 963864884700430380) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449960491) (lf 1107970730014720014) (lf 7449960491) (lf 7449960491)) (node (lf 3162451) (lf 9076861016248450646038) (lf 3162451) (lf 3162451))) (node (node (lf 3154436111) (lf 783720896249823260) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 1135006070465888308) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 140754334040102) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13086752803) (lf 1062968273274765392) (lf 13086752803) (lf 13086752803))))) (node (node (node (node (lf 1138823) (lf 10939269148) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 95663954444316) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1135006070466150452) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 140754334187576) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 42334217805837) (lf 94568939257900) (lf 42334217805837) (lf 42334217805837)) (node (lf 499739) (lf 900815587817930782) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 9298113886230101524552) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1130533264412213352) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 100059853537315) (lf 14429905047) (lf 14429905047)) (node (lf 55531042086981) (lf 6715398563727063498796) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 138005084798984) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 1108015258624950280) (lf 3178801) (lf 3178801))) (node (node (lf 127005875364007) (lf 1135019269370642508) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 9297978763947629002798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127590605) (lf 1130504671606538262) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440993) (lf 7674737338654227218470) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 138546787147804) (lf 2483200005) (lf 2483200005)) (node (lf 93089501971846011145191444) (lf 954863182198259740) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206549) (lf 918834385984782390) (lf 134705007206549) (lf 134705007206549)) (node (lf 135805189939383) (lf 140750642962500) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961593105863866925062) (lf 1135001675037114412) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466539) (lf 1135006070465789982) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 116554675683406) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 140753327317100) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 1135007169977434147) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 819749694476828716) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 936833944040112140) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 7674728317161321299980) (lf 3391803) (lf 3391803))) (node (node (lf 11745468587) (lf 1144030866671910996) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 7896125293534955274286) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 936838887815544859) (lf 16040943791) (lf 16040943791)) (node (lf 3162479) (lf 972886384317087812) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 100060054863902) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508531) (lf 1144024264971190300) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104419007622332438) (lf 1135017065582231616) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1024123) (lf 1130538759688732742) (lf 1024123) (lf 1024123))) (node (node (lf 12013707411) (lf 95663954616366) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 6442975262) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 90170356359204) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 828740400519954440) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 117653516083264) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 7822320301741961707564) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 828747553117241358) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 7674584206371291693076) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238057828838834188) (lf 95660598870044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61029271347279) (lf 7527091336166825705524) (lf 61029271347279) (lf 61029271347279)) (node (lf 17248886993) (lf 1130517866820010022) (lf 17248886993) (lf 17248886993)) (node (lf 3473789) (lf 8560226107782356140102) (lf 3473789) (lf 3473789)))) (node (node (node (lf 145140366778374) (lf 6442999838) (lf 145140366778374) (lf 145140366778374)) (node (lf 9076653869361651925158) (lf 1144052852273938460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1144030862041055296) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345000124) (lf 140751448268880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117110136283269) (lf 918833285130780707) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325167) (lf 116553870327838) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 107762541953032) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 1062957271447273480) (lf 3522847) (lf 3522847))) (node (node (lf 15369281669) (lf 109962102161480) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013063) (lf 6715425586424339398702) (lf 119311039013063) (lf 119311039013063)) (node (lf 9224444023324234301610) (lf 747682760227078164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375445) (lf 8707691955289546227748) (lf 3375445) (lf 3375445))) (node (node (lf 61026049810471) (lf 900814488306286620) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 900818887963639860) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566565) (lf 1130512370469748792) (lf 8389566565) (lf 8389566565)) (node (lf 13087014947) (lf 140753059381352) (lf 13087014947) (lf 13087014947)))))))
set_option maxRecDepth 524288 in
private def p36471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4c8b085fd1f1e19542f887cb0c821f9c342868f0dea1cf47c683ed0b6a07d40fd917906060aac0ab80db022117f614485f90bfa04cc7af825501aa45b407888fb084e0e247c045fd8c0a08ec2fe83271ebe13b47c091750ffa149c8b4c04d22d145ce30f8421086a45ca8bcc5d31f1a0fb410e8f4903b603240468f2aa2c315c48b0517782be152c0c7516380b645ac03d86c70f321c5436487450f8a1d8436087d50d460c2c0968f6f22863e448b18f7b02be152c0c7834b031a04240f881f700263d2404180c8a2eb108421b9173864e3e028b8c54322cd45be3ce84d4a2db04440098083016a03247a451638aa6059c0d181f11f26458c185834b089e1914342868f1f1a15c42da516b805e00dc0198f5f1f0210dc188852722d30e2419d515d82be098c0c7915d0e19459e7c685d31f2545960fb818ca2c7150c8b0c5d31f19457e0f880c8a2bb1f4c35f807ea2b71d7c8aa818ca2b3013409c5157802a008c2988435067545563cc8714a2a714042e55151a1ca1eba24fc1f9031911ee11d80f088f311e424f847aa29f01cc849514d8902452e20a8476a29317c4298850aa0570c44815514784d644da8a2c03500623caa8a1c54708ae0d2a8a0c7b300fa0a163cc86c685070a0c15b8284a1bf057486f513782be44da89fc7110daf1f2436b513d88d20d6289dc15f031a44e6880807ca26f14fc031818ea26b0c4c1a951338f861b9a898c06d06ad09660bd80ff04ab09641578254a25f04fc33084c105f21a2480e8154a25b119c1a9512ba2562fdc16e8b2ea2570b4c16682cf1675188e24d849505fa1a5230ec62309e61872894c6030c0a31f2893c535030944962f8861aa24717c4298861aa2430bec13e47b58e8a1ed20b8c15d007607740b8511f8cd2199c34e46498be2187a322c64509f6192288ec167223715740d151198fe21d0e15587510e851cee3e7873aa22f15543478642a22b190c320827b08e9105e20b85f6a22705a40e0802ca2230d243ad807ea21f016c87b510d84ca063a885c0210a1544262a5834986160d22883c30b00ce0d2a882c2250595440e0b385590a1544063d486be8fb30d9c3ec50ff80f61c0e38190fd8faa1b02391c7c90e4543ee2b2818d21f31ea43d750f38fa61c7a3ecc7d921e601ea3b9d0e50ee543de185834921eb01ec3adc75b21e71f4c35f50f186e20d9468250ef885243b63ee87838f9e1e0a2fac50b0cd617d425847d98616057c386875b031e18b41a546b38fb21acc875c79d09ad43a616883048f9b1f7432c86b58d6a1f32192c3090649439e38090e58fa61d6a871c15d02e119c632f8670a1c30c24289836b0649437e11b8515007e05ca86ec6150cfd436e259832b0799436633484d10c7a1a5286bc13f05ea02ec0ab50d58c22182c28550d385ba161433a50d18f461e943a650cf88ba43363c586f88d0312dc34050cb8cce19fc34085f10a56142a864c04d066d431e05a86c10d4b004c35286a2a18b15f41d3435b80e20d6a861c4d90d16430680d879a86b70c4c238855b06b542fe17f8698a17b14540b8470b86261c2a36fc2fd0d251ab635686dea177119c1ac50b9845a0b2a85bc4b307a142d6112827e8d3319a434c435586260d52859c31102ca013c01650b186fa428a857c7d50db51efe3e987be9ae735cc6b884b0a15b42a43d850ab8a6a013c19c47578f321d5a854c7d50e05429e2f8864686ab11a41bf8354a14b0e04851c551213d1c2e234837f06b1037e06f82ca8d631ac438546e18d621b82049c143012541be83786f4a1430c4c1aa509f86260d5a84ec5572137157c10550938626424a84cc4c3099a2dba847d08f0de9425e2d3820ea12b0fc4813c6b70df51af635e86f48ee3409c3b850938abe0d5a848c1670345423e3f3879a81f703d407d802ca11b06fc107508b896611123b7c4bf07e21af43b7508986260d6a843d07109b14216189855f06b5420e0b3855f0345420620a844aa0ff1d54367c7c90d9d41f63f3876e8dbb1f0c36e47bb8f921eea39ac5f10c311aee35d8734a0f7199c34050798faa1d4a83bc00b000214642c383250f761f243aa50758f361e263f38788a0e71bac3ce46b78d6e1dc238dc7db0e351af635e879b09b141c6811879ca0df1f9c3eb478b8d6a1e2a836c7570f321c22835c4b707a541a639887cf0dd91a4e3348692a0cf1d4c3ea87b0a0cb0bb417b8ba28ce7180c16c8672a0c71cc43e787dc8fcb1f943f3872ca0c306fc105505f89de190a82ec6b90fc1416e04a8581209941662aa8642a0af0be45625055a0361f5a829d023208f0b5c8235051850e0afc109504f82d205ac165504d837e07aa825c66705ca168c34150498cbe19ca823c65f0c0619ca822c2e72059410e8178304a0831d24375c7db0dd540fe0ba82e103c91cbe3ed872ea07b0c5418b84b0a077102c21650398816117281bc0e50bf2111a81ac07106ad40ce1129031837e0b84165414b827a052a817d0230e9140b61108270a05714c419d50298e021ea63e9870c8e9f1aec3a746a18d421ea427650278f8e1fb238ec7c70e39409620a8446a0471f6c3ec50218e8e407e3f386f4a03b1fbc37ec7a50df9406e3f387e4a03302540f5501785c2079a378c7e50fce1d1a35cc6b90de1405609e82d10295404e09f84c305d60552808c3a10795403e2bf82c50961) (ReplayFast.packedGroup 6 0x1dd239fc7d50e7d1c663ea87188d9b1f54366472b8fa61caa1cfc7d3073d1a7e3e9869e89db1eb427644938f2e124a3bcc79309251dde3c784928ecb1e5424947418f22124a209c77d08251cfe3bc84128e571ddc20947298ef6104a1cfc765073d0aae3a082aa8e4f1cfc15542238e56088a38cc72704451aa63948222837b1c640de40138d52004a353c6a700251a7e34f80128d571aac00946af8d5e004a89ec54b00ce0f741a4475380c21d4a898c06722ed44b61899130a24f059489344178cd6105a0b8c51b02e144260339108a18b0c5486246818cce1a0286bc4cd21ad432618890c886ab01c41aa470b80e21c2a071c14101c517de33585f68d2319a434846958cd21a5234bc6690d2d0e9e18a83a6830b05940c2433786220cda19ec311067915fe336857e8cff199c33f467d8cce19f233dc6670cf50d6618983588d07199c341511b85be412219cc31106710cd6188833486a7156c1a950d985fa4362841c073210542ae18890aaa09712dc825510d878a0ce287dc2bf057209fa0f7c41508e507a60f482b103dd421624982ab210a1e52861c557213d42ee29690baa0670bec81950858f4a1d0238bc7450e2d40d634786449edf15547b74f9182be07e487d4f8fa2a215927c5c395213d3e262ad912c8f031f6c3c04f87806e01f27c1c55d04f2429a193c309064d063e0af818e9f030b8c1654f7b82be1d4c100915a9edf1a3c3204f5f80de059c13d911a91f714ac47d449f82be127a7a4c37b213d3cae29f91649ddb01b48444dc18a2614e42b24005800a3e1a125c5f10a62092a3dac073210911c636487b50ac900160028563034704dc0da41138f6a1b22002ceed1f12068c2a8831302260d74002847088df440403b4005800a37041358f911ebe3e1a236c46f08d91c4e03b81db0d8f1b1c10b87990e491c36038913c8dcf15441abc31306ad00160028f8688e340d47b740059b82057c02c80051f2215240c7870d0fa61afc7c4916b00ed0016089835d1f12068c2a88dc100b2057c1a98f6f1e5601b47a481f703161c3438987d30f861afc373800486a70c4c038847106b100160898dc100b23e240d1855106260d7403b8005022a113c1a94f5f9f12068c2a883131ebe044a6e0cf8903461544189811306ba37047bd4f7d8966111a1abc35d06ad3d7e1ae912c9e57068c089835d21463e226e0c07306ad1ee626090c283473bb47c38137034507ee3ea87b883473e0c7c381a300a606b4037806b03f63dba0d1d17503451b4e3e986d28f831f243e047fd83b614641da91788f8b43cc10b473d819207c410b4025804a03220d1c1a31f051b8e38b87450f891b6e29386e28677076c1da80a0834706b47c381a300b63bb20fdcf891efa044c1ae836322d63e0403b83110a4e1b043ea86db03f60cec02480d2834704b40d146e3886e3702362c7e70e7a0aaa23dc6e70f861b120d1cf6f1f12154c0b38f7d02260d74776836322d63e04188852700ee1b0436386bf0faa1e643e986db0e4a1b8c0fd833b1b820124795847b04b6068c0f887fd1f16085a23dcf6f1ebe0354089835d221a04520fdc421086e10d47af8f8f01aa11ea089cf8903f6044c0368f491dda01cc7bd805300fe1b1c3cc871522ca15148b341139f12044c0fd516582be45926dfc5f10c81044e8ba81128ea7150c1f683488227044c0968f8689c702ec88741139f06044c7c380531efa3bb47b784e31ef6154c185916b0712120c24280791f021b0436487d50e8a1d4c3b091431f2204cc7af8dbf1f1e147421383269b7f14942f8861f0c32191c11282e3049d044e0898f828d4701f4880844c89c7152c8ae41139f0e04cc089444d84c645da089c0531ede0c2c776916b00fa1b243a2876122863e4435f87d30dc61b043ea86db0d461d4c7be802100463d7c06a844d01e21084886834b068e044c275854b00263dec05a806b1e9111362a7916b061608bc11d8f8f0a4a17c46df861b0a16162427144498892125c22641fb83f63bb27c5c1db1f154606188833aa2ff02fc36b875ca2fb129c2508472a1e743cc386517b8fa61b8a85dc311009242ea040c15f010145e62b88586a2eb04dc7c3517381aa045289ec55106260e0c89e517189fa13fc016516d861609ac8a1917722ab45543af516980b601f28b1c7530faa43f28b0c3130a4601241be90bb87920ce2236c46d09611956189854f070642ea0fdcf890caa07ea3adc75b00fd19563fe8f8b0a323e0418891610aa219528b0cf8309c73e2c28c8f810a2e3e3c27184dd1f0e016c8b58389086a01ec36487450ec20d2c886c44f090d1eae3ea87ab09d943f6360807884971104125861e9f27057c02c80818a92443203fc07f000202027c6c309006e0c9a0fdcf890ffa07ea6e0c31122d136fe2f8917291f717c433b86188ffb17647c941fb9f1207ec22a8f868f971bac37b46f5838e0b2a32ac37d06ad17f687e87528b6b057c2a4826b031d11562a8830386260e0c1ab41fb9f163e247c1830b00b63e1c8b5807b0d921b1c3a287990ec21c548b1825b22ee3dec0fd8f7d04f209dc7c891431edd07ee7c4917100b63e248b5807b0d921d143b0830b025a3dbc8a186c70f321c548b1825b22ee3dec35f87d30dc61c943e286c10faa1b6c35187530f56443c1a5844f08aa3e447c4855304b60c2c6e08dbf0322)) (q (ReplayFast.packedGroup 6 0x3fb4804800d200a14e435f82850f7e1ecc85e85651fae137c286919321620f847fd51a38402434a8b6c5b91fda003478f8035006e3e5c7eb8535216217927a4cf49200142c61bc849ea05715947c7c7b31d770a1403f45b9a012003480285391e3e0cfc02d8ebb0692443c3ae802f006a00dc01987751f2e3f5c7b585b90a6a3fec273840122da14441d48393201610e419e4ebb87da0f6c7ad80cd1ff53ade289871ba28215922ddc513018116e678f8035006e3e5c7eb8535093e0e1480044e78a720f6c7c743e98a4e0e1c24f400da0123c7c0068fed00b60fa48d383631e8640047eb80310db63dac2dc86c10d7e42a43d483011f4a069c7cb81d502de08dc27345b99e3e3d0c018807687d340240068fed0a863c7c02d83e91fae149c2dc8fa503f21c5c0c68ffb0e2a0e1c142849f00f600c47a145b987d23f5c804800d1fda150c78f805b034e3e5c2dc803523a23fea2dcc527070e127c7a18f1f1f2e00d403d86c1215207548de816f0a3e06a48058fb7046e3dac270c04d2055127e02487a287d340240068fed0a863c7c02d8eb71d7600dc887807b07c60fa41ed86c10d7e41e485487a921ca0c041a58fa5034e3e5c29091bd01830c9c192840b07761da43bc400d9e3e003402b8f770e1a4002006d0091e3e03047b5803300ee1afc3d483011f4a1b04854800d09c23f5c24f85212376139e0d48fb689c301b485840c1801a471c7fd806d1e3e1384060803721623f5a270cf1f06da468c80040c1a01200348e38ffb00da3c7c03d86c10d7e41e43d483011f4a13840608f4289c3428c1be8fd7221a127e0d38f968703149c8e243018a8a127a060c0cb001b402478f8f5b001a3edc06087a9011206a47d24231822a113c84440c1801a3edc0608f1f00aa077e35f807681833c7c01a81ab1f2d003678f800d006e00cc7eb8f6b0db64002006d1c91e863c7c804805523be1afc87280c1001a3fb2060d1a70ea502262a28796801f08e48e9400da0123aec75b81fd1e3e472402a91df0d821afc3df86c30e460e0436980c1017e003c00680892152085c10d84e7059e0c0426786890fd21fbc38d87270dfa077c118815502e60974270871889cf16e427385ba870340241f091dd07023fea8e4cf1f201207f402a8031010a477c35f86d3017e0f841f691dd23923fea8efc0771e3d477678f805520120fb47f690a300e601dc7d286bf0a8a1ea43cb51db850a01da8ecc0712145475e1d491d58a420c928e3c551238d474e28f8172a21b148488651d187b6443a8e7c0fd04a547361d0857ea397089414051c987023fb2383c70701e1469e78f91a706c601247eb51c7870244b28e2c37d0671470e2a190f780b600c41ed90f6a34f3c7c1ae836706c6469a87ac05521ea1d4a8e0c3650ac946fe36580a09f1f3e3c1a451bd8076075487151bb808208dc0b951b980c6098c0c751b7844a0bec14051b5892a11da8d9c2e1209946c605583cea35f03f481251ad8232038a8d5d0a90f6215928d4c7590d6205ca8d3cffb1fae149c3d151a5857207aa8d1c6db1fad1c1e36e8706a1f314fc87c43d586ba0dec85e8fd6879f0f3c24c83d48e2f152c03381f907b61c5a8d0c59d0bc945b629e836506921d7487287750f5e45b28cfc2070ab24242833d067201d044606a8110a33b1e6c26b519b8de605328ccc4d70e821e728bfc0610ea607f48bf5197844a093a8cac22d082d030e0e3850a8183030c00480c08ee71dcc1a4519383fa16da83fc519010a00f40ed80a120fe0c928c8c3af21c1463e17e82caa31b155c84450f9a1f23caa7b7c5f11edd462e2bc87948ee71dcc200518981ee038a807c03d201d461e28e8326a30b063c8aa834aa30710dc8c0516d880215941d4916ca2ef144c3e346d78dae02fa8bac527067145b62868338a2d7153c6df516789ba0c9236bc6d70d4d456e2229151894e0f328a4c0850d4940ae220902aa2870e8c0494dbd9b7636f4258513fa266004a828c2fb20a1445615f8286a21b0ec41925067a0ce42f287cd0f92179442685e851300821ec483c8326a1bb14f41a44f2b80be3caa869c53f031942f62898564a08b155c1ac4233839e08cc393500f876243827c8c54b03ee1c5e38b91089ef714b419c47e7817e44fc0c647db80c244f42a581f70e2f1d8438b818c8fb31b7400947d58abe0d623e9c0b30d4915262a487d88f9f157488a47c980b244ea3e3c53f1f211f0e28785648f5b150c7bd47a58cda403a3d1c31122191e6602a8f2a8f2f01648b24795862245223c9c06722d91e461859142889b019c226478f82ba42f23c2c65f21a51df633390dc82a304fc0a84157827e055a0b7c15d02dd05ce0ae8172829b04f40a64147827a051a0a4c13d02910c8e184832286530c241944751851641120acc13f02b1055609f815482a704fc0a9418b82be062a1a5c30b069506360af818c8d0f1984343468d8cc21a32344c6610d1119ce32f8672868f0c2c1a346758cbe19d2345c6610d151bfe3a886fe8de71d4437947658f4a1d923bdc7a50f451dae3d287848e8b1e943b546af8e8a1aba364c7450d911aae3cc86aa8ebf1e643af46d18f321b423b4c7c70ed11d8e3e387628e631f3c39847418fb61d02393c7db0e4d1d9e3ed87668eef1f9c3bb47378fce1cda394c7c30e511aa63e186a8837b1f240de47758f92) (q (ReplayFast.packedGroup 6 0x8fe0e6823ea4831f3488d523f8176056284bc0b1212d48f680d8fa49f2f13047cb46718b0a19c291dc2a9039a090291cc60920c548de1cc83baa46b1e0c2165233833a4482918c5970b1a142a917c2ed23ff131c8ff522d8bf2446a915c2ed0d11484e3019212a4530b643049048a44f05d4113824ea443029c9105225837e0bfc107522382ea093a910c0a30059487e0ba81aca43b0894129521b89420f4290cc783072e10a418c83cc8ecb1d943f0478784861aee35d8786a42f18940818282a42b133c7d24745894e0f421dbc745076d484e1109062a423061c137506385b2418c824415985e21324087862d02b209c4907c73b0df148362e282ff041601ac107520ba0361a2a904c16d2345481e20c80e2a40b031c10452038de61e1a900d023209147fe3148688a3fb133405d8158a3f70b7c8fcc5810ce947de0ba8250a3eb105423a51f38bf2094a8f8c06b005947be2cd907aa3db1dec26951eb8b3a409e05581ea87e7409c1f951e985f21a2480e8156a3cf02542c081eaa3cb16cc3455095899a043c1a0909502b1418e8318242a3c71fa481186728ee31a2c3b883f2a3c3122421451df857e079a8e9c31921560ee48d1c09503d143de04a8146a00b1804824500189963e927fdc60122353fb682a90489faf0d042304fb78c621a227d2c2f31f2f18ac3444f8185aa027c7bbc0ef028d3dae1dd87690ddd1d163a287e08fbf1f7c3b483ba9e8701347bd4f1f8872187233cc1030c4a0a02272c1910411113629091bc878b015403b4111a3a246ea006cfb70019023e2a5818c8107187c30c82251f0100360068f1f0106014c02b805900b63ddc7d28fed0ab243da041c0831fda0034047806d0aae468c8d34083a3a63e5c78f833f010600bc01b803300623f5c7b58f430a6a0444226918108c604d41e28392889b10dc8004111a3a63e5c04781b300d6023429a831102ca00b407980f5030a02ac23140839e3e40141b4808f001a477c36086bf050a1ea43d991e1200204448698fa500d6081c29e830b011e04cc7b580d50192020c06786a51ff613948e041119e3e40141b491df0d7e478480087a9011e0034088825b1d7a3e9422686789d7b01ac8cf41119e3e40141b491df0d7e439429e91e120021ea41a5834922f61b04185808f001a169c8988fa500d6478c0888ebca3c707c405890d7020e0bd406486fb01061c743528161040547868f08f76804b01a40128124a3c304b480051df80fa3c7a8eec03521fe12e28e9cf1f23a63fb402d85b92009474e04791d301963d0a8e9d005001a155c047806d06ae3c7c01a816d097206d40d78709233e0a1413b807b00ae3dda8e8cebb0e11472629f85150ac9469e03690c2a34742242419000a30f109c8c35185889e096c8c247798a2201f414287b323810e7602c815f006e1a941ce83f30d6e1de28c1c535070a127a047d0010266023a862c6bf0f521e62806c6c900fd1f4e35f917b0f521b040af91b904c60354274818b0fa60442805c23702dd023e7b58fb7011e40121dfc535077d3d6e2349088811f023c7d28f1f00663d6c02a846f1e553ede8d1800c9e93147c11e80770e0605ca75ec1331ed50cde02483368ee70dec8c14679826e3eda047cf1f1eb601548d3808f0cf23fb42dc8f97034a3edc8008f1f00aa16e47cb804f0a6a14f41b48ebd07523d248c083851ff60f743b94f49886a194c8054ebd9e3e42ac2318385086e3fec7b583dd0066443a33cc08f001a15640398f48897314548de44638a6a013c19e408f801a3c7c7eb836f006e144c03d86c1050a41e485487b3064e0c9485e83a90a7a3fb480685d71ff6023c8078f42811f00342ac8073201a10847eb85130ac643147cb81a51f6e194c800900b001a3af475c9089011e118c33c84b8a18b00342eb807308423c7c7eb80370ab23af475c8173045e1814805861d0cf247241ca908908c6023e04790c4a39301cc0068559213d469e00690052347174c80650f7a11211a480050098e46085a2dcc53d06d200d41e0c5150e35005e28084f10c3d0036804800d200a16e47a1801707823e5c232c5150a7246ac8de43d58062015403d43c1a002119414287b3002e16e47a19009001a401429c8f1f217a15941e08fd70a1a14447fd804f201643dc21a8fed07aa46028b6c0590601119600b807f1e3d10ce234837b0fa90f0600b9009001a401429c8565217a14342888fd720160e1421a83bf809e46021d3c07d0d8242a48de4017801a40141d38f77077e3e5c28a8016877f3c7c1d38f7700ae16e47a1835d001a40141b88ffb06d23fb4800836f1fae00c475e8eb921560efc1e0846300ee428435f87a908c90e9e00690051e3e0dc47fd83691fda0d5480040178b723d0c78f803100ae01dc78f800d200a0dbc7eb900106d23fb41b88ffb06ba16e47a180311d7a3ae436086bf21521ea40b9846522da10cc23183bf213e13bc27c8339002e0e9a219c3c108660cd486485311ed608f48054465801a4014804807300da11928b6cf1f001a40141b48fed06ba4282232cfa523463d6a231c46508c612c22dcc00d200a3c7c2dc835d06e20da41b78ffb1fda40047eb8049078a42c485583370a1a13bc2988f97084210dc385900b006a3dac7bb823d01aa1c1e38381728f7f0ea419245b9a2da3c7c0658f5b00aa01f40658f5b0b72) (ReplayFast.packedGroup 6 0x113c12d92a380ae45ca950c1fd042d2c966e48d4d005e05c438482851a2e12bc252849d0956050c1e288e7819235ca448c50505660b140f584af0282127425581432166012c1e988911c6635346c883b503b628040bd8b3301de2d942228137169a0a447074891893a12bc0a1814121660f4c28282b3058a07ac0258143028242cc017817b1122076c4738cff164a375494ac1f90a8a0164879c21721e60632592c143028242cc0d281a71c5a14e4592928f9f1e1f0a592c2bb05820d741b483711c42389471490830faa157c38584670501239e0ed83b50a321ff45928a0116661ef40fc8757064a0ca40778d7f19de069c1b78d8a9123050c0a090b3005e34e46738519112234cc457c1a7251e351a448c14303f2151402c818d0e2a0a14064888f878a34aa282c2b3058a07ac2578141057612740a1850511ce05940b690b3005a0f4c189888f115e076c94a8d4d1a7234ec6998891041607e46a3856f19ce0d8c46a48af8626127425783d3058a0aec6a58eb11c623944457820b1bce07e446b809f101d22be2a1803d034e344c74e836300b63ada447c2b3058a07ac47381430282127425790b307a6141415d88a9115e352c7588e31076239b4950888f019e083a950c1fd252f033c6b748af85660b140f5849d095e050c0a088e721660f4c0b2802d02da141415d9295041622ba473c50505660b140f581410576050c473929111524a8c107820b02ce00b418892a11a964a5c6e352a3a52205040a1888f254622bc7588dc703f2379c0b39297005922be4478143019205040a1916902ce00b418888aea547223c0a18d4d03fa03246955291a5464a446a548e78a0a0acc16281eb095e050415d849d02860f4c188802d02ce082c8529169111e4a8c4738d4aa54707540ed8dc6a2d345a40fe81f71bd545a625784a5093a12ac6ae81f91ae542960a180c891cf34cc6958d3103ee075c4474505a14a0acc16281eb22d212bc0a0849d028614140eb81db1a620594859802d07a634e41898d3b11ce22b469f835f12fa44ee2b7839091cf076c1898d3b028605040eb8d31216634e424e84af07a634cc16282bb2276082469588e703ee161446b513b80ce152c673803706c6212a473cd33058a0acc15d849d041234ac0fb85d720f6239a425c143019207c489d450585660b140f59169214a141424e84af07a6212c45492a1819e22b2943c2eb060922a60a08143115222ac01648ad915a0ecc1d78d38915b34fc1da8e2490970b140a082bb0286082444788af005a22b44259287115122be45788ab109a4a1e05d8d61076a34aa282c2b3058a07ac8b4814102860c44016850505660b140f5814302820c4401684f722d212bc24e833907a2050c0a090b30baa06ba852c2b3058a07ac8b484af028212740a18d4b1bce4a8c016816509ee13fc6e390a51c624a94728850506720f44950870f215212e494c45058a0a13fc284814102864a1a952d09f06fa06ba852c2b3058a07ac6f381651b8e352c0ea84af093a0c6422683d30e0222a43d483b11cda4a8472890a5035d4a860a1854b00ce4a82951c2b3058a07ac8b48d4b1bce0c4c72880670a960c44718803d0286344c1b1807b0d7e1ea4950d165235706348af8d6ea2d312bc0a0849d0286059c016831106260f4c8d58d4b1c62394401e91691b8e069c6898e9d06de4a7e02d929d8a7a3ada8b4c3111c6200f40ea88ab076239b48b492998baa3a7294bc3111c62148401e83131ca2344c1b19298a2d30c4c72883111c620d843c78709050a45a468951ab893a12bc18883d306264a540eb851b11564a5c69c8d3b00864a746a3853d06c246ac3c7529d893a12bc18883d303ae22ac94b8d39075e4a6e2ea8d3ea52f0c441da83b3252e389294cc05b074d4a5e18885d71c7d4a561898311252a076c45583b5076638946dc8e21034e33fc71683690812229294acd391a7634c428c81a719ce351c01b836f00b64a4e29e871a912335346a5850f05660b140f581410576050c699820b03f2223c0eb8d3102ca42cc0168d39062634ec03383610f8d223e0a081431122223c016529183ae34c2947c539028605048598d3919ce0dbc815477d896a0b8c3be528d813e0532945c191052e06ca944c0fd053204e2943c56f035e0594016817f0a154a162c585950a154a0e1fd809f1ed60532940c52d0a56110a93fd0430ce949f639d874aa4f719b42bec57d09610d362018599096e105423f832b069a110c80890d4a4f31304330813d0e8149de20a847f088949661269258a4eb0714107527386220c541e552718b261624285526f8c1a184c285526d898249ae7cb90c109ad49a627d84ef0c3d499e1ca838f0aa24222932c191224206cc15f85d304153e5e1798f96871b41cc26b434d8ace0d341c6526382ae498684784d6a4bf13042618ae29e273f2c78983631fbd49761af836d1de5496e0c8820c8fbf13bc27c85a50bc919c63ef8670a40b0ac41568193240949662998184a4af064c0d64211852e065c0d6420d84220ae41065255a10e1e127b5c3991ed5494e2cc83caa4a3102c3bb524f83220a0a926c5c52495491631e924497bb0a441478bdca1f7064487d820aa4970bfc34b5249883a038a923c3530faa09fa91ad2350fb9491608f8280a4870be4267868aa3e703948f951198cc218ac11091190d11)))) (q (q (ReplayFast.packedGroup 6 0x1e5c8d548a79d0e195400681a70356379c0408e0a912f016c02b8e511b5a1d563868e868d9f17b403d8e871b5a016c3868e50873f113438482850d9e3a741cf8e5100b60d8c03d46cf889a1c24142836f07aa01ec2328d6f00b23ac485282071bcd0e7e22687090eae0a1437383d5221a35bc8e38e6c8713352c017804f2522371c6898389073e3a1c2f68dad0d9e3a7403f807706d2016472884331bcd1b3e01785ed1b5a1c3483b8e508bdb015c03b439f9a961b0485490e302de12e4286851f045e3a747598e87095e0acc24e8435066a18741e885df0d010e26689804f1b8e4a6c36090a909723a740fdc3891d0d018615982c114022d940778b330532093a004c0610012342a043c0850141018615982c503d614140fd800919ce076c01784af093a01841e88d070766034c04385ed19fe0e7c5ad91a71a060d9468785738ba634921cfc51b07120dec6878d030a7a47048568170810f076c1d98a8b1402336c09d81430a320e7c1ae83250eaa1b3c39180c9010e12145b2439f96b6469c1af8d0280c3002415982c503d614140fd8cdb19ce076c01784af027612741fb889706320c2428c83b507a6229c54580cf16ce33ac26184d5010a16bc3cd80a106ba1b2c36790c30eaa340c19480610d3e103c3bb857307ca0e7a44bc50503f60024673802f0bda33fc0ae804d02e20e148618d03061601840678ceb010a225a030c0610f49225e67787010d3e03540968cf0801307ec282802f0012426469d85572526351c2879191112e1c2484f828525370d7403f5191805e05040a190b32322155c84f837f1a85464669c836f1a7e4644806d00d0eb14a4e0fd80090ba6355284cc00903f6141401790991a5647446a3929306ce4a6a949c02f23a2351c02d807b0d821afc85487a92526069c699854b22c94a4e698851b112d426601780cf1a7e0d9c2384897a522438c698447180b6050c06482071a66152c425400983f614140178009112e426402d847123a235ac85281f1040e37942a5818d10961c3c1b190a91c5a05c40278dc4a3a3016c2878369252511c602d802f08e24744716804f1b8a05c48edd1db0e1147461b185ae88e3143c1b4853d08e20f5284cc02f2132076c72691d10d821c8410b81f1214a0f146b151d18a1e12bc0a084a5093a12ac0a19079215205c46de90b31c420ed41b78324a133155c204909ea0ff38b45b48dd4915b44041ea48978012076c282802f112e0ecc4568e69009e001425c87050e121c8c142821703e242941e28d64912f12bc24e83d103f60acc16281eb112e034a5b4c0590a7e212a44bc0b103b62a2c0a18b672132032493185c505f22da2448d1d1097100260fd8505005e224428d91bd0e120a1483f90770a3646f438482850e0a1b3c0ed802f254e0d7403b800900aa02841d98896a54f146c8de8709050a1c1436781db074e0f5400480a1076622b46b28e4306fa469a83fc5d503f541de02d80769c3702840048076964b39241b38e66912f35948d38e42912307ec0ed850505660b140f584af028212740a18891216605ec0d583d3112e2c925a0ca01093a12ac0778b65090a1112592cb330ba62d341488e1a915f458c19248978baa22b2448c5d31b9d223e0a1871b840e03222d7c3b520fd0cee3de87570649021e05881f1014208645b1808705d60b4426681570dee1bac3a08423029507ee2d781f10a0a0cec68b8ce703b6085c39081fb21521ff40b885ed99fe013c67a433b858a0aec2d7820b041e07c4282802f06764a442f6851b21c61c4e804870486770b1415d85af0416083c28282b303d612bc0a0849d028642cc1e98143028242cc0f8802f06761c6c44787131a720d8c448488f82860504859807b0d861c8c10b81db1a721464457471b9a9a38cc0ed83b502f606440d28b3316820a34707433b8286050485980090e3601fc36086c320f21b34391888f1a9a0cec719488f80ae016c447821703b634e469d85190abe0c946a1870b1159223e2b88d2f1b42076c1da90768e37016c1ae8891111e1c6c72a489186ba1c6c69d488f83b6085c39081fb0ffa388438dc55f225917b601784af094a127425592910e36085c392828500fe01dc1ae805b111d16be282889125222c942d78cf50bda4a546db45ed912216bc67a8505164a4a4401781430e36424444b86c30e464a842f64d9b8986498a44bc07f005e12bc252849d09560d7403b805b00ae36f46cd811f0fa9223e8968dbc8e3714dc2af85531b76371402d850f06d21c6a2f6c0c91ab516be28d85af0a0a22445928571252205c438287bb0e46161c95083b30bda341c3d2c0cf19d517b62d7850511222c942b892910a3605c438287bb0b0e0ecc39192a10e12085c0fc85ed050a050c3d280c91ac91e960a180c90a0a00bc204807700b6424c6b145ed9aba033c6ee45af85660b140f5850511222c94948849d094a12bc25587a5005e34c4673851b21c61c043d485af22da34ca2d7c5711a62146c01790e30e0a1eec2c390a90f621c24142870122f6057400d801d254e351c2a981a9212216bc69c88ad0612223c35085ed0ad6142a447c5431a76471c44745af9a6e34c40ae801b003a0acc160804d0a4e34b4127850b046e17b444b8b1d0d4215042d78d530c6a2cf2953c5390aca0d741b783691a7234ec6a1804d08661f548418d2d1a5e) (ReplayFast.packedGroup 6 0xc0c02c807b0d7e1ea418084551d150c0e2a883031bc11196226906d22190e261ab81a30282050c6a38d0f1cd2379495b805900620ec41b6807b0d821afc83c87a9064a13743cb818d08ca35aa1abc1a3253e4ad46a38ea11a1e00c438d90932572379402c83010e1e1c54854828500f60d7484d8d6b06ae0e24026804b1c5a11346e252b9862605040a181670abe00b4026804b1c5a37142268709050a4aec1abc35707a9424e38d81a3256a05040a192b9212642cc448509383464ad4687871b253e4ae484d8d471ad63a846c58e2d257a424c6f252bd8612021402a803102be0c043878e830d4a0d5406a8da8a5730dfc741471b83464ad472681a3256a343c94f8ea11a8e4ae40b3871b1c5a0d8c95392bb819e35aa38dcd47001205040a183110a5a42cc1e1802d009a4aec74183850e354aee6c58dc500b600c47a48ea4a5734a7c0d192b51d42150c687805b1a8e00c40a081431bca07e40c68715050a01ec1b192b79c5a42cc0d752b58bb60022959cd331bd637649538d5ca563082c85252af806200dc69c52ab8a86443a94fc5d100114a4e72483631c51451601a80311a6109de3d487971ad5068e00481a30ba209da71fcd0306c233fa13bc1a304ee0d7471f8d0706ca340c8d380d29c7f050c0a08277235642cc0d1835d06e20da469f9145000a390c25c91a70e12359414283c4834709dc0a081431c7e068c85991aba3560dbc1b88e24a357341c1b58cfe834738fc13b85632356068c68551ab86de0dc41b48e251cce34fc8a28e71000a390c0ea84b90e0a1c243918285042e07e46ee84331e8717b46d34e3f84ee0d740048e3f23560dbc1b492931a8634c469c8d3b006a14b41e18f43066a426c69684351a56353c02a8f48a527491c2b18890a48f00c425784a5093a12ac6de8e211caa39240ea84b90a5a0f0c19a87050e1210d439182851cb2085c2f6864d03e207e46d28e5d1ebe37628d5d293001138fe13b80092526050c0a090b300120dbc2ee8e3ea1370b1415d81430192426c89640778d8201da8c8cdc10ea635828b6ce8b1b8238a2448d093035d1c6e21a833488cb07c48524277a32200240a192ab22da00c4448871b04ee14f402d85b9221e00141ed83dd1b92356c42580c9040e36da13bc563095e129424e84ab1b7a4774232805900aa015c72a8dd91ac636948cf8277036941fe71085b91b711c6e01885630282050c85991ab1c42389429e910f23860f747198d610e3641fa8d5c031248e4a7c7214891a3220024955916d0282050c4488e672356370c8598e29248f403480751aba3ba119402c80551d1637844478d689123158c0d18563255600248c8916d112217a40188141028642cc8d58e330a723e3c2b285111c6e491c6d080570bda1afc3d48301255e3752280c5010b494abe0048143028242cc9578e3b0ca204dc6fc52af88ce23ec24287d4a48f050415d82c1025e11a40928df9248e194424288fb1c7546ae7c78dc1217a14dc29d91ab1d8d22464488313006205040a185790b9e155c03f86c1050a41e43d98dcf02ca14bc85992af0a1638fc80790bd230e14ec73b85f11cf54abe0a0814302ca42cc016804b1b12403c6c1516d9a864abc18992b11a62145401a807f0d820a1483c90a90f6605cc8e48d3302ce4acc2b28d390a7214ec1bd8d4d22da119c82252b3845e34c401a8515056612741938dc1217a10843028d4d0a6e14ec6a785790b9e45b4865861ca5634abc18981410286059429790b3005a34e4017804b1a5a01fc360828520f21ecc8c38dc1217a353c6a6853b0a7e15e46a98d330be2440a957c141028634ec957853d00b642cc69c92ad806e3ada955d191255600242ee85d1095e129424e84ab255a4abc9588dbd08ca3952958c5b91b9d4abe6988d3b0b73016c2dc52ad801217440a0814321664ab469c8d4d1a7600dc6e0805b22814ab60a1814121664abc7198e550a7a4ab2957c143028242cc29c92ad1c424a9c0678d60a55b00c485e87b3050a0f5403d805b019e358a955c0090ba246442b1814102864aac6a18e8b0a7211946e190b31c5242f43d9828507aa033c6b452ab801217442c0837f058a0aec0a18407213e0e242af820b019245a450a8bb917662ed40d7817b02ee2e0c59182d7250546460049191252717746925191a526345c29c919119fe339c8338d06a553019c3e352a7810a4a6e1f6917ea52745c400451ab88ce42228c8cce7001205040a191909f07119c7c15191a16633d42328d1722e3173c692516d9aa637348ee846500b201547638df1111e35da856d0ad0ab215546f850ad9d8e15746f5509980b60d2a5b4c5792205229e72e8e6111f639621cfc52d073d1b3e0c081e48a0b14b41c2839f87860ce21c4c141028645c2004c0091a26002428283891c62352c017839f1d3a0dbc36788a71ca22da47588dc121321ebc2af87a922da379a5b4d0a5040e2da46f350998a72419c736912d20ef0dfc74348a786de050c02d853d00f60a14064884b0f66379c6e082071d611b3e0048505071238c40178d4b073e3a741b785131ade0f5436086bf050a3a1c83c87a90f66403c7958e6d1bce1b3c2b2489786fe430a367c53b0a7a3ae4728846706fe1f521cfce31073e0d741b190a31ca10e7e718839f1b8e1b3c35f87a9112e229c7289077034e379a83bc1430a96)) (q (ReplayFast.packedGroup 6 0x1c8c1ec8d130e1e42a425c8cf50a5e005436681cb02891b36675806b19ee014c0368d030a9643ca2d7c7d901e100ee058803b01a6177c69243d983b6085a01dc04b0076340c03981b3026e342a0a2c299030900ee05880d307b205140fe8d171a160c2c67380850096005416282b3058200ec0d285af0a6a14141c2918122ae07ac21b8253030900ee025806f19e2339c0298cf5007633bc09a85d5036900ee01d81d502ba035434f87010972402c68781a919f505160a2804b03260f622d7c33f19fe17442ea8d131a1e38fc2d741458162034c1fb804b07b201bc6788d0b0616339c0428cdb00a604cc67780d50072051435286d5017e0fb468b85d71a49051609d816102c6202c46e884f028a130c26a814f0d8a1e6a1eccd0b067e02c4025812d00e90d5e01981311a590cb638984b884c338841ed8e3283b312bc252849d095634ec0ea8dbc834735ac0fb8de482df36dc0fb8d5a810f0f746ad4061858a0aec958404d87ba07dc46c404b86ae068c0ec804b009a00242ec8e7e809b021c196804d03460d5c0ec804b001201841fc83d90d9a0ec469d816f04c11b3671083db0b9a38ca1ecc04d010e0cb403083f906ae068c0ec804b001212bc0a084a5093a12ac0a190b30b9a09843668dbd1caa07541ec8ebb0e491b3625784a5093a12ac0a1805b07b60f746e48d7303aa032403d81f10d8d09861308d3a865b05040a1914521664aba030c08703b2018469d836706ae00240d1804b221e150c94f406183460d5c0ec804b009a0ec419680871c420d9c0308008865b021c1ab804d034607640258009058a05041598143216607941d485cd028605048598523095e129424e84ab0dce36f472a81d507b21b34390856f164a42a419a91bd086a0cb2373c5d90286050485983670d9a07546e746cd8ade2d72026c04d010d17f614c81ac810f07640d183570dce012a026c00903460d5c0ec804b095e0504252849d0956050c026836706da34ec71090b31b7a075404383d908e3173472a43d982864a8410b915f1ac5021e01887210e4a1b341428e1a809b0d5c0d181d9009601340438d3a84c30f6c6a6408780b605040a180871a6242cc9578d3900f61b0436190790eea0c9418184dd1a9a443c0b7c3dd08e234aa043c05b001200d403d86c30eea0c0c94f404d83460d5c0ec804b001200c40438465009a3884030c5cd07b101361ab8261010e0acc162816d03ca07640b78a0111522d6c069804d065e2d9403085fd1b0d05be18882b3058a05b40f28357034607640258141028605bc016856f11450cb628f8e5882df0acc162816d03ca00c41ab81d9009a0cb419989ff16be034c2fe8d8701de01fc381816e8bfb00c40a1805b23860e9c03d84dd0d8242a40b780c9109603bc6bf8d910322467a043c357034607640258009095e129424e84ab010e36f48e183de810f098401883570012068c0ec804b0e7a069c6ec805900f61b0435f86cd0f52021c18085fc8e7b016c1ab82610062068c0ec804b001201ec8e186c10d9a021c2fec1a70b9a10ce25782c5094a0aec24e84ab0286082c47343d9a38638ca181c3db0801098603f86bf0f521b040ea83570012068c0ec804b04c20c0c8e183d907bf17346e443d9a38641e401884af0282129424e84ab028642cc2e68e33064a137488783dd1ae6212c0d38dea860707546dd85cd1caa0c040d38dd884c30d5c0d181d90096016c02c8dd9034e36ea118c03100f1012e2578141093a050c6a38d0f1cd2393401883670616016c118826103aa37140b290b3079a0e447168a5912f625f404b802d0096362c87e90790d4a03a419142619a8e343c7348e4d0462016c1b38031095e050424e814304c237140b290b3079a0e447168a5916b625f4016804b0302362c5fd80ef00f217f419142618462016c1b380310286470c03d83a71d421b0426e86cd010e35ac42580c9040e3792118c05b06ce00c40a08143076238b48598dc503aa01ec1d386c309ba1c8c88783dd0e7a35aa0ecc1a306062c8c68781d91a8e050c0a090b31b8a07541898167005a01346c5802f1d0610cc6d485ed0d8242a48058eac83b3068c1ab8b231cd23a5c7508d0f19c2351c0a1814106260c0c0b3802d005e157c09d8e2d06da0ec42328dc50096362c5a081d9039e424c6d48057046201e436086c320f21dd40d283230802381c21183df07b2098412e9084a127157c7ad8e828463015c06a80790d7e45ec1184b4183460c0c5918d471a1e0d5c7348e2d06da0ec40a181410626059c016802f08ca3714849804b1b1612bc24e83cd16b62d040bd8b32a127050c0a0831302ce05dc0164ead826e381a232c36d08c93a5e00481a31646399e2e78eac9c5338a41b68e669647002485183830bb23a5a373c00907131764692430387121b9c1c480090b9a0c0c67b835719ce0e24162814105660aec0a1820b1a2e07e484990b306fa079467a81d51645424e6838ce7095e12741e68cff076215bc5d94303871200241818d3300b2426c84992af00f61afc3d48301253f17346a65093a1360c0c69980590282050c8599093228a3534886c07b22020c0284dc3031a660d5c69f814102860db469c90b32126451438d8d4c86070e243738302a1270e242e68008a0db37741b68dd48e370164237830088ab39c41b68e3286070e2400485cd0062) (q (ReplayFast.packedGroup 6 0xf14018842101aa371c28f823d0e0d077e1a38de70436051471881fb002a013473682c505660aec16080b103be36b40388d131ca20da474e8e8707d21b6c8ab8d8f1d660f146e381ed04ae08f410481f725222c721e2c6db07d20b1415982c1035607ac129912683bf051471881fb002a013473681df1a2600d40188dc71a9614d43d141df868e379c0a28e3103f6014c00a804d1cda344c0ef8d4b010a07dc05e41df87d21e8c29a81ae817b02f40ef43478436051471881fb00a6013473680731ca2344c1b48e9d1d0e0fa436d91571a96363c7598031034e3d246e3421b83f6013473682c50566344c10d806b00e601bc6b78e511b5a03440f58d4b00620f5404286c10d7e43940c98347153e2a2410a8ad4868f0c2c029819703260d1c35284eb09c6234a1a3c105020e2e5405d83468437013473692971bce344c0fd821b1b5a01c4728854b009a39b40688d4b115a1e5a10dcde71a2607ec029804d1cda03446a581f700620f5404280bd0d7d05160fd821b1a2600dc0358d6f00e639440a28053009a39b403d86bf21ca1d4c75883c50a7a4a621e2c1fb043601cc728806b1ade0514689803700a601ec35f90e50ea63ac414287b306fb013473685d5217a3a7210dc14503f6014c6f38d13006e0df4728854b0436379c6898e511d0e014c09b86a31c150df66f38d13006e05140fd8053009a39b403680711ade36b40fb807b0d7e034405e80851a95086e6d680691ade44e43cb41459a260dbc1b180371d3a394410d8dc70a4207ec01180150fa6379c6e380711b5a01b46b7805303ee05146a58085237a02f4380421b83f601c46d68023002a1f4c6f3806d1ade014c0c581ab1c15062e0fb8263078a44040c541fb8012051602680d11cd901360fd8d6f1a2601540268dc7006a0df403d821b0d821afc70590a921ca003c75981451ca20f748878753068e151c758844f1d723dbc75f4145809a344c1be81451a96086c363804906221f4c0d6437d83f635bc02a804d1b8e00d40a28d4b0d8e01241ae836706e2394474e8e870a4e1dcc8c08d8f086a3d24759421b828a352c3638049058a01346e381fb1ade015401a831119c604ec15d807b0d821afc36190a90f521c8c3aa8e510fa6379c1048f2b22ca07dc74e84dd0316086c10b837d02e6088416782e7039a285436286e902991f4e0a0814302ce01cc0164755809a371c01a81fb1ade015403d86bf21ca0f747c8910f0ea60d1c6f385471d62113c75c8ebf04f240d2363c04d1b8e38c429083f7093a12bc1e581fb1ade05146a581431a260db402a84e9039602bc0228d8f0222382c09b8e8689d314840218465a1fe438a026c1451a9605040a18165008e11946f384e90d8e42cc0168e3106263944033854b009a344c01b884a809b05146a58143008e05043638165005a0c4c72884651bce0b1415d8d6f04120132363c6c70fa636b2363c6c708ca040c0fd87551add1f4e3638e5109d211946f380690fb635ba3aac0b100e91b1e02984e908ca379c0a28d4b008e0fdc257849d028601b46898d6f0eaa38c41e58037015e072c0fb86c700f51d56038806d1a26014c6b78dad09d211946f381451a96011c3aa8e9d0a7e457470581f70f321c4438a8723050a085c03d81cb0066449c1238d8e8eab36b46b78de7058a0aec160837d03560824705827d03ee098c5ca44e988ca379c3aa80531a260d9c1b8836d09d2394474e8e311d0e36b403686db1ade363c01981ab0bda1f4c7054755828a352c02381650282050c8598755005911962328d128eab0c4c718835f1ca11196232814102860d9c1b68e511c6201cc859446588ca014c03580731ade344c72883dd034e3a7429e911088cb05146a5804702ca0fdc0a08143216600b41898e5103f635bc1ee8981034e0e420fdc1450196352a0a2c095114635bc3aa846503f6344c4518d6f07ee02544548e9d001201640c3806d00d206ac0a248a99a2600c402c807b0d8241e40fd88a31ade0fdc257849d012a0f440a081430ac6403c71890b32156118c03687e7890a0e4a0fdcd131b8e07ec74e83710fce379c02c91dc8fcf228c6b7809500d60022232cde700d6012a0fdcdc708ca07ec71847559a2602543f341fb8a4e0fdc257849d012a0f440fd875506711196689803108c9228e05883f7109f025406947e787ee12bc24e83d106ce0dc41b68e511d3a38c429391c50eab005400444e986ce0dc472887551d39057e100854507c21f9a05ec15f0da61ea40c6818b017a13a4082869e9017133c0ab47d980da42923d2c06b01911cf68d58eb71c491c9673883011bb91c4e38d8dd88dcf0b7c33a46d5a1ae1b3681083048ae70e2425cc3e107ba39521c4c4af094a12742558d651ae60f6c6b141459bce36b47288e0b1cda152c1b3915c8077012c0298ce7007633ac03581450712344c0ed857319ee0f6468b4389871205121ecc1f90f8a0c020a2c04b007633ac0368d0300d633dc2a5806919e2339c02980211a1e05140fc8d1707b2341c1b2879320ce348467f8555097215e43ca8d1b0a2247043d787a921ca44c41a5825b089e40d469244b9809600ec675806d1a06343c1ec8d0706ca01ac67384af058a0acc24e81eb1a260f440ed83b316b606cc09b839287b300ec3d2414599d601ac68781b319d601ac67b805300da340c2a5818d0e22) (ReplayFast.packedGroup 6 0x304331866519be057435043578f1e439c1a44089810e02240b383c506ae395429c83c108673e3c6e043c1809a05040a18e2106220124016826100a60f021abc095009a04ec0a1805b0a7a443c03d86c10d7e0a1483c90a921ca1ecc1a5843319ca11340608e3306ae0f243c781cb015d0306262853d0a2647040608324889b3394262853d012a04ec02480471c66372428991d5238203061cc80c0886701341f683db1b8216e42198049008e41fa219c3d5028609e405780cd07d7078400243d5878e0f2471243c582ce01340a08143000200bc0018037006a00cc1ab8261253609e4035802d062241fc6c181e124b202bc71b83c70a22139c7124261895e129424e84ab028636f41308e2086af050c71982611b9109e60a18d611ab609861e481df83c202ba05fc059002a00bc42540898112016404380bf03be0054017807b218a10ca0efc0bf00b201340a181df078e02bc06681e11ae2372401a824ba18a01ea0efc0bf1caa12bc252849d095639c43ed80cb1ae502fe29f8059009a050c0fc83010f8e0f64388871509be144c0e587c1050a16dc03d802f015e0f1c1e482611c490226043804d028637646f5805b0b7236dc29781e1008e06cc0c280af04920f1c6f68ddd0a22139a043c04d009600540298089010e01ac05f827903be34cc6ec8deb0062470c03d8ddd050a1ecc1a385051bc1077e025808700d602fc026808904f20d5c03480530a7e0f149578031006634ec69781df1a9a34b4954915d0a2234dc1258d4e878b012c029807b0d7e1ea486981f90096014c29f80691b5e3a2c8ae83c3826e383a1abc04b00a6351c6f28ea10062443213cc04b002a0f1413c83c31c9909e61b48278817f01342bc804b010e01a4035808900a600541ab83d5018e02fa1eac04b010e01ac0108023009a142c29781ae86af01342e8855506ae393469d8dd91b4a390c72e803106e244e48a34357809a077c0188357078637946d487931d510d5e29b83690b7201ec35f828521ca1ecc2b290bd0a220d5c6ce8da70a9236c21abc5370f2237346f88e931c763b348ae84351c2e092493441df9a8e34bc6998d5306d21e4a05fc04d0b9e012c043806900d602240298e61017e00c46a38d2f1a660da429e915d06ae34da05fc04b00a60224043806b00d201342e78e61002a02fc1e18de51b52152c8ae81d99d5a3a0a05fc4fb009a173c2bc804b00a6129415d83690a7a01ec14287b30b96159434a85110be23b42043c0890096014c026808703b239346b18d3b010a09e41ea86bf0da6077c05f81fd07d639520efc04b002a077c1f5c04d0b9e398213cc37104f2390a0efcd3b1ac6013472a84b91c86077c13cc35d06de042471041df809a0f5414287b31b8238842828e4883b3013404380890096014c00a81d906d214f422683eb006201ec88786bf050a43943d984511ad2077c1c48d710a0a46420efc05300de35643c88d770a7a013429780230b4e15e413c910303be4702228c04b00de01341ee83ed04f2369c2e88dae84f314f4029834b089e0134010879108a209e427185d11d1509e60c390ad009a38947388e7b0af21e5473b86531c0209e481a8e7e89c7005402685050ba238ca228c53d21790fae29e8369009a04ec66e8d2b00fe1b0435f907921ca0d241a583e507d60f746a18d3f0a0a4abc2dd8d38889b0da40258053009a11340188d2b1a661eb43ed8d4d0ba234fa226c04b06d2014c02684af094a1274255807b0d7e1ea42268d5d060235cc2e78d78889b0da4025805300f61afc3d4853d06d2443c1ee804d1e564acc2e88ddc874f144c19241d9809a35ac6a3804b002a0f0c9538e671d41021e044804b00a601348a283c500f61b0485480871c9a07643c78dba810f012c0299145009a02241e2807b0d7e43941d3853d221e021c2dc839c810f01342e885b9010e00121d3c04b035e066c0378053228a013404483c500f61afc87286c1215200846e28d471ad636a422683a7254e1e44716851f1d423aa41f4d18b1d490f160258015078a0da41e1c3c306ce39a21e2c35d1c9a34ec1b8836f1c86174492343c386d20d8c74185051c590e766ad87531b910df61f6910e8437174402641458c7a11f2044c04b00e602240d740bd86f20e7a044c04b00da01cc0388053009a06cc10d85d1034602f40448d711ad635748bb8d608113051435f82850f521ecc1a3879901123a821a3cde51bd637046ea41a386f2042205ec04d06ba04249578347017a0dbc6ea8da10f321c5414285ec817b0d1c9578d471b5237940d180bc868f35ac1b78d608437012c0fdc06d01a502f604280bc83bf14442f88d74828b01ec1ea835682130f0c855404d828a013473681091d3a0e2c74341099a2605140268e6d021241dc72841098a7a077c71880370a2605141ae81fb02120f54887828507da1ecc1be8eb0821302540a281df00b614f4718803706120d740268ce3027635bc03d910f00961b0435f828500d201ac3d490e50f6636b46f390991b8244dc22884c502120e720fdc04d1cda352c0fd80cd1add07ee0ef8e31028a0d740268ce30276016c01b807b221e1b0435f83eb07ca41e487280c12131077e0268e6d028a0e147434145809a39b40fd8015028a38c410d81df1ade01b40348e511a2636b41b48e9d1d0e0fa429386db22ae352c8c08d8f1d66))))) (q (q (q (ReplayFast.packedGroup 6 0x5402580491baa37641b1802f1bd601842a1837d1ab9086e05e804d010e04ec2ed85cd030e00bc00a806102de358c6b287171ae105be02c818700f61afc3d490e506021c9489e8e548277005402580490bb604be097836306da390a097ce2106ce3892088c521022102fe29091ba817b021c044856f010d022600a90a2810f0134043808906ba42ec05e836906e20dbc8d583d51c4202fc00a8047112102fe189804d02861f4c0578dd5019a072c0f0853f1ac236e43cb803520521e3a05ec089010e01341ae90bb1c5a0db40688e688113021c04480bd1c5a00dc0978de502de393409d854b00b201ec05f82770d7d04ee044812f1bca016404380bd1c5a00dc026813b00f63714360852f03c2061483c81b3048e09246c591871d4905be044812f1bca016404380bd1c5a00dc026814302de0054036813b1ad601ec6e286c10d7e078483c87a9015e45941d4916682df0c4c04480870282050c0b78dc503b30594023802c82df021c09780891bca016405e8e2d0a4205bc09d412f8112021c05e8e2d025e0c4c3e980471b8a14840b7c0451b1604440ec412f817a38b401b804d0286393402d812f1b8a078402380af07520f1c03d8e690d8241e419280cb09ba35ac1ee910e825f016c05e8e2d027601146c5852100b600dc026807b02221b0435f8e0720f242a48728327230e05cc2108ea51d0608bc295861f0be23aa43c8812f1b5104ee05e8e2d0183148401b814300f613a436081cb20f21efc05740bd809a05040a183110a5a01241e490bb067a02bc0e581e11b8a00d405e8de502ce1f4c0168e4d00a601ac037807b1ad636a436086bf2152439487187530f22147c7508ea9215a0fa205ec03500b201ec36086bf21521ea487184dd0a3e1e5c0c68ea51ad607c421a80cd0fb20e4a044c087009a050c0448313027602f40178037006a00cc3e983d5018202bc1a383ea817b04ec0448087009a05bc05e824b0436013418987d300921744712424b810e02240b7831304961f4c024804709c5092e0438089027605bc05e804d0282050c12590b3068e00147388ddd0a2a12aa125cdd5094a0164125807a868f14b4858424ba2d20d1a05ec04d002a014c039806d049602f403d8dd5218a35820b7c13b0112021c0268143063211341e0801500a601b412583c70ba202bc0e581e100f613a40b783468497092c6ee43c1889a04ec02683c1043717446ee80590a7e086c425824b849635921e0c44d0a260c6409d8087094a45a41e0805500f60d1e35f82850f521ecc8698346878335741e084ab80b21f1a252c0b10782033429c8ddd00b21cf2226c08701120c4c3e98045027601347c7844d1b1237042e88d90889b022418987d3010e011c7c78167063201fc360907909bd0f0625784a5093a12ac6b980cd1ce104ee0448087089a04ec00a8049008a011c25c83c1111e138c2898f8f1b8242f46e48d910a7604447638e0f201a37048c38ec31f0645b2271cdb90a2a38cc29c902a878301240238045062601341e08db91b06358428a805500f61b0414290a90f6605cc2b2823d0a7614e471b8e3b09d638ca1e0c049008e011400d900d07823e3c8548513064e108402690bd0a76137c6be8d9702e608bc3028d950a56192226fd0bd0a7637048548513064e10842af8313009a461c2a48173045e138c02682b3093a3a3c8b684df1d2515266e48dcd1b9613ae2bc85f10a56440a271d0a90842144c2af8313009a0acc24e8173022208bc09b8e0f1c26385c26fc5790c3a23ec86544b980fe021c09d8047008a012400d844d01120a143d984b909be0a143d986c120f20c4c0268dd5068e35fc2bc8557230e42f46f6853b0a5637c42f8850a89bf0a143d991c8897336e46db851308a314fc2b2413b889a02241898087009a05040a187d302760ea41e48451097201ec36086bf20f21ea48708db91baa05943cc802d00da09e225cc1410286014c02c802d02ca36da228c08906261f4c0b681ae8277022418987d3089a021c0a180af039604ec3c78709050a01ec02c80550196357209dc04d028602bc0f083130fa636dc02c853f00f61afc14287a90f661e6486990bd027511360448313010e01340a1802f006e00d401987d301820f2485d80af06f607846e1413b84f207c43ec40c19b72360c29781e1030a091c0d94089810e013404480c1005e00dc01a803302760fdc22683c920fe360c29781e1030a49641238e370ca637e2226c143015e07846dc8d7d0a5a42ec19e8437072504ee026814307aa02bc0f080051b7214146e140c1818204ec026844d00b601ec360907908a20ea41d383d488a3016c03d86c1215201340a180af039607843c785d10009113602681431c860f1c06680af1ac6072c0f080551b7601ec381878e818304ec06086c100f6016c1e2c0550196358a060c095009a12bc252849d0956050c83c90a9089a0f1487083a9015e072c0f0878f018236f2226c3f7009a12bc252849d0956050c29683c921760cf40578393086a072c0f0878f1b7a372c02d853d0ef10f16026907f1c4205b429e910f01960f7413c413b808e0114024809502760f06360807e827741fc8549079009a144c19384210182361c6dd918702e63964117852b00fe187c14285f10f66397429d90bc8183144c184813b00b614f403d910f0d7e0a1487287b30696) (ReplayFast.packedGroup 6 0xd5e267835684f30bcc13c43c385be0532047c067011d0106020918687830c4c7c4439f80ca1e42043c52f010d0e7603987d48713013c893438785f2407c80d84cf06ae0554312810308ed0e0e182904125190dfe85590bb03c90df60fe924286af0be4344434785be1bac811814b23e6446a191c2e301fa185412942878322448213cc4c71f6d09d6267901f20360554133868884e7130426b4261897a135a125cd451a8612c210dd0cf02a907ee15c82ad03cd077e04280390b5d076617990568317135c0b7d0c10d11057e17d84e482770e64249412f857e0abc0ba81e6811b082c107808d23e1044617091df04a103061699004817f0ae4156859d03d502f62d1868081130bfc2e28692810f011c0f0818480c309d41518272809b0164869403f8282050c0ec403b80d20322001c0031a160134001808706ba00fc1bd8cff0706343c289831300c21f4c017803b008a33bc0238cf5017e346c1bf80891a2e14e46e091090f6210848548173045e187433b85e88113000c8b8804c80c30dec67f83831a1e0d7467b853f21f242f467587af00da1ea403085570fb242240f88469031a018c678406180da0182043c0030076032c001804d007e021c68780c11a0e1c346788313058a0aec1608ceb0b9a345c10783e103fa428c7c480731a420a1c0c58cf6810f000c01d804d2176021c06891aa810f000c01d803f009a021c68780cb011233ac01d80d11a0e0c4c16282bb0fa633dc10481f70b9a345c1f08bb4810f000c026803b217633fc01f8313010e1f4c67b80cb21f233aa043c513002a04443d88dc10aca345c29d904508ce348201fc00300760344001803f010e013401d90bb1c7e33fc2898d030a7a341c8e087b10f5e439405e8111a15201140238cef19ea437c09b8cfa817b000c01d811100a602f41a44111822202f61ee80bc822305040a1897f130200b2043c0870006343a060c0d1007502fe8c3823d235100fe204803f000633dc681803b06ba341c3ed80bd819633aa01fc087000600ec2048d0f1a0614f40b3835d009a05040a183911a0e0c442968049079200b419e80af00a601ac21b81cb03c233ac6778cf507ba00fc1ab4087809a17646928003809a05040a18087017a03041ae8003017e059c2ed812f062242ec016806b01a502fe02680870b9a013405e80c10006021c0889293017e2c92088c04d017a0304001811106ba021c09d812f21761b6c025805301a601a40b78715050a057c01880331a5905be180872506ce37620afcf4306ce17b46d2413b8182000c0268087017a02fc088816f02760d8c389413b8e363752088ce5506c60d9c7198e710a0a3a2a001c003009601b408880d2800703041ae80870006014c85140038196013404385cd062602f43e980c106ba013485d80870006476409d4003809a000c01b816f1baa38946b0815f1c6504ee18980bd0fa645a415d82c5041203041ae804d21760b04068906d1c5211547c4828702760db46b08da11c760f840c5c26b173104ee6b28da7031604dc70040c1809a021c2ed813b017a021c0fd821b03be069c6dd8035049639541308e21078a0302130c167009a05040a18311079200b4057805300d6072c03d8d630d8607f480441df8276086c0fd80bd009a021c0a18dd900b2077c0b681e104c206ac05780371bfa0ea403d86c10d7e41e43d48323064a0204210851d114d077e10d813b1bb2016402680871b7600d403d86bf0f52077a10dc1fb01960c4c05e87d30436016402a8d5c84370c4c05e87d30286050413c802d02ca07ec043804d22c2173410d427983f6021c0269161062602f43e9814300a601c403685cd22d2086c0f081ab015e0ea413c803700f61b0435f90790f520c9426e85d9031a37d213ccda11baa38cc6fc854522b9086e13c821b1c4a1c9401b913884f3050c6e48e33006a13a403d81cb0d8202bc83c91d68437050c10d81cb015e0ea413c83010e221c543ba8285080201ec1f080371ac109e66db8dd5006a458c8ea421b87b236dc2748dd483f7012c0fd813b0096014c02680871a7600c403d86bf0f52034c0358dd903bf0c04238413b810e077c09d8031009a17646aa41df809a021c05e813b02de00d401b800303be0014065827907ba45fc1ef41df809a021c05e813b006e050c0f081a7015e0f241ea8dd50fb6032c6b0416f806a00dc0a180bf255e36e41e381de8277016c05e8087009a050c09d824b02de02fc1e380cd015e072c0f0807b0d7e43941ce84e91ac21d4c719416f849604ec02d833f017a021c0b781a7019601ec35f90e5073a086c1c485730ea639c210dc05b00f61b0483c804d0286443c1be8543039602bc1d483c923aa38ca0b7c0cb04360cfc88783890ae605bc6ee42778046442a10dc5430a9637aa09dc05b00f61afc3d4804b010e01342e6811101a601ac034872504ee1ea46f58e8b1b5e152c8dc83c2822301342ed8086817f0e1c1cf40bd802a012c0238045009200bc043804d017a086c125813b068e06a4088805b07820fa41f5807d017e1afc872839c87d738cc87a8d6087d300540258045005e364487a8d568783383c87a8d5e817f43fc05f41119c42361c6dd81111bf90df636086bf215243941a484dd0a86438c6e44347802a0c9e065804a84ef0f6c955424b810e1734026421b843602f402680870b9a)) (q (ReplayFast.packedGroup 6 0x2f2730c22105ce369c93e826e847b08f40a54e5d82f207a2689c56b1a25396616b8d8f1b51395689184469ca318146674e4d8b0207a2724c11b0501390e31e914c9c7f2f9471dc2d11c6f369c719c62b1b1138c67188bf5051e2f92718c291051a30ba716c22d04fd38a611082409c4b064417d90609adf0bb46b74d218c563482710d01f2036234a70dc2cd1bf907fe11081fe9c2f15bc2f14e13882a12cc24084469c1f1bac6d44e0b8516313a703cda920ba48a2700c1770369363e0778d8e846b1f5c37482d7029608d488d41ff8cc218ac0ff4dfd85da37e614883049beb1d1c80d91fe9bcf18ac6f34751820618943a841d383a61b126f8c4031bdb15bc2f54deb820618942d390509bcf0bcc1468221027e133c1ab844d22321fac05881b70e7648441044de58c5202c42264de18be2190a675c2fd19d5377626782f9203e406c0aa91ff06ae18ac08a4dd981de18141214dd58aa2142a6e7c56f065612141ca4db98bf236e26e6c19120a137266e4815e9b97435c5b74dc9857e0a1a6cac2df1b29371e11582869b8b189490846af81ce03ac3574dc3833a08226dec22b059536ee80f901b11ba0afc4694db982da09026dbd04720aa47fa6d8c581079d1eee20187ba9ae335c425390da9b5f1cbc1204d5f9abe411a6d6c625229908f611e911a9b530b5c077814a9b4f0b9c1824da185be1bac8118da091a70be446945bf85e216fa6d2c4ef0c3536861e1905b0ce936768f192149b2f1bac0a54d958dd6408c0a5823b223509c608784c904e2483c0aa4d918a4a186a6c7d0690485362e18b8311088501160238045049d36266a687468e1b171c3864d878a2a05ca591c17b164509d617982750dd1360e26782f902a935fe1718615096a1a0a6bec2f904e9202e17c880a87a712cc1e984a7089535e617684cb060a1bc47d24d77830e35d62d380b1041935ce23f84151ae30cac8454d6f92fe1a2a6b5d2010ded35a60b481670415359680e86889ac7134434c4d61832a083237ac66d0de909a617984cf06ae09a40aa4d5f8fae132c91e47238cd61c8a6aed0d718e5356e2f8905f0c31264e4c9899700593566811900491bb133c17c901f203623726abc24f0a66094a6aac48d0851354e3f7868c9a9f12dc2cc86829a9b406c1ab4b2581f22c926a5c56f036507fe177901b0e6e07fc3624d478aa642426a2d02f2235350e25983ca9a7f156c321445d8c5a102c087845c9a7715743214d398d721fba69bc225092534ce17a82f71631162e2de858a9a63166c2a44d2fa0820c12696c62d0437102c264821a8ee3132c3b84d2b823648ca122c2bf048a079a692c2e10c26168433e48e78c4a040c47346a785be052a0dec1bd0d4d34863148c4a9a370d847824cf785f233da454c2df1151345e112827c99f7025467d48ad85be22b2689c5690a15343e811911a9a1718ac2264d078a9e190a681c2f723fd33fe072813899f71ae41e148a385be228a67bc1bf0412418405885a710164074921477385fe1dca67ac3b30ce933c6259902499df0b4c8244ceb8c7a1a62673c0b124b533962658b0299c7047c0c3828299c318941ab468785a20b3c50441ff83fe1a1a2c5c58b2399337e07e825499bb18942d3868c99b702545fdc17503d12ed624a924c972b172485f47738b92171c3b94b658b3a07a25afc747203e435c6644b5d87da26a25a0d03d21952c960bd8254964703e412746818b321a0232bc5630cad296634d8a7c9403132c8f24049809211124bfc6d30fe125ee8a7847891f704741a7847891cf0d5c80e815491bb0d5c33c815491b305ac3bc489185da2242469d243212e202a45bd02323f122b633a905d078522a681186eb078619d404a85812365229e24a921a9147408c37582e1068e0f0c33a82bf23cd22463eb87e3111f09d4369484b8ac606ca154c095216d07fe15481ff04dd1f6e17a81568fb3050411390308fa70b7c3e9814a8fab060407c82548fa7417488d435b86b60e4a3e3c28f14851f0620191a08f7f186412947038ade1c0a3ddc32b079d1ee617482eb15511eb604a83c28f470a3c5674799857e0ac416280c28f2f0afc15882508f2708a42fb4791916e22ec285478f899a26a23bcc22700591dce1709031209e08a428545b989660cac2dc84428e1318ec384475580920e52061d04f01860b2a39fc2eb05ce2b3a392c2e90e491cf681180c08e5705d40d74729867a0e52392c2e717391c8e11482ca84af043c0a841ed83da095a382c7bb0e091c660c181e88e2f012419e471386560f2a388c18103d11c362e4850a8e1318d42854707834e07a2381c19103651b6e17390428da71d3c18246c7a23603942fc84488d8717142b785e48d5313240ab46a385d6055a33bc5c7239919960ba812f049d198e0e1857e8b9b15bc2b945bf821e16ee26481548b73129c1e545b781fa11222d7c17d036907b615f81ec8ae705d40da4549837e079a29dc5bf0b86142a290c2f12129147e33087b889d714fc3e144e985a649fa273c2db2505139602c807c89c70b5491d44df86ca139a25cc53d238112ae1b59066894b12f481c449385fa4912238c3fb246d115601985ec889b133c8f4441385c247da200c30f0e550fae187872887d30c3c39f43df861e104a111c16304450f560b186a8878f058c38c41bd82c206f21e2c2db2519) (q (ReplayFast.packedGroup 6 0x19e4258dd304c6059468885290ad2477468083191baa341467c866d0cd619a428590091a46019c8f9846b0c81019e2a580670cd619a432091850c85402667c82bd05861894132827f201215bc49350099a0a0d7c68485df1a513756336866b062637527c3c6531d213a3629a866b0cce3a3270ac55103653826333864d23ca385421a90089ba7374c6fd91dd109615a47044dd3836633f47c38dff06c6059429485691ba619b4163866b057a142c8fc820b1c2207e48fb51f98ba6387a8fbc56f11a93e1e336866b02ca0c4c4258e090a523752746c4350c3136ce7258e2b1d1a155c8ee498586de3e1a131c1b30ad2098a135ce4106c634a2131c16505860af413e81b30a52341c336866b23ba142c0d984a309520c4c23e82c3057a09f42b78263130a09ac6918e5f06c638f2135c669126a09941358d9e930b33e46ed83631bad24d64a386291269098e25184a9062611f416182bd04fa19a44938985131a18c470c8df304c636ca8f9cd0d1c960d8c7154d078cd619a468351eda3da37fa8f8c4390c3147b63298e5aa3d3387c3288ed6a3cf447c2f151e58ca23812753c66d0cd605948ee850b1c5e14cc0208ea6a3bf15542e551dd8cda19ac0b283110a6a142a8ecc6511c79475e3e191d58ca63ad28e8c53d0a7e376a8e7ce4f1c5e0d8c68851cd8a26144471c51c983ae438a796c1d71e5947161af83af0a320d240008324831b0f840c65151896645442254d53899e0bdc86b85b30dfa354a8cfc2ed233d470e203859d0bcd1dce3348772a0530bec81451c18ef6135a8dec28f1b4d11960eb8464a37700dc94e51ad892a47d2883d1071fd1464e16082bb04f91ff678e8fe906ce3fe2371c7fd1fd106360fe8545031a1b8c8c951079e3a0d8c7ea47fd9faa0d7c7fc40a183b6028219dc54b220d00f61da803d06761ff24bfc97f245546ae260910b2455110e2538499088505be260816ea35312cc22151a185c205d40f644d389a641c488d4db18f3a1bac81183c30dce02546d8519f85a609cc0c5879d0f4e408c3a78cef2323193c182518f844a0a548e747cd8f9a33ba8c5c2cd22ed46262cc869b0cf5461e75f874ca2ff0bfc349517b8aa244d28bbc4db21a237f22c7c58f239945c62cf86110d0545b617c91fea2d30b346fc516781760fca304d2290c1248d28b2c2d7029543e617b818a88bb132422e4703852e1c0a6e3c2d121f1095e17882569ad30a5c6e34b2585322c9233bc1c70ced280617b8a00858b0b140018581056607aa046cd69011944661799118a26f0bec932510985a244da234c4c12212135a1acc46906b1458e77d836b1e31138612884e1049d29fe522926d14fd458616e9048a2bf0b6c0a6515d844a04cc0968253228b0ab4140513d8f0a27f287cc2db21f1007e00f8015015d44e65ac926d167d44de697814c883b03cc20e4b158982130c25e8b14a0bb41743c251278dd60f0c04a82e103d60afc1a35019868e0f0c15f9018a1d30bac874435980e20d6281cd03909b144862af850a9de70be428f471787921c5a0e4c1c90afd3bc677883611de5444686990df9df6437c78c510f894e1264223510d85b6052a885d1ed0fdd05be0b784d8a213482c3cd5101898248aa870c16521c143fe2318390a1fb0bb428f50f985be2d5a113c419044d105e1148416a1eb0dbc7e4438385b60e0a3eac59b1afd091617081810faa091412750f3812a439e168814ca1a7434c7e983631fcd43860b481e6a1bf0d8478350d386d20dbc7df507f877e0f3a20ec41d20fd433e17c8d9aa193154c2f250c5823e345a858d0ab066a43242988254a15b14942948250a14b040c23a424585c20912851c2e324de1a0a0c5c4c10315140625b83ca89e713cc280509b888a111c30b8338a12f040c81a506782ca419a84ac17b00a1424e56b908f950e0f144f25089815200b2842c22505fa09f2113c227231141fe11391ac82a7130c9308152882f183c20b5077856e105a836c7810851419e0b381aca0bf1bac1e2505b9fba3fd41b48f10a0af14b419a47178a5a1c5a827c2fd0c6a38b2822c2d1059e0b4c5055039a11e055281ac4c324c20552814c7090d3140963348225231d403e034806b1a2d402e09b84448ef3413c3bc82caa01313ec27786188bfb05d42fe4fb781820b4c8214f91a0461e127c4c4c305d63e0e26c908f02ad3dde01891d09edf0b9c1374f498d9a055a7a1c2f51b353b46436884d0f0a221a766c28f15093b1e26182eb24c53b0e12985f10f7f355c3df4ebf8ef6136a75dc4bd08b119c62c282dd0ce1234e80d901f037e0bec4694eb99b521f2c2df4eb78a0e13d430f4eb385da0bac58c4e4d85be1bac81183c30cea02547264eb18c0a3962756d0550ce93aa61108e689d4b06640d94e838a66186a728ce831ca2307a741c6031d05382e7058c1e9d43134434b46498c921a5274ec4d124953a5e14c817b035909c617882709d2712d483d4e8f85ae3dda745c13d027e27c26d7cdaf0fd1371e08b8dc69d0f04ac8a64de785ae379a6ddc2fb1b753a0e3008c189cff088472c4e7b859a090a73bc2d30ce9122e39784e30e4d07fe80d81ff09163e922fac55b0be939c631286589aef1a344058d7704dd39b617882f918a139a60dc82d50e4d399e27d91529bd702c46f548e785f6064417c84cf050e239c13f40bd85ca) (ReplayFast.packedGroup 6 0x1360188001008206940d3866d0cd6059429b91dd009a01947278e9f0626021e297850a80cb01040d381a5000200c429b91dd02ca0134336866b0a720194297850b0626395c2e78e6480cb4754706404d809a37ec717804f8ca638e2026c4dd006e0ebc01ed00d064900c60008041034a069c336866b02ca344467e8d050626157c28585330ca6347a000c0311a1a00f402081a70062344429e804d1a020004684804f0ebe1ecc3e18d150bba34a2027c031009e04b4679404f807a01040d380311a2214f4032839f0696348c227804e800301040d380311a22144c01e853d097212ac3d887af19d241e487281091a32021c8e280010a5e3452043c5590cda19a41ee85cb040e33b2000c53d0cda199c86e91c50002345404383a6821301040d380311a22144c25c87af21ca1ec483c853d095633a401e866d0cce0f6c26f91c5000234540c783a6810f0784043404d8082069c0188d11034a33f48ee855d0ca2348a019c041034a0ad41618385006500f602081a70062344419f81a5056a0b0c1ae836121e234046848d0d006700cc1df4031867e01040d281a7056a0b0c026803106ba0d9c8e783bf1d0a39ac019c435086e094c13240318082069c026805b0cda19ac01e83110a6a440c75181090eba1d843ba86c900fa00c40198d491b1a3a148c184371cd6118c1d483028213013402081a7007a47742ae8eab0cda19ac188853522063a8c0cc81950a6e42643a9839f089e35b40128daa807b01040d3804d00b638bc01b807d00b61afc87281091d56151c1a481131d461d4c1ed8d6d1cd63abc2ee8e9f0a3200f40658d48822719b433485590b96081c6b683dd1cd6175c75741098cda19ac334855d009e190c22781912132150c2e58ea2810f0ea42d2404d808201348ee855d010e194c3288e951d1a3b3a043c041009a47742ae81a51c123862026c3690a7a016c02081a5009a4ab46fd4067806e4502026c04d06d2016c8dd404d86d214f43ad9099089e01041b4804d1b46476433586690aba09ec325404d889e19ac334839f009a38f2027c66b0cd201362ae86408083019c425804d19f2021c6eb836f009e474485e87b120f201344258cf9010e375c1b78067048e01046f7404f9bc6091c6f7804f0c9a37ca027c66b0cd2013a020c0411bc604d46c04087809a019c42580871bb6128c18881650a6a126c33684ad059217d46f982470c9a37ba043c04d19f2019c4258de30a6a021c6ef8385093e042469a8f771bd1021e1238def0a220da47c784b880b319ac3348d3e809b013433386690d3a34a2027c55b08ce1902026c067048e212c02687a90f5e013c1b4845100ce212c0268715050a1ea43d7804f06d2091c3af833b089e016411884eb109612b4251849b0952068c0898e89010e092a0d1d1dd067e212c03381ab0cd20a4c1e486450a2219342b084b9001a174473e411384ca044c25c85111aa2021c75a41139cde021c6a0404f809a1ea43d78715050a212c29f80670cd6199c02781130346374c29a831102ca0c042888e908227044c0d1c059130a38aa094c51306de3e32089c66b0cce374c08981a31c95044e089835d06f213ac72941138a6a0b1c15a849b09520efc24f844703d61f22027c04d0f521ebc38a8285109614fc03381ab02ca091c0898311009e14d48ee812906020e1428291e70a5215546c2412980b2143c28881291cb63ad41b8823106f642ec6a8430186020dc42b243018cda12b416484a30936391c73c85f50c9a39f2089c04d0e2a0a1402c81131095063e1d4852f03c21692089c9850cce19a434e8e40809b01644258067035601341ae837106de0da408982471ace05ec0c78e2306022f720c7c059031e3cac18084e4831f14fc02c818f04b619ac334850523ce14a482c8d859cb6193472f4d679e560c0427282651c462f762948e3484cb09941c444e59cea391c8d38d6684cb013c16382b504c904a628785111d6a39e40d18e5a82270c046d9404d80ce19ac3338dd300b2212c08984510f660a144c2805900ce212c08987b3050a0c0402681f109ca451c6d1812900f600cc6c244e59c6a19b433491df1c7911468e68450848f19ac3338dd282270164425853f00ce0c046ea8bdd0492091c7628d930a2200cc2b2811309c92f7602c83010a6a0c4429f818f04b619b425682c90946126c334816517ba3b242fa8e5700fe1afc872833b089e19125eec059060219ac333864d17b90f2629a866d0cce09240ba8eb51aa20f242d24dd59096019c29f8059031e47742aa8dd500fe14fc33586670d7e0a1487287b30676159431685111ba63b3a6ead1dd0aaa155c33586671cbe193472d8dd384923a0a5eece831d89212e03381ab026e3a123e4c247071114a633682c7057a19a42ab91a70412172a132d1830a0a07aa033c1b30ad2019a131cbdd184a0a345f5406782ca14a46ea80671ba6098c336866b23ba142c1328e23006e1f241b68e470bbe39923e4c66b0cd2212c6ed8e5f1f261c5414284e484cb099401b83631c4e1f2416182bd04fe19a42b7898d0c56249a3e4cdf30a961f2476b81f90ba63b22713c66b0cd2212e320811f0c85099633586691bae152c1328e3d0c82190c227846b04b647cc8989155213109966eb854b057a0b0c3128f9304ca09fc38a875f0cd2251c02d86291c820d2c1b385df1c4d)))) (q (q (ReplayFast.packedGroup 6 0x19e48e8da9108d017e2ef9106808700f402f85df0085017e1888313220d010e189831121bd00f61898311007a3bec783835f1e2100f61898311007a0d9c1b68fbe807b0c4c1888fc906c63f72019c07f062600f4033836d026a0d7c1b5807d1e1e3c242e985d91e1a3c2c28c80331dd6010c0eb90e30e0a45e2019c5190ae20c4c1b6836b06be3c240d381ab1dde49742a2805f1dc200cc3db87a9237204b47734033862600cc0658edc80bf017c0c6407d807a01fc033835f06da0c4c7834067807a068c03381a300fe0c4c188811302e23c4c03e83631e2e174c78a80cb16ba3b8a03ec09507861bcc3f186e70b02446c2fc81a305be0c4c00e83150622009c7f28f050ba640143398fe1136e01f44888d430f0a02bc94a81751f3e06a4088417186de346a089c1a302261bdc440896905d6034c058878f02ad057614892868227044c142807c80cf0c4426d879d0dd6408c14286a70786446c3738039012a14742c083cf00ce1d643588171000a180c480817503b622aa01ec1a306220c047e883131f7a01fc01e809501960f0c77c8f550dd60da43ce8fcb09b6174c5ae8fce807b0c440d183011fa20c4c7de807f0a0613f427a83070a0e3cfc77c805b06d23f2c2e985d91f9e3f342a18571007a076c7ce81a7000a07a40ae851b02e21e4438084db0d421e742fd8d0e860301fc189831106020d247e0834b86e23bda1a4c1a306020c441898fc71dee17642e98fc50696032c1a4434b86220c4c7e18f3d079e0ecc0ed929511561c1c7cd434986020c4c1888fc70ba63f140d180d31ea602541f08348860301fc18883671e0601fc1b2836706223bf403f81a306ce0c442e985d91e020f6c180809506930f0c375879d1352135c261887086030c4477f83cf1db60ecc4c7424ba3821d320d1c301034626dc188831706920d2c4cb84b3049604cc225434b8692068c28184fd09ea141c1a586e70f0a19cc2c0879112220d760688bfa86970c040d189b705be140c27e84f50a0e1f843f186b90e9e0f143c8888112d24a1c8de8291127a2444170918e8693068c18089b705be19bc28184fd09ea00ac011801d0a0e009c2fc861b223603f414c87e10fc61ae43a7840712d2264c8de83c5127a1e4419dc22505c2488a194d05d07890c0e14a90c48347101c068830107ee008c0258303097e13643cd879d203e408c33990230dce160437583c30d4e0b7c337865f06220ca443a885b1da2068c09b912686531bac09e830721ae0cec0ab80b906510cee17c82f105d625e4492894f11f223443349033078a2282194c15501aa077c192c16102c61c9a181c2df060e1fec438895309863e2417584d90f361e743d3901f0dd61d3c80986a707860c1402e80d51b2a077a180c3f705be0c0426d8d590f390c061808e0707ee0b7c28184fd09ea00ac011801d0a0e009c48880d1080e264c4d48399060616042c287912366238419287d720090c9680f90d711010c0e1db86e686030fdc03f831b02261e7426d8407132d092e18883172116042412542858dd6408c1e183b50dcd092e2598d8a80ff092c03f826586260c4489d424b881201fa123c4c3097e21c2118c60109a5081e189831108120e3a03ec9b7132e12cc03e41e185da0c120d2c2df0dd6408c67a83c283471bac81186c70d4d063e25f84d6826b0ec41d788ac82271bac81186a7084e446a084c5f901ca1f4a03fc07f12fa04244c384d70f3a1bac81186a707860f1488d86e701ca025445285f90b02180c8d088fc80ff01fc084c987097e260203fc07f0622261c6d884d680ff261c1fb831109b6134c3ce85f90dd6408c35383c30dce039404a858107a618044c1407d862a0c4493983cd0b0201ee04a88ac80cf109c19440658a361192027c5db03d1013602b803500f9010630a918e807b076c1ec403785be410c37340338766076c8bc4031a0ea1352000c04100620d748a78031000201040d38d051c9e0dc41b78e471c9600cc7114031809a01040d38001006e393c01e8e470062013c2198e56809f175c732403782ca010404385330abe013401e8031034a069c027806500ce01040d381a5006200f40b280870a6601342af804f062600dc6d5805700f61b0483c8ea71b1a04cc742406780e601fc6cf805700ce370470888971c0901fe329807f050a1ecc6e08ec5112e3a42027c04f00cb39ac70186531cf1013e3858e851f0e3812026c04d000201040d281a702ca388c6fd8e2f010e14cc027404d800201040d281a702ca14d48ee80870aba37fc0328e4e807b000402081a5034e05940268533010e37fc727803d1c4647742ae80658ca2397a01ec1650082013429980870002019472981a71c9e00c43368667007a0ea41d885a503c234f201ec513006e00f2032c041034e00040b2804d0a66021c1fb866d095a19ac24d858100ca0f2c1c88e23075e25f488185e480cb00c4020800102ca01342998087034e393c8ee8537251d01360188041034e059402680650212157c04391dd0a1a044c8158e2f1b5600dc1d78057115d044e039855f1eb60fdc2af80731f1504260328581009a00c40008041034a069c6ff81131c9d0196032804d006201040d281090a5e3834089cf8f23ad04260328001008206940b291ed010f19b43358313224101960008041034e19b433581651c9e3a7c189855f010d) (ReplayFast.packedGroup 6 0x211a18ac4c1048f130c44641a980020b1c15a81e6828b0c4c18881451e260d840c7c3691df1051618983111f7a05c47ef407f837e009e17f84b8804702c41fb8f88803b13d40d481450d360f6c00e8495249a235c4c790d710d9007634d83db003a009c03f907b0b3602bc011407f931e0acc03f4023931e008c025807f897e01fc334903d09a221b44c882eb02ae435c2df80b111ae13944944145835201fc0a282d100660c54188899f031e1e74375814d012a091c20383cc848f0514019807f05a206a44cf818f0f4e1d3c8de837b089e12cc132898b090e00f20c7c18f063906a603f814505a200cc0d4824706f646f43a6877b09560c72123c07f028a0b4428283b1048e0de21d8c69b03520ea40a284f50762140c86c84e71166417c3ce450380fe13d40a282d1035214141d891bd1136091e1e286eb0f3a091a1d8c2e30d36166c83d8495249a140c1d845058e9a1dec12345038d36493486c89a311b6435c43d43b189fa008c84885fc835301fc0a282d104c21e743d386eb0f021d3c80a814d078a46f4072809503521a6c1bc877d05c60ec42cd8bfa8763226c4588225052a102c12985f904ca10a418d88a486f31a6c1bc889905224a1c426437985ca109c2cd8e931d6d06a603f814505a246f401988c3128206a448b8291250e0d220d4c2e1044a0a54911414580fe051441a82610f3a1e9c811874f0762210416980c10ce633bc8de882f102a17e440d80fd231e0de417081a9104d0ec60a2883504c21e9c3a7879d097a13d403f869b07b6209c415839907620a8414f82cd0e822054205877d105d0ec640291bd10360bac0ab8155250e435c058810305123724407414580fe051440d850510821a6c281874d0ef60ec426b450586220b4c8de8749204614120a2c4d106260c5c0a24505818219cc677882f102a17e424085b68a0713f401184d121b2493440d9091237a0b3416788150bfa202227ad01f0f36091a273d0d913462644255c4bf07df0fec26c437b86260c5c4e5894109a2051608f8144848f091c26b431d905600cc4d5407f863a10244a4803d10d201fc1bd89710d3614143be84d1090d01fe434831d0812252401e84f500fe121c268850480ff0c742048949007a12044b0831d081225244a9834111f221a4203894f073212fc03f84d508661e6c492901f20fa435c1f783f111a2169c67343498956201218ec869063a0dec4b8431d863a254c34d83db05c6253c282849520f616042cd88a109ce208a18ec34900fe140c1ed894f09ea254c28284d104ca0c72282c953097e01fc92688d10d7a435a18ec949073204fc25f87f706260c1c1888961068239147de831d02663d8c26a879b025a41f43bb8f051ee20fc406e8057218e1152281c95300fe25c447c84bf09d513d647c8953097e01fc34d897109d7180c16c9087209113962e2925a86f30c4418b84b3089501fe1bc83db1046254c4b883fd00fd12ae019888686f30de44a74451812a457a215c6052075109e172859b0cf9044e17291ee8057044c01583db880e0c0625b830080570f6c4b48427005600742158911052211444db8eb70202181409b8f6088a3044c41d8969084e007401580270046264c215891105220f6c1898481090a27144c3845105ca22ec05789a9013e0d0479981311e4d11461ed8485022612d441d896905a2109c0a586eb0e9210ac4888dfd13b21a6c148867f08721142215c113095610ac4db849b81fa126a215c83b084e25a4168801d0056009c011899302961bac3a486ed0f061ba480d81130a0613f427a850709ca1e442cd8265130e0c6c218842b0bf2122433e869b13b20bb48c8922a89cb20ec00e802b004e008c4c983db039602bc04f84270622139418d8265130d13960998f2489bf36a4901842c89bb0a4430182d30ce6418c3f182a30da512e62e2820e895b40bc943443785da10da255c2e302251196171825288a30c4c09b8311130e12ac440812d0902126c4e28911086624f44d483411f563ec492e8faf019e17546e48f4f1f6607f4470442792d220ec01989d507b604dc09680e5084e0a441478911127a0b8c228442788ca261c4b4883b0066275444082eb05a20f6c09b80e506260c4418b928722121d2c35a8427136e12d422585f90cba12ae778836906de3eaa213c88112d220ec16892870e961ad43a3901f007211944c382eb07b604dc09687ff060e03a421389d9099e202c0aa805d010a44fc6ee449b86220c5c30a84b50895109e1898311062e108424384d108fa189432d86591de20da42138faa88cb25a441d803313aa220417582d107b604dc09680e5090612144e289b701de24441718465250e1d1c3a5901f20361ad42df91ff127a276411282fd04a6472c2fc8e7088cb0b8c147893d08a30894143824f11c205d410a88ba84cb10241324437859a37d46fe443384420a34316827088270c5418885a3015641aa1edc03d040e261a1ecc311062e0f2e25a8444825f04bc20943c9a082052a1dbc3fb24a90ec625f882a875f0bdc23443a785da062a1cfc103070b189423c437b8066208a1bcc3fb12a50d2601e820712910c0618a831124a50a168ff868b11b616cc4d141a98f0a20220d1c98b006620920c6d0550181044e41d803313a9017e28d91c8808707547a0403d86220c4c02190d300be00f203ecebf0fc1)) (q (ReplayFast.packedGroup 6 0xa12007cd2900a63abc0078167009a399404380011ba2387c01a86531da614c4720836f0a563b041ce811f1b6a015c0324053801e0134732855f00a60af41618e9b0caa0d64140404d803a003c0b38e1f0002374433682c70cd60ad4161804d1d5e154c28585250a4e148c8568ed304d63b040f3823903ae2cc2026c33f001e387c0008dd11a5200d433584a3057a19a416184a906d2145402c8db50502013436090a90f9e081c0b94059801e09ec8f4400f84b6387c0008dd11a5200d415e8669058637dc13f827d06a63994898870f2152003c7698e9b040e11ac0b9916b0a2a3aba029ce1f000237446948035057a19a4161805304b601640378df704fa048c0388e6522621c3c854800f1da63a6c8b582071b0e3aba037c19700a5016615e82c31c91014e70f8d290cda19ac25184a900a601cc0378e651b6a016476b847d04ce115c61b819b04d60da413b85271d5d016633586691a75014e0298ed701020164732408180a63b5c6fb8e1f0cda19a42a580810e2a023c8dc81f11b6a01a46bd820123be3b2a040cdf70a96014c76b8e1f0002374469480350cd619a43ab8e9b01023b4c00787010f52023c8dc8db500d211ac6bd864b0402155476540818cce19a46ad91571a0e108472081291d5d014e70f80011ba234a401a8df700a611bc0404247800219ac15a8667058614941238d90850b449421c824e840f00046e88667045e08e411b8ed31e3e3662022c01d05f606fc11290330fb2050c1628045005a403c6e141a3857e0ac4127406783aa0cb2025c01d014a422201fc01d0a5e2da201ec01d007e012a019cda9151d00ae14e8304803b00ac00e83130c4a0c74180802b00ce00cc01e8ec705da40d4081831509ae1e9c3a787a10ec61e74375879b203611a409f82070cc218ac0d183171036249c273892b202a143c1fe83e707da19443bb842306e5068e142831d060200ac0338ec705da40d418a84d70f3a1bac3cd901b00ba11a4227830706920b4480a814d01aa00e404281fd022a1fcc89f403d850a081c24080fd007a0f640d140338c4a00cc10380670c56249c1bd88f080670c74103806700660e2c1ed898106f6240a1edca01203a435a1c5c20711aa0dec4654033863a081c180806705da00ac019898111fa0b342348ec707c245da019c285023e0c74180802b00660dec48183fd1f1202c46e6437b80560c0403382cd052245dc25c83fd10550c7614282070602019c176802b10d609cc0c5879b0c4a0c7480d811f10e20ff45008853062e462c42d4317852a46da142c20700ce00ac180828510d621ec21b919f007a216c443849b090d0a16142831380ce00ac1d38300850b0c4c01580670602467c4e5837b05da0c5426b8ec7206a1e6c058810320360a1417d83da862718a40334311851236ea103c30100ce0bb40158661062a0c4c18884090716081c242818b09ae11a418b879b027e40d4763841307ce0f841f681330eee3ef47b18453084626c2209c0670c52268a1c5c40906260c44241838e863b019c3158860862f019c314887a80cf0c7429e888d00560c541808311062e019c25a8485088a211c07e82d1123a0a4428d40678a7a0c04446802b108e019c76384fd080a104c058879d01a6231c375845080cf0c0442382d10a7a00ac44682eb206a3b1c27e810301621e743d386eb0e9e019c80a814d0a224a1c0728095051204e4069838b0ae514f64c689ad007a04dc0968301111a0bac015831507fa136c3cd87a7108e407c3a782d121ae055c8de88eb016237244a345398e9e14de16891bc8a530d047f1451d8c5248aa289c0cf2449141e1129085034e0942180c02b060200744bc430190d20c04283879b20360d5c10384830c522582283c68509fa00aa180c02b0a3a25e44a4803d0a0e12044b086290602062a283c8230a3a25e42608949007a256409b926d09ae24943cd879d20361bac28382fb0a25141e6d4886911f2089446e44a58c4a129227ec31509ad12e613990d10a1d0f6e3d3874f0f3a1bac3cd901b0066423427e85070c820f6c25c8511041e0bb491582bf06f60a0414483050a1e0b3c404451d803a00aa28dc24b250d0e7e80f901b20260e7c91545199d8e07f4234451392a62804468450f85a20782286c4d123e913d68858f9689cf26fc7cb89308697180c26943499056211c500880e84cb0d941a54145a0aa1e12019c02b006605142d383488067051401985a709ea21c41fd886c848f47c4127414584ca091c00e898d006626841ff8313062205142e98fd11fca0d8c78b4247803a1434123801d0066143427385d10a1e1e74375851112f2211c1688cdb029914464d088c7078a211a287c3f709b114361fb85a71de60fdc2d390fd10d1139e1fb801d0b4e139c4bc83010a3d139e2d3801d07ee43f448e82cd0522461c943888c80cf019c4df43498a3e0bb4180c2f910d100ce1ed801d0066169c18e851f05f20d22019c31107ee0c0401983cf2362139c41583fd04ca2092273c095003a169c2734033806616742c083f7060200742d388471082202440282dd0a0b3ab492145038d6619d2019c3f7060200742d3803313b6221c27ac2f908d1139e1a4831d248600cc3f488c30dd6457a25cc82311420f144a743b18162213a1bdc9350c5618b44e74379812a05221b0c2db03b6053218ec9db0066) (q (ReplayFast.packedGroup 6 0x16040b481650b3613fc0b588e5115a02540f282e1003612b4428416b8b3613fc174862082cf0a24369415b8042056c2cd80950b0225b4456881e82b700840b4816503ca008440f858105ca25b4456802905c223d437387e10d721a9c2ce894d013213dc0738039119e142430d86030ff2059c0ad8165043a419c0d78721052e1764352892103123ea2014c02102d621940b3816902ca078c01481e483c7059440f86c70b0202540f188ad1a6225b2363c86502ce4384014c2ad19ee00a44ba46bf903e16961e186f30fc619ca0b5c02102ca05ac2bc80290b4a1886310828920cd18861688165060a1d2472689d10e0e220a0b5c16902ce05ac40084ff20ce0a6433382e50512204487082cd0b0217d4001884305970bfc1654609819607922fac6bf250d0df61be880a8b1f0a2c1108e7a8053059c0b480288af30b9469843498262402a080c5d10419006e00d88f480530bfc363401b922613fc00d86cd11da0b9c2bc401b89fe006c210890d122600a430482eb06920a2408090970b1d0d2648684ff0036108448980290c120bac2bc410182d60a2432783a709262462014c7f502b61f4c67787d7203e215c17584c302ae404c02e80d50691006e2fa801b121a244c67787e10ef6135c2618856803700a400d810109fe17d427b85090c420a4436d89b9095a21ca36dc0ef1ec204dc7b3457985a2059418281cd006e44243a481db1c9a15e2366c291051e23b228ac2930a2909461288109049d1afe3a3901f2036196a358c28b0c870b4c36d904889ff13fc40b82e7051e1afc321883d09fe205c1698165237a1d248118cef0ce617e466f88108d1718043e64643853213fc40b883d05a6204433987e30b6f1d3c8de44ad85a60a44256867289ff200441e9067052a20442db828905a64a1c9008748870341c413041cd9a8a0c12010c38120ce13dc28480210532186a010d067052e190c0e6838120ce13fc85380210d1519660878d2c80430b440148021024a1b34144816702ca04dc0d785630d62217443b862d0cb11ac635e89c10d6224e235ec2d10e0d1ac6316810f1ee51a2e400881710620a6421988108c870e0432190668cb7202c6ba92428c8713fc27b8167004214240b28297053204ac09b81310c3e12d420a8445254a13fc28491f50cb611e20e6c38120ce13fc27b8167004214240b2889f103e219409e82db052e0a6409581370262248447a861f12ca10cc25a84c312ba1054222868b039a134435e41cd924213fc284816512ea190c3159119039a3e62345c96512421a6c34543818702419c1448297053204dc09886b08d9312dc8c446b18d9a1b2436686b10e0a215c380890c8e0b1b34384881710ba24e418287490e9a1bac3bd8da904c21c14496470984421c24400887d1d6221cc18284b5088e1d3420a877b04c221da384c22108661c2438088368e133ac438289b30e0f130c18291090e8e1d3404a901f0ef6055c26c80b107ee034a382c4b5088e10544e0870189861b7e12583048d9b0bac173885c8d931ac4182874920461b2444a8807208e22fa364c3050e9a1dec3a486eb0d92274441e891304c20e0c6d489c7133633c44dc46c9860a1d2481186c90ce62042364c3050e921bac1b080368d8f171410546bf905a3edc41e4381a0ce0e0443246bda54a47d21c0c28902ce006c0b28297053204ac09b8131124206bc47a881f044210cc758895d12aa10542248f7d088e0e048d646b1859a0b3c44a468ba4da25d232dc4d10c85196632d87d10e9e46f4943885c8cab3624287464d83fa07e47a5464b83720b5488c46098c06215a201c4030e2517d62fa89130c0a26e22fac6030c0224122dbc603107907567bf81d51e71169617582ed1111163e27f81670a1205ac13e828305fa19022c4d09f08f115e644a8603117d15c626184cf099a33222b2c2ad04f9156e2c4855b0d2e1254250907b056215fa2adc2ad057241ec2a5c4990afd151e15a86de8a8b18e421c4543851639fa29fc177035914f62e286988a7718548d74515832242d214ec20f053a0822288c10f051a18b4178902c8a171b340aa4503844a0a5412944fd8cbe1d02273c4130dd1137e0e3858e8953408486b44a386360ef224dc5250e6911be31c8633011d11ae378850e807f06fc8468209209a00fc0f243c985a20f24287443989a21a42211c6eb20461a9c81b90488827407c86b43d9a2ce435a1c5c0ef09bd0dee2aa907b0af2048a1b4c06d21410d662bc8557011d0d4e06d825d078e1b9408a434d879e0e2400243498fae1f8480f86b902ae077e35381df07850cb608b811b00950c762619038803b00748144315803a428a189c01d11b10c1e00e87788603007438642c3803a1dca061c01d01850af600e8798856b0074384408d803a023214ec01d16d10a1600e923084f7007429d40fb803a03ea13bc01d24e109ae00e834c848f00749424239803a49ba103c01d2441080600e911282e700748814129803a4352091c01d2195023e00e850a805b007401640878982140a040cb1d166a02ec541407388161822037d01b140101961458da680b31874891844480af2cdc517809f1805014e00e90671a2501367c88748801f447c74d8137001e387c0268d071dae193c76982471d35013670f80010cd60ad4333866905863abc32991e91d363b4c3218d5b09de) (ReplayFast.packedGroup 6 0x243c1718225052a167c374877f029610a407285f90a05167e264830f0616407c3c481550cf211622bdc2a5061e0e2a138c9670476274c0f689c30af6167c49d862d0d361df4487822104e221fa2cfc9a70476274c0f689c3098a0c3c185859f203e1e2422c887f0c4a435c46f869b0111167e11d89d3096a1ba4152823b13a61a6c08988b9042a0f1446f8995249a171492d80c71ad216640258407114d15ee148828f121e010449d43bd85a2043c264850a86f70bf431a869886b3027c175910883db08ec4e9869b03d90aee20d879283db07b4268869508720bfc4b388df06b216f415d43598476274c10a842711710aee15d89b5054a07b44b390d9127610e411d89d30bf2150c48785c104710aee0f684d10d2a0aec15684390476274c33483090616105425a867f20f612c4308860b06b21f348be42138af641ea0f6c63d127618cc31c823b13a60a94184830d042626d40f691170b7a11bc2cf890f05c6349411c837b117219f425b82db0b02265404f83bd23361db22cfc2a505ae0884302828d01de1e1c408455b84420a3475841ed854a084c4da863d127608ec4e9896705a2201c173855b093212dc4ca853722120e0c3a4809511721bac6d4814b121e03940f681c30b2215fa0f6c2e50c7211bc11c85a1030607b22adc23b13a6259c4038213136a18f449d86390ab611bc17382a50a6e1d243758da9121e0c542cf85a10d99156e11d855b13a51b3645c8383132914262de855a842718f449d823b13a613444b382e7100e12d420a86330c720a9443f821306f6445c15982e524f622e4091846f070619ec2cf89948427189431e893b0476274c4b38807054a0b449438747203e0b9c25a89a7099a435c0ab88df01620bfc29d9225121e22e43268383030e2654109850905621b3211dc87f134e259c15282df0cbe04f4187830d099a1ddc3a086e90e8e1f5c37b90e70d4e435c04a88df19de4a1c33a823b0b020d8448791b3117120461528309061e03bc217480f880a35c21bdc68f06f5203620380d29013132c4d3480785120a3c148893b1a6e243a402c5c10a89200e25f886e90031a6c86c47ff851e0a44499804112111fee31e853c8fa30c3c186813f09864662152c8390fa2130415288028fa31f4441047f59cc6119c74c47d19072211440187f5106613443e8883f0d364934406882910721fe605d8ec68fa3130c3e847f785a646f23fac821107212f440186ff10320a9442282fd05d60c3c185903509ae0a7c081879b05121e2475d86250fe90a9633082a48feb472c14888128fe70a4448747d1827e0c34187865f23311f3e4de87c3897a0c2418784d70f860a7c3ce864f20d91f3621a8fc6854b0c3c186813f23310a7e187830d09ae0a943cd82a1053e1dda1c0c3810ce511062d1904b088246c2152c30f061a1b7c15282a723311f262e28e248f870c3c1858ebb20ea09823d9d24307c2202a3d8c3a100c51ebe07d802d06661112008c0110016001c07890af00ed1d76866845a871718141c54493844a0a54249444386561d742fc85b90886160403d90da8f530a3c7db47998e821fa48ff47958bf219d42c085b88f234044091478f85a64a1a3c6c63d08f11de630090ef01811bfe187830b021e116c3c686ff0b7d1dd637b90d68ee705e42b581b48ec30bec0c8820b0bea0afc14488e68db71b6c4f0437da03e406c1be4465844a11920dec161039e06f23afc2fb21f5051e69781468acf159c1ca475d89661f4c88d80e50fc233ec8ad475ba3c63e5a3acc4c109862c3a3abc5b30a3d1afe1109238807f0bfc830401b803600fa336c01b0cd913fe00d84fe8a13006c28445478036151a196c01b06590d6600d835888df006c237437b80360dea022c01b0089012e00d804a803b006c00e431580360c52180c01b06010ad600d82b48b6b006c35f428580360a1213dc01b04f503ee00d80fa84ef006c13b426b803609aa123c01b048d08e600d8238840f006c103412980361e52091c01b0251023e00d812280c7006c047402d803600b2010c0630b69006e00d80208ea712fc1fe84ea8e971ae40a6401b8396006a385d01b203e133c38581548e43421c914471585c24092389cfed22d91c3e7cb86f10a6d1c3680f901b1b061c2e90b83568e13035402e869e8daf017404286d68e0b08ac92445238a4a148c33d470181aa099c08a46db93e648a44f6466d8282081c162417385f619ac846866d037e08240b98597035100fe17d81bf0412067433382e5007e081c0a08dbc807f0b9433382fb037e0b1485c803e8da70a4436f465981de0f222d2c4d10b491936166864c880712cc201453b890214ea28ec2f10cb110ae260851c86d703bc215417186d605c22d2c11f1c8515b62b685a48ab71a6c2ad453d85fe14f2020c2e300811b3625b91708d8f149489242bd85720af235fc667168119361458e60847b0b5c11e424581f20912310c13722b9169614c85ae858f0a6459142bd858e0af2284c4d1217e137c23744ff89a211bc34a44f787fa136a10ec22d0bed078e26d90c122d906266dd874682d71a6c340416988261e6a0b2c2e50b46409a0adc0ab16c900a63268f5d03ee3e9a00dc029004205a40b2815b21c207a480b82e5012a006c0b586bf12d905ae00d809502d60ba427f8291221105ae27f85a511c9056e014802102b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c48a5487f89262b1a43ec2ed05ce2b4a43dc48909ad21e618c83ce90ef0b9c1748b9890eb12dc18a4873897e0e346d447bd897e0e641fd83f08da31b443de85868b6b0a3c884407d80fa3fea109c2130b6921c6268853c8ff713443fd486f95b62ac46d489e490db36a45f7447788ee11cc08e90c2815b0ccc05683ce90d731fc5fc8da914ad21a68de8a4490cf0efc0f448658ade1f9a430c56b0bc9205e37b901f0e8e205a42fc2ad2349173614c85cc859719a40df82ca90bb0bac8b4485b8ade17ac34785e490b3130c7c148578bae4362429caa501822aaa428c175202d21362618af2909712fc33c4847a2522fdc3008bf0908b0bb43cd888f0f4d1d5e1fd87569087180c3584841892e46d241fc3fb1f1110b6300842c831f3c4c0b8818f1f79158619891a886a3453c8d3906083370d440cd85608bef106c2fb483d9f2e30a241dc11f062d20e614c817524ad01961668064906f1e9c3a791689057047441548358b364132419c2cd0da520c69368c30905f06fc0f2482d890623ea415c119005920a61a7838e904f0fec412d10b1401208e15a8088833b06748284821822a207e89980128b2316842c880629037362429b4819990a18ac616481785a636549434815850a178a409c2d70299204618d83b89013435c63848078c06180460b47f38ad64a2a355c4c30fe513b635584ec9007121422147ff8dd640623fad04720de435a3f9c4bf160119ae33590b88fa3038c01641bd94f228045354007800e06f2384c0070e111b5e00386d683bf001c0ef46af800e1aba009c00700251a7e003869e89db001c27647ab800e1eaa350c0070d411aae00386aa8d4b001c35247cfa03e435c65647cd863210a23e1c59d0f751e562d38d6e8f0f1e54824477f899a33023b6c5f919dd1c8e26083fb07e70e6486b80bb0b660fca37fc7490a6d09461708175044a094233cc6b3200919461fd85b321f9167e1c683c486131e743759023061115f693090d68af70a3c36f4539a0e60fba298c5f91ef909a617c8661027e407c80d82690d8911960c882910be90c3e112829311cd0c361698fa50de246f20d4c1bf05f640cc67b87230352067c14242a59b060a94405430b8dd21f5c184c3610dcd09d617c910904ea439a159c2b911b90a96003860300ba411c3e987e101aa03ac35c81150786452437242a18d36044a14fc4b300960ccc8ad4267812a44220f6d0d1237900c6374879b0fae0f0c67a84d8800f0a9400381ed027a0c3c186826710f200c4442865f10064662133c2a5000e219c168859f111607b409e830f06160c3425e826123320a7c3cd87a7054e0a243c4874f08b63aec081862504ce217c17e91cb1bf22162018c0070b3e222c34d800703da00c440184d68063001c433859f1116436442f82a5002314e43d3400783da1f4432f800712de0a940f687d10cbe001c00882a10986135c3ce86eb02960394153903502060a7c144814d1b361b344c4809501621e843b18309061604e4069848107ee2724018865106e5004615281ed0fa20a8426184d70f3a1bac0a68095054e366c058865f000e004446083c5101a2672008c2a503da1f4415084c309ae1e74375814b01ca001c32f89bb0af624543c0830f061210a42fc8011053e0a240ba82548023001c0f687d10cbe25ba003c011000e12040038011054a07b43e882a10986135c3ce86eb029603942cf82b30f4e1d3c1538415096a111c30a891b1bf225da159c007002207b43e8869b09023a62005c4d1082a12d4333867b20f6184415682b309fe15f434b400783da001c15087d0800f0a940f684c309ae1e74375814b01ca001c34d800a866b120c1df400b83da0a9426b87a70e9e1e743c0859f06120c3c4bb89bd0af610a448d85f905c6140c29b8944800f004422781ed09860a9418587d109ae3a643fa82a705421e7476a90350dd6052c0058007026e3874693870108f617b211dc2e5017a0cd482b85310cf900460f684c3054a0c2418780110fa2135c150879d0f4e1bac3c0874f0296039433c86ff0476257c4d7829f237a10a414489330bf2119237fc2a503da1f4415084c309ae1e74375814b01ca0a9c81a81030f4e1d3c3c0879b0f120c3c18586ff1d7618943b68957125e0a7c6fc82fd0512472c483476d83da0c2418787c30af610a449188f70bf20b8c281467983da167c4bb87cf139900460f684c30022257c3ff829e802310840f684c3054a0c3c18586ff04c21f443cd879d0f4e0a9c15087890dd61d3c75d814b0cf2248c1828df90c9e23bc00886151a3919e60f684c30dfe0a943e882a7054209843d3874f0cf21e74375814b01ca0c2c187879b0f123aec81a8103052e189418582830d9a0e7434d8e628d9b121409c46798b3e25dc4a28df90082246a2cfc1ed09820a94187830d0cc204f48cc403183da12f401844d5896a048c33d403183da0c3c18580311d7511ae1fe84d4847726bc2bd890883db07b44eb8809047509c6828826b229d08ee11d828912ce07b44eb82a504e21d1c287427183da275c33082a5027a0c3c1868776847707b44eb823b11be21fc1ed89a6847708ec49d887f0322259c0f689d7054a0b4447385f5044a1fca11dc96703da275c152828f0c5611ac91541ed92ce0a9413889b503da270c11d89d306120c3c168887f05d6147449d82fd0af6) (ReplayFast.packedGroup 6 0x264c13b48058d36201247dc46f1059201640288fa8dff085454945c9852213be1c18a1e89db142434d84ef0c4618ec27645c7980e36a465a449da1ae32ba193c215178103ce14c832701e62432161c4cf05a20bb428791090a160f243a3809d01aa407c36b81568567107419341e785a205840b189370e4e1bfa0c1c2bf0565023617281bf03ce413417f86690fb2060c04685c90b8e0b0c24e8314935f0b5c6ec49ad85ae3a3c3028d8e9213320441cce8f24060daa29fc1911ad2242414b80c7018a14fc016468386e641a4747458f85ca1a0a193c1bf064d0dce077858e80ef0dcc02d86a500ed03e607980f90059163e302858e8b23040c67f4327907213d2180c1bf05fe0b9400d80cb018e0c9c82681e50cd61644180819f007d002e2408415001526ae14b8dc893530b344d3c2911e911d460f7875123e90aee23782ba914305d414c88a093470a3c1c149a1858e00b20f7c48103dd267e5548bc9171a0a446d4904121d117b635286c10bd92676079802c93372d5404f8a52932f0a3c1de4995a50e0c141748aa893270ad48ca499188160e2a36ec6dd01e1263e0b081630d891c4e6668da918350b6630182d90e2514a63148528931b0dac9018f808ecb039487b442d881610b2251c40b0eca40121eac31b1aaa128a009c3d500250636176818d23fd262e262925090230e641fc881093131fa439c868d03f209ba357c73b1edd0f7e35783de930f063490a47f18a9e178a0d4c2e1035100ae26782eb0c560a3c226922b01621fac3f8820d0e761d3c0c3802b04dd108e16f84229133160401b410982ea40fc44c8109034526161be86e893070bb4884809d0132143c1e48747203e406c4b7cd0312dd0da61b4913486230f1437482ed06220e0a4c0c27720f51e66330840b0f3125f62d485ad07c2103418f83b892f338cc70d4977878a34e48ff45238d36148a4bac2d7223125c615a869892df360c405835701aa02dc3158820903718ac40d45578162342a1b4c3690aae25b68a7820c92d303540ef496785121e3a46dc6030522073233fc51d18c9151e17388f689df1a6c284867f068b13bc1a244ed8c6a0ad413b88da868b17042a3434386860d142764965974a280463149618dd60d82478c8f11499148e28485c5249a208c24a85930a46178a4afc4bf21a20fba341c1e71b721a0a4aec5bf167d256633482ff0fb206fc1708027241a031433682070d9e0c1a445c3fb1115255e05d8c709277071449d4955952e08545564953858a40ca129c2bf0562094a4a7cb27078a287213cc2791a062a6a4a6c5e90bca166c34e41bd9a0606f24a4c62921f1224618582d3112209a40e886e6909b12fc426494785da0bac57e46f18de246f2152d0470fae407c152400b896a4a040054945940614dc5a1494182f606d249ed0bf1b8a08322e1c5c31ac124ee17d9104927323ac26b4935818a031c0164933818e064c1064931832244540af492f93f61e14522492d80ca278a495c69b111124a6255892793d62c141948a8c924b1344237853c91df0bb41c1412191de295a06fc66705f606fc17288350036029c05180c7005a037c09049238036032c41a403185be00c2338c6030ce1248686b8c14923b0bdc3308ea892370dc432e4919897e245e16e86788a7312fc29c4915897e130458347198b2e1c62200c0d10bd5086606c821908021c7a489c3c5163d1c1652383c5169111ce3828472922329c486b89f48f2708e43c943eb87d6004a1dec2f10779243e32f813a90c3165c43048958d362252486c2e1244d21f6175887c906b0b9441a4909837e057a28ac2fb0a29073616881cc8a170bac285439f89820e7a283c2930a0d01161708044920f0b942cd8682920b0ba41758aa092070ba417682eb15591bc63788f96920302ec6cd48fb8d36142447d48fd85a61b7a47dc2e30cfe08e424b867d0b2609dc237879291f30b4c1688a6691ef0b4436f48f591ea318c1fe8c5491eb0ffc1fd8c5691e30f145a7467f85c608e433f48ef878a2d62190cc6d07b6318a18fc321063e13b2088c59b044a21440ba82930572070c08882810c7e08e2476c4bf15451b7636e801291d712fc2618ad891170bd444548e78c5605ba472c2e707052386510878513ed237e14487fe91bb44f452a48db85c6184c33e48d9a236027406c80f10bf61b8637083de91af030446ad071095513d6103903e874b130427a41c9874a0722447d045111e44aa468cdc70299233e3ce87ffa0461ffa465c5cb1c2d231e16f86788fff47ec3ff48c38c6e38b21bfd0ab06fe079a222c4b306621112460c59d1be122fe2b580628aab41642aa9152917741ec33e84b524d122e641581389157067c455478d823e1e32459c2f110b10f2e20a83ca91630afc0718200915f134467548ad83d617940e191de915718fc14148a582ea22860d1903e913f12d42c886830afe048a20dc2bf03860a0431b8062843b106c10e47059ebe11d203ac19700e904860908704843b18dc10e45d38ba606ca44dc6731619152e0bc81ae8283070c2a540df8282037a44cc1750f2e40fa297d083223a11e20f2c1eb0a5e079244ac50908de018c2e08438911f0b6416b8a54911b0cfc1c7488b8176216229dc4b50a752226268924c910f03f46b9488585a2220e25f857a9103070c2c5466585c21992038c41508e6)) (q (ReplayFast.packedGroup 6 0xba42cd813f04ea109c69285f914da0e6426680bb03fe290c3e3845d14ea201453e85b30c5628043b887eb07ee1ad432b85ea88bb1174866825683ff0e643ea8a7305d2166c276829514fa09142d9833d14021e643b887ed14ea0fdc1fc86b714ba0fd4241888c82c708bc01781631c6207fc08984b508fa139c1b984bb16310dce08984b5045e109c00b82e50b362b3c58583730d061ccc04a876b03d207ac1b58533057213fc58844e7884e17e408984b50b36139c5e4855b1739139e16684e7188e32fc86b86f70dd61cbc87392091c51139e2ad8da909ce310a23ec22f1c6211f414e89f088fb290c1108113096a287c1178427002e125424b859b05ca38c453689f1073248fc53a89930b4e133405d85f9059a10c405380a3105611f40fd84ff095314942f583f707b111f60b68179048211bc396847d20fa0cfc1fa443183d207ac0bc82b909fd09a6254899483ff08bc0b18e31005e09a40ff42c38e5e0b0c39341ff845e38c421882cd159e2aa40ff8747132912ee1178e31059a2b3c5548b0b03fe1cb41b944318d362c6218dc33f10c90b0e0db858e84d31a6c39282cd05ca166c09f829d2212265404a87470e9207a40f586eb0e5e05b40db8da90586198413481e713062e72161cc5119a238a425a85f9120d0a7609f82cd1486287c53e82210c56133c91591190fd607cc3574163845e00bc2cd829d02c6044c21384b5002e0c6c58582c321b2188c58883d5856a20e429991a28637044c24a84b5045e109c24b859b05ca22ec166831b0522386c218874707aa04dc1c34431845e10dc5e789850e250c6e11780170bf20a5c3b9861f0be2188c66888cb01de36a465486ed06361e0c2184163805e0a7434d816305870a7458c829705220b0c08f8465090204e407283c888cb196458542c3886e2c420b1c13d04b60b34172859b05d60b0c33084cf052244244ca83c90a16025404c809d0e8e039c0f5901f036e202c362805d02c61a94372843702290f561759109132a02543a3818303d50b0e34d82cd17ae0a445af8994853b27c41488a1f045e0b942cd82750226109c45d84b5002e0a7408984b514e6166c14b88cb14ba08ec18d8fac853b044c25a84270b36436431182b5025214942f5840914ba121c89a911084eb1a6c53e83db14d9081615b8159857e08a414e402f805e13bc0ac8205168a2ce43438a93051e09d45be84cf0f2a00aa13ac92b0d362ddc3be851d16e90816277802f02b2081413a82c28713339491542c3959e0a3c4728ace84eb081404f82c304ea027c1ac82e3078a1ba480f8d831016017437687830dde1da480d82eb059e0e0c1ab91ff06a6348432781b703a214ec7108c47056e0f54163856d18710d6613a8be485870814161828f06b10b0e1e286e9203e0bac628869b058508164f88a43040a0b3c3e38e36840b28cc1718a7d12561a6c2e28089011e29d4536854f0aba0e642f4820d07ee10240588a5d0a4227c20acc22f1c6205645a28a0907122df454982cd1bce00ac10285f4871324ac549843316ed05661178e3102b223bc0ac822f1c620d6458c809f045e38c45678b0304420e641e2869b249a1254044862505fe171437486ef0e6e1da47b7818704160ac4047907b0a9e16042f483f707750b0e92684bb02ae02c42e180270562023e2848089249a1254047415982b2290c4bc89f082b327c41178e3101d7290c53e822112561a6c284808914ea49340ac84950162009c2e182b1011d00be2778465005e03ac1618b39061e2a4a161c5231d660b0c1c14311862e345c9198625033e1a342d3820f24ea071c07c82390a050b0e14482fb0a460c4455e82e3044a06446b4851525160a1c1638303035a15a408d802d0c8200f40e2866a81d719842328e8b0d0e148c75981f1071222d454984cf086e386c148850b0e8e0b0c1e49109203e406c1cc80eb01ce03bc04c880b06ae1ddc02e862707d50e2623282910a463acc1c1402f88ca148c7598b19005e30840208cd1008f0a5411282fb0322145414383030c4a040c10d8cd6805f2df404f822f05221c0c14b8191251632a40d6856b0712061400a802f008e3cc476c8f2f06c60db438d8f371e663cd444b8f3a88cb3a2c2918eb30dfe27c4267846514660104539872914ea1e641cc8a6c8e530a54112811f050d06260c4830488cb1bfc4f8868708c91bfe2918a7c89df225437f8bd716521ca45ce8bd705da0a3c277472996520b3c17685c9171a0b8c02082251792287c04f88ef058e25dc5e78aa9099e0f1437486ef0dda407c80d87690f06360c405922b00ba0d4c32781d107aa2ee42b6c4090ada15bc241872892ef287c4bb8b288b930bb42e48b288dff225410a8b7d0dfe0f6c5b743538cc204fc80d86c506ae189c1a948958d36263444a8b9d165226c45c6877d100a2f245e7851d155126c650f8b9d1552027c1e286e9203e16fc5e7800b0d062f2244ac98d042a2d145048a930d36225459c877d100a2dd428e8b76912b10cc5bb800b16ea36a4374901f1b95002e284869b00151fc634d82e30a1241ec33e849504721a463f886908017002c44a84ff08de182c83b499389a2142434d86910a8a18cc23782770cfa14942f1498d8a121a6c86c84ed068a24344c98215179e2e345e4898d143d264e5048b3916ee26445ba490d8a121a6c26a81230b26) (q (ReplayFast.packedGroup 6 0x1df44028cb50a3a32e210fc049005e13b435d830f064d06b634d8cbd070629f20a3caa917ae2e7434d88050efa2f3c28e8bc8809301240758a09080e2ce45aa8291059a2a4c0a38b7d099e25e470d866b0caa35bc5a287470e92047c31285a7203e1bac4058da901622dd42408b6f08f20f6c1388b28828f1a6c36485c90bf22dd42a18991168a43645bb40eb96aa00bc5b3404980922af40248bf501d6051c20385c9184228cc0d68e311c7d06b602480eb028e101c2e484e7171a166425a81ac828f2fd40178c06809301240758e8b028e2b7c5298c2f043e101c2e48c89099e192c5d689750c56101c2cc85c9047e0744006423f899e0bc431586890fde1bf46f3880b055a02c46a785c31bc1087e024814715be03ac718821f14a631a46178221047e16041dd86bb0c56133c17883c50dd2407c80d87371aed0eee34d85090b8a13542b485e2847f08fc35d862b18d20bc45298c730732133c04f83c50dd21bbc80f901b0ed2202c34683e1077508fe00584331901087e075814700922b7c7458e31175a30bc11082f10866320400586bb099e18ac48e8988828f03ac024821f080e1724232842f1c62101c2cc85c90e7e3a2c16a81470cc2162456782210c562c0c26591190d1207443f4800d0e5e08fc32284e301ca120420a85308b13143c3a3901b203e133c32a865b0a16189469081950326040c240826b0b11051e20385c90e7e314458c899719ae43a424084150e8e15c4290901f02ae02c42e180d3012a051c0728f7d0c16048c13d84de88cb03ac024821f080e11942e4c5990d3614240b584d5055a1704349854f0bc1119610a846500922e744bc8aa888cb1c945eb421f8dda00bc57c897908661aec0058cb8840712d43574049840603ac25a85c9175a196434b85c915be080c5d6821f08ca31a200fc01f015e03ec0244687818a49d21e5c4810795119626784650789172634b8203043e03ac16a82910b92101c2cc86911d6612d414b81ad178a2aa4265850f0a161d1c081870b0456065c2b045c98d2e0a4410186870b911a5e10180eb0d2212d45eb86bb0cb316640d6c407052e06446b4928b035a15842b580150309080e07586910e4a34cc0dc821515be0a5c63980bb0b66435c6a986fb0c4a18a438e8c8119c6080a2b2c2af0ac908ae11580f5240d090e80f8d5c843f03ac529869114fa0bb44f88729042a294a10dc221135903ae10d8e3101d62fd45f28a331832087c5c68243184218ac32a8abc84871a6c4448abd0a3a306a10fc21517e903ae16a821b1c6203ac10f8c7b19122b7c5298c2f0c0a03bc110862b04863534396421f81d6086c217821f091f123c70d89790e92383c623448f98a2156c668442f948627c44bc8a7c81d7086c718869b085e03ac63d8bad14a630bc444822106d63202075c42f043603ac34d8e31091e2b3c5548b0b044222241b58b10891f123c49586971739123e284869b091e166420386c902d649a4156871b012a196462384331999196634189911895123e01786fe81d71a1471889f101d6287a217ce8b05aa086c71881b9042a31ec56f8a53185e181407782f10442090c4d6872d0e6602544cd86c50ed631a4247842f0b32101c43c421f959e156c585421b843e2fd460c82cf157a196461084e7171a086c60d82fb052e06449458761118615ac13d421b85d618a410d844d020602c44d546598a4608545c6421f8cb21c4c10f8c7b175a322456f8a53099e36a4232c4a90dd1087e10f82910ee21194267850f133e12a43a34771843e3acc4f88729943e0a4416a82970311087e53e8cd117ae0a4430289911cb2335c10f811f052e0a1a389c69b0a46436450f8bc913222f3a094c11f079e04a414b82808cb31c4c39282150cb11c9610a8c888e2707c434d850905fa43641a287130b32101c364871b012a085463d890914a51c6e45383cf02521a52389c6ff02c631ec529899b12111bfe5328cb5132232e2376cc2f005e30fa2e4cbad0b922f0235dcc89005e32f2357c599080e158234bca1f0ab62f2211fc2d50e5e08fc39343f994ca29b41fc8a5c8d231a6c2848345121912a617c84a88d0f064434344a9a03e406c4058d830162040c92d8cdd09511a1e17686870bea2a4c4f8838315f10fce26783f28ac3012c2b0466b967210dc5bb465995be195e1ed8c728b73101424285b88c83073c362461f890209c423c43cd86660f32308c215143d163e20284850656499a1b5c36b0d7626ba2b6c5f9164915861e783d106660e8c01645218c22158227fc0e9104112ee264877e89530bec498447d8b362af4218c29510a205d433281ff8422070407c4111805e058c0ff811108622e745c687d5179214745e7880510362f5a218c43109ce13fc33082eb027a0f6c0f38c43051e260a218c2e50b361a6c2848113084e125425a843104721704348443197ca304460c90d70a3a1bdc60d86eb21ce0254218411183fe044425d84a908fa14842734111895215c4175813d0ada2f5c5e28b8d07321e645e7811f022115b627384ff0a43261427744ff9992435c37b86eb09df405487380e5012a2282273cc2107b63042254c59b0d36142417e90d909da044c2138c1b171a304424a862309920e6434b82b50b4e12a225dcbc900822e3223ecc210faa334213ac5730386183402941ff9466287c4f887d514e6) (ReplayFast.packedGroup 6 0x4ee32f830b006e074c884412f89661eba094c32d0456012a092c5810ac1046e2c082a882230f3c85b83310f61006600c8015024901268b18f10805f04c409b8e55069100ae05387108037199c00d9033018e19b2006c00d0b3600ac0558bfb001a00ac0ad859b080e02ac17291eb038206dc825816d0bf2413401780d301621e940648e8b00d2042c718811117ea294c617804915bd044634281290a1e0b443a38749203e1cbc4058abd1c522b3a085c2b9057e0a5c13e40eb8812120c414402b801a011c01540df85720a5408f841d0606106c0d08200808f166c428829904ea04ba015c00d0b3600bc330802b0af220d40b68095124638c474580df096a03ac5fa8a53185e2b7c31582d705e60884023835681d7003448385f9005e042c5678b03157a132c075410b805e0bb4088810b005e133c00689070bf203aa088d109148503ae166862b1c521f9491540df801a00ac4918e31106a02542bc816d01be03ac4f88abd159e1a0c58540eb805e03ac085c359146503ae01782cd099e1a142478a4314e618ac11086051b5e48aa023c2c30fd100ae08580d10222003408580a70146011c2cd802f05ca00ac37b86fd0dd61fbc07584b50226241c10d92430c4a34842d3882b229a12042f284a108f2154409181c3113d042e085811195be04ec57c410b801a166c17281eb0382070c0f4817702f2011c017802b0dee1bf437587ef01d6044c03185690436490c3128d210b4e20ac0cd841501f622c2023c00d03ce046c017804700561bdc37e86eb0fde03ac670810a805700bc40581110055046e08d816282170a5c141822b0215086e01783570fde1bf40888c731aa62eb2088c111093a2f020f3c00d0b360b940f5800d052e1dcc0e18053022600bc02380eb03061ba2029c06300a63a92075c0eb0222171c5324163822e081a09dc163157904a64f8829d1465044e25a860b120d042e0cb8206808f011c56f40eb98f62fd46d48a528093133c4ba402f809200bc644800d0b360b9434d84270226125425a924d15be30bc6398c7b175a02ec22e8c81100a02f404a80df94a630bc63d8e3104362fd205ec1e903d614cc15c8648809300340178c8914a61a4428484ed0b361a6c63d8bf5084e044c86c862307aa3202017c02f001a0b9402480ab0b4641340b58b1918a233245eb828f14fa0b441344049805e1cfc0068049017a2c6465e8c5102220a3c1338834817b003434d8427022617e424a84b5249a02f40888c3f196a14742a18cb9100a301a05ec00d0d36109c284859b06e62af411c85c10fe1012600689f114fa299434d8111176a044a017c02f05a200341728049017a02ac2d1904b23d6101c0b580df057e0ae40e18b1917ae3324094811f04d218fc1448280817b003406f80eb100232f2024c02f05a2003417280490156168c0b5904d16322f5c664826905222fec2734049809202f4075c111008d02f6491800c809332f434884ed0dfe301a023c00d15f2058c23e402f805e003452c80bc805f299453e89f10a460442015cc7301762eb2006c04905c600bc0b5800d16aa2df4504802b168a206c549402b801a00bc02482e31a9e166420385f902d62df4504813d1afe2dd45aa82ed02762ddc5b78295023e2a4c12183db16510036023804905c600bc6a7860d0c2617e42cc8d7f080e00ac09e800d15be31ec26782f901d6320463983db175a09ec26f85e510ea153c2a9883b041a155c617400d80560b6c0238049005e003408581e7159e18ac8de874720360e220f3c295023e090c10a8aa88217113c0238049005e16646bf821f0216206c623410b80920b8c01780470cc204f4176859903ce085416d8d4f0c1a184c203881b02162e74182827b0512137c02985e4843f012401782db008e0b8c2cc8d7f080e087a121c2e31a9e1834309859904f622ac26f8874843f047c14a8225083a0bb416381470dd2439c0a5809501ca0f3c12783350271051e80f81830e16202c0cb80b10096450c016410b85b61d1c3a4901f0dd6202c6c190e70296017404d809709fd003602382ed00560124171802f1a9e17e42cc8d7f02d6101c0a3810b1a4219141ab800d12c21fa20a3c13d16162c4409dc4c701d5042e0238049005e16646bf810b042a0c3c5e4410b808e133c176813d00920b8c0178d4f0bf2101c2cc821501d60c3c5e740eb881647fc3cc87e9072e1e043e685008057294c023804905c600bc6a7860d0c2603ac521821513e2287c13d802a81d7011c02489f1042a0c3c50f404780920b8c017816b0b3229f464484b71a9e1834309840716323acc0238c51051e14dc8848747012a407c1e88571074208540ab8875028e02c413d90c90419011e02482e3005e05ac2cc8d7f19a232247598b19008e08545eb402f81d600bc10f8c2f15be090c644862b18d2133c33082f1027e258c0248a5313360f1437486ef0de6407c80d87690b7e0554405868d1902042c082853b18f631cc1cc80b512fa04ea121c04905c61a6c402877d190231ec22e80b118e602ec5d680890b8a08fe047855d0419087e0178adf18d2294c024829509da322417c84cf044a0b8c1e286e9203e406c0aa880b020602c41218bad05f60c4206dc0db05f2133c8b68689022a189c1e386e4835b195c644402f805e299457c821f0dda0a3c71d802f051e0bac02481ad0d76)))) (q (q (ReplayFast.packedGroup 6 0x2a3454484230f3a13da20dc1810492101c20e82e908960b842ce91eb02b602ac38c8303236207040e190b3105a189423783a7122a106a225c4630862112c10a8493152d118e25f842e8897411417486df042a3b32221c5cb0a9a17aa1d7c3fd09a509260c08ae113ca092420a848109660936211879d1271092616f8adb11d619e20c0c3af05d20b8c6a785991afe20142038915083610c48f5815b0606070412681810492120c45c443185d211a42d9842f842a2a3220dc9f505a21b7c147895508622b4a1d7c80515c60ebc4028ae30b662b6210bca4d07b6295a0a4c7d70fc2407c35c81550b221a9a0a3c09d01da0522082c0071532130c4648b8105d6051c5c782d3233a467c33c901f1722404c0ab805d020a2e2c1308107042e1e72082c05d17120b4c46485a516fe46f40828749042f1bac0ef8a0e828f001c5c08a9905d6051c0e588c9141e0b4420d82611d8e40d43ce86eb029a052c04280390e121c7c10b441b800e2e040a38a0f05a22a6417584c3027e23245c581c91712106c5c8866110362dfc08f842f170a2e1c1f7839907f61e6c3ce87771f1205bc80f86eb0bde02e405a9013029a037404e83ea885f08ac17291eb0406065c085441b800e2a644648a0f03922e240058b8a83930b4417584c309ae06dc76386df206a1e7405c80b5051e1bac0e4814c828f001c0a38b8087bb017413b4147800e2c7450782db1532130c46482eb07ba051c5c743dd800e2a641758a0f163a0f740bb8261132e2e443ce8b7f0dd60bf41e2915f0a121a6c5c28095068a1b242cc84070e350f760038a0f163a2a6426188c917160f1c5c483dd170a0f14375879d07de2e1a1eec0071532002c5c8881b16fe047c115841509022c741018599080e09ac2908015170e2e0c0c283fd000a075c7fb43c785d6130c26b8ec711ee40d43ce805d051e1bac13b428185c2233c26b41b785d6130c3cd879d203e1bac8098157202a439c07680e90dad001e00383dd0836001c16984c305d6467480f90130206055c33c813f0cde197c26b88fd0f3a0a2414786eb20460c9406d8cef1cee17e42c081b7078e284407e8cdf044a0bf490e866502fa0a0415888e1056a162c50b441b919a001c1ee84c309ae1e74375902314260b7c0a6911b1ff617e45d4841b05c2463c5c982f1206a036c6cd441b8dce076c59043dd953a0f7420d88ed09ad106e4ef82d30f3a106c375902305c2053473b81db1501106e169879d0f4e408c3a78cef237a17e48c78a9a87bb467c55682d30cde2a9442986790fc612f43a78aa7237a124c54d420785c20bac26184d711ee237c3ce4147a33a19e480f901302ae03ae1c680db80ba25a40a54007800e036c0758baf17a20bac0a3817717b1051e17588e3098604fc26b8ec7206a1e6c3ce810300ba041c08787890dd62e7c112829505fa0a045e380b5028e102c510901521ce066601c86dc828f189422c83dd07da0f941a0874117761024740868f1ce503ae07582eb05c6130c26b879d0f4e1bac3a78147040e06642cd842f02ee10c45d041998986135c3ce86eb1d8e02c4175819902ee288c59590e7078a02544068bc28333130c26b879d0dd63b1c175903500ba1e6c50e8b2717a60b4447b90e7039e0d4a0a3c4c309ae1e7437580eb05d640d417184ed06b205ac0238147021e106c4898b96828f253c5df40eb975603ac3cd826081d7407c80d85bf22da2e4c2768bb081b72a745558aa7097a036c26b81770f4e2ab43a784ed153614dc4ef40db85ce240c2768a9a800f113c0cc84c301b62ebc1758a2105a223dc26b8ec7206a0a3c3cd879d00ba2e7c3758493202a439c5ec80d500720214234800706a5036e0758047100a14ec26184d70f4e1d3c103879d0dd61e6c80d8ec705d640d402e813f089e110c330846901b6051c168901521ce1d0c06a8039010a001a0a3c2eb0a76113c40290351d8e017426184d70f3a1bac3d3874f040e110c33087670f360b8c09f841d13ee28441678225052a1d0c0e881cf058e051c50b84711431110e5958a2311d209dc5e64207a4da14dc51140eb900a14ec17184c3083a113c4668ba91762135c17c926d1b3640d43cd879d172601743758767052a060c50982771642166c8f581eb202e2e942318095040e2e9c0758811174509de16d915f012e07260a5803909fd066620e8a9d15560b8c4028aad120649b4139818b08d22a6c3ce86250b4e089414a811f0dd60a0c4ef901501ca140c6ab82c7032e0664306802d04ee0724031442f943a405429b829902ea03948cb8b9a8837286c28e8a10800f15dc003440381be084427a414785f2051a1eac3e713150f4681184850f0d0f1e33c8a1a877713ec6d24389a2c2446c4fc437386823f721acc69b0ef90d2618484d6866b295452689fd1232293a196cebd0bc90c9e3148818862329341fe8a48861f12cc201832b0f76129c3b2844a83430a3c0d043038156167483f815a83cf0b8c0f340f7a0360c2a070c22701ee03847be42f3a30e14da161c21514050aa60ba815a853b33141fe8ca484eb17ac0e1854d0b9509a626084bf14e1090e2028442843f12fc47e421b8436172c2a6869d0bd5086e34e91c283cf18546a741d38dd6408c1b08e76836f28848cf8a22834318b4345419b842a2cd20bbc629031505b631d8635048e04420b1c2f523f9) (ReplayFast.packedGroup 6 0x1a9431286c11d760d041eb83e300f23c520a7c14f07ca116a2c4c295044a40d46cd8103016246dc01382b11d850aee26184d70f3a1bac1e28c6b080e457c04a8c3105e20aea1a4c4c3069115f68a7839e880744bc226840306ad03e607c824e894b130c26b879d027e197c16f8679064a03aa143c2250a2a12941434577897e27aa2abc601147d155656d8917150d153688d916113b9150e178810f2069008e10680230bd114c61128d2b0a6203e2299c4c3122914c60a1893a8a4300f406142cb824231b20f2c92f1475056633482ff0fb20b840558159058a0b2a0acc2e1037e02ac049847303d607940ac802c8a0311a40c58d9b1bd640d227fc5c50966134485f86330c72091c33b846f0c2e0cc484044f5897e0c4c273c7fb1591129608184a4883f14544f140a59472443459f4093838a03141d180a501250566063815881ff1a1c499804b005a0ccc07f9094862712f43554195836606d40c9803d128206cc0168313060e065437a82bd083e1e4a271c0a901a5137e6cb879c89ab427477644d386ce3f9a14ed05b07fa0a7463884b914d5115e78d8ee908ae3c1a24bc4970e890c5617185991a9e12dc309860d04f6137c2f28569062912761498dc888fb067c6df4239880e0b8c2cc8d4f0c26183413d84df041a17942a9823888e706fc17086ce88bb02ec22e446b92922c6a201cd3901b50de64a48ae2855302ac3e14201a4da28f20c1d26d13f5060606d8154828f2c6c9368ad0826b13041fe882481bf00ac08280df026a051c0c0888b08fa330a0c0c047111606020a3c2e9028e2c4c10a8a9113de059c2558b00828f08540238a90826b00ac08280df15ba222c63840df8056037c0828af709861f3c8ce407d830631d2015c02b00fa041409a814705520802190cc491036334a154c88b040e0a5411282e1083a05d43b982c70805081e26184d70f4e1d3c1038a3d0fee29ba103c2070a6e3112100c88b042a2dc4100919f09262dca100c4c309ae1e9c10a874f1289051e023880503cd04d6015807d020a037c09a814704010926841847284030414261919d203e435c10a8b62828f0b8447c82f50986366c26b86df01761e741448cb10ffe298209ac80505ea130c6cd84d701761e6c1be8cb280fb037c03e802b020a04d408281471116108417a8a4d12a203aa0c1ca4d06522d3a0a3c88b0a7631d209ac53b08420bd4635894b149603ae16f84c31b3603ac81a407d81be041401581350986051c32f82f5098604fc6cd903509ae02ec3ce86eb149a0b7c03e832501b5051e63288c7149504d626181350402051c26b879b203e435c63a41478b36201417a8d9b017631bc26184d70f3a1bac3cd901b203e0bd46cd80bb01660b84526895118ee20f40a38295030625bc1bc81ea84030bd42618d9b09ae02ec3ce86eb11e104d66358805064100ae08280df026a0aa4124802b08d608020b3c2e105a61e743d381670ffd11ae8cf82e105a60ba42358281097e1274182853705121ffc3ce84db07fe134c2e68af089a7124c564449d8e921d340d28ebe88d727d424989e3110627aa100c21505a6467c54b8493150a46f43a6877b125100ae06f8105026a11ac07e848105520ba420e89e9233e2bf42498ac7051e00dc0e691090b0217e404a8449042a2a2c170802b0e3207ac19c81c311f60802235c2a905d21274235428191ee0a24140449da33e1274587807d13e91276249848f00fa2bfc4428aca891f27b446b89ea88d72bd48cf8fb715fa0a3c43f4465842a2a2a154c24915f627cc17482a91636194458242a989262b444428b048493201448a84d70f36406c0238248826b037c56b810505522b8409a842115c2279416f813d0cbe2b644758399095600c43bb879d0dd6408c0a688d9029504d64f28ad715b601f67fd87dd0f06180416f807d0cf204d48f042a995ae2014571925f104e2b620c0c21516d9037e06f8181020a0aa4232846b08fb0bd42618d9b11fa085405d828916da0a04535446b85ea24046614465880e0b8c0b582f503ce02ac15dc0d30162366a154c0df0302041417a89571b3509d62358c5e823b0f6c62b40df81be060408282a9023a1a7415d82e1080e16748f5827523850476082818101be0aa4268841d05760b842ce91eb0156220401587190402101c237811d105a453418142bb85721054259848109863b1c26b80bb0f3a0854501842316e10ae62618ec709ae085405d879d16e21cf45b542a9900a3b1c058840703ce02ac06941e7842a3b1c05d82f50a322dca06fc181020a0aec0f380df08420aa423140df8d3a107420382b905c216748f580ab00560c0c10091c30e32037c2aa882c8573112c261841b066a0f6c6e386791915079e17a84c303ce112c26b8d9b206a1e6c3ce80b70176040c80d86eb12a231dc7cb8357107a1894526829504ee472c15c8b4e889731bc1ed8c7e85770604082880509a2112c232859d0156220415c84070e3211bc34c85c10222183c15d44658842118e17a84c31b36135c81a80bb0f3a293463a89510dd6371c06d444b900a112c170859d23d602ac440802b080e1c64181846f083a20b4100444b898615f420dcc7518de245c5a742b985720ab48f5418183020412124c21512aa2804546418183022b7410a82a91521060620d84b3082a09240c08481110e0aa410a89dd152a)) (q (ReplayFast.packedGroup 6 0x120418484c3064f49848098103251109fe3eb87e1203e1ae413f43238dd60712184c01d01fa0a640af832314720c241788481212e04e2191c01d0532057c19384c30736065415b84d706520b6c07e8421045e1e6c3ce901f0dd6408c0a6814b209219d404a809b012e17e42c082bb04a60be41788c27186612cc20390b7241a1584887812d044d0ade6418543186106560af82990cce0b8c3be8d7f06b20c8c2e785d90b26191415b868703290e6e00e829902be0c9c26180fd090214ec09c810307360ca41ea82f905e230cc27f8c2687ab05541e3d01f06150e6e61882f120690c9e1178b3f13fa09dc178853b094a2d5a192c2eb098607148ce431584c2319a184ca390a86294215dc15702aa017406a80f10db21a7c48f810f12b509fe0aa81c5a03e197c09f8157131e036a0afc299044a06446b48d2b1d2e00b406281c502bd09f61308c8284ef2cfc2a18b5282c3069c10540798a862d1a011c83d18ed007600e8079004627740b08a971256080627681d1950e060e1898a851d9a151a0b0c0790046007454382ed24da05dc54282011521008e03c801d0046060c506892b09da281c2a189fa8047130c17184d70f36407c0b085c50d3624ac276808f0112153c2ae80230611058626184d70f4e1d3c3ce86eb0f36407c11782e303a208e417582d11d8e404c80a90e721d2004402e810301ca035401c80850512058413e8177169108e65ac8b5305f205da0e8c4c309ae1e9c3a7879d0dd61e6c80f822f089e080489c82eb05a23b1c809901521ce43a4008805d01aa00e40428160830701e417c818b02ee060c312883b140d058608a86e50d4a05841a988c480f3007403c81d113ca0b3c11c89f5074e1bc4312841e8473279449584ed0626278c173857a83a301e400e803d0187030c18a81d104022c5426b879d0dd60f144a38afd02ee2bda100c2e3052a199c29885030c1a08946ab91971a560bec08f88ab0a41074616d81d104e61e7437583c50de22b1a0e8c87d15a6268c57e419f880e0f3a061c2db05c605ac49584ed0626135c3ce87a70dd61d3c1e291bd158d00f60e88ae324be135c3ce86eb078a2b5c2cc8407007a49b4561403d85c6199c112829505f634ac2988503232e355c306803d018609ec0cf827f0a9e17920e8c2e302d6053e56b88eb0b3d01e603c814f05d60b3c261801d05c608bc26b8ec70dbe40d43cd879d01620a24081805d0dd61d9c11f823904ee21146dd8a3b02ee0d4c0e781d108e2080213bc28914d20a3c6e48704829f0074527814f125613b4528851d147101e603c8277003a0bac16d84c305c608bc26b8ec70dbe40d43cd879d0162017480d86eb047e457c1e281cf047232dc215835284ef01e400e81f1057606de33082eb05b6130c09f84d71d8e11a481a879b0f3a211402e86eb064a09dc1ea81b685770bac16d84c305c6135c76386df206a1e74058828902061bac88683c501ca08fc14782bb078e113c193827d844a0bec281831708fa09f2193c23918810aee24e8942847f171434d823f22fd01e600e8079057631fc17c818b206a49b43128103062e30aa03cc39b003a0aec17c84c309ae062c81a879b0c4a040c80d8317064e113c7cb80788737007415d84c309ae1e7437582cb062b101c18a42bb89860b8c0b5892b09da135c3ce86eb078a309c33f8c66829f295c17c818b24da40d43128a3902060c5a03cc4c309ae1e7437582db027e366c81a805d04ee053c4b9401d803a01e454a89dd150e0aec8cf8a9685772a1c16f82bb151d01e603c84c3003a0e6c50289fd208a19e21cdc22f03e2097416f84c30cf22d42184c95d16a50a1e0a486e684bb0bac16f865f098604fc26b8ec7206a1e743759023064a052c0a680db209219d40db80ed010a145c212870909fa1edc1cd83990b0d01e600e8b5705d6282c6e384c31d8e40d436f80b102060a241478dc9168d007603c801d13da27cc16e884b13d5007603c8287003a0c2448a84d6803b0a1c03c825d0b8a0ca416d83d715ea2bfc20384bf09ae1e743d386eb20461d3c8af86750a6e02542c08acb0cee00721ebc2db05750a1e16d813d00f22c3457082871636198413983a709720bb43cd879d0c4a1bac8af8515039e2b4412f86c4850f2b8458284bf09ae1e6c3d387890e9e14dc5688493052a0a1c58942bba00a19e43f184bd0d5612fc3a784930a6e2b2212ec8eb0aa901e603c82bb05ba130c12e8679149d097626184d70f3a408c16e867522c2197c3cd901f027e0bac76388fd2026074405881030d8a127412e85568577130c26b87a70e9e1e6c80f8a55059e3b1c80980b10206127443440798986135c3ce90230dd60b6c0f680788027130c26b879d0f3604fc81a8d9b064a1b1402e8012854f1e74375902303db0d8433a401d914e17941e785270039053e330832480f3053c03c8c7c829f130c26b879d0dd64434072915f05b61e6c80f822f05d63b1c47b9013039e02c4144810300ba053c0f6849d2036314c8ff8352829f0bfc2e280270d0e083415f82b104a6068c0c987bf0be605ec3e840798986135c3ce86eb0f36406c80f896b00f2322c17c926d1b06202c8ff83dc80f3130c26b879d0dd60f14635840712d6443407480e522be025c04d879b0f1204fc2e28c75057622bc14a8c8308161624153898b029e054c081810d236e) (q (ReplayFast.packedGroup 6 0x7443ac8af509ae1e9c37983c5151d0c9e0098a83156a27840ca82150652041455f8279804e08fe158823e800b004c0028279080e23ac26b879b0f3a407c375902310de0c9c1ac8407149e293491490d714aa284c1c1c5990d3617142f343799426435c5264279800a09e41ad800504f20dae1b5837586ea2a3c4398a8c86eb0dd426b84bf03a22bfa1bac79d0f4e1bac3a78da900ca085456584e515490dae203801313ba27ac25f84d70f3a1e9c811874f0db6019410a85990a121a6c36489e313be17ac2928822857327bc24189e684f309e42618407040209e420382eb0986004c51684d71d8e40d43ce80bb0206408c08280270b8a083415f82b11356064c0b580d3026628940258a35021e4924403838884f3004c4f08407156e12fc10040058026001413c925f09ae1e6c3ce901f20361bac435836b0572490c40583e1149a36a4637436ba036407c0098ab12486202c1f08bee84f300141fb827906120d6e17584c310650c2615d82e3052212e2171c1d1161d0aee16689f509820bb43694279832a130c100823785d6130c00989f9146e135c16788450a321b7c184879a832b004c4f08a83158209cc1768215032a0aec234420189ae06163ce80a98dd60a32002c013080e136c3cd879d20361bac171827924be21ac15c92430b4e0d6400984db0f3e1ad420389fd149e1c8452a859901a6179409980a90ac615ac0c286050cba001411b820086b3213c409427989b61e9c3a7885d09b61e9c3a780650f3a09e44ee89e3042a04b44d589de85c7004c26d879d0dd6101c1718327944e2cbc187c84f22bd0b8e26d879d0dd60b8c14682eb0986136c3cd801313f228dc16782150dbe2114184c105051236ec51242e389b6004c4f08a83158208540ca90fd0577041455785a724b50ae64f28da915b50a3642790e684f31bac09e8da9102645945478233161d097e31d8246849b12cc25883a3025d08ce16a866105da08cc0f0420183ae3d920f2c3990ce1077e5a68e69174904ee145813a83a336a4375879d10f60e2a0ccc29111ed0656176866105a204f43cd879d0f4e406c375874f22020534287825f0c81036e14b924e816f0fec0b740b394a2287410a8a0680830a3435f403d84420a341b5401d8f3a1bac10a9092802702cc117801d008200f400980fd0842037c25e800704c21e743d086eb20461d8c10a8ae113ca218c847865f05ba1b9c8b0813d029a2b5c2c085f9012a0c3c20383d315aa2b6485b831906820ff41cb83750ede466402a841103bd02ce117801d008200f400980fd0842037c25e844f000e2a544ee884905be09843cd879d20fa1e2437590230a9a2a1c174818311ee0a543278653151a029454483fd1fae0d0406d8ebb091a0fc2052c485081215bc366835b1ff901060528013045e010401e801d01be12f400384d70f36406c13c821506b22b8a052c22f0026010401e801d01be113c0e889dc807b08bc00e80df097a135c3ce86eb000e0bd481a81070f36366c05b80b3017600f40098421014a0bd41178a031b8e07140a5814d117a0662052c21508c500f611780130082007400382f50842037c25e844f1b36135c81a80b30f361e74087901f0dd600f410a8a39014a457c04d82ba818727b44ee891713e5004e009822f003a001c06189e5042a2772061c22f003a004c00382f51b3602ec06182151499030e117801d0026001c17a8d9b0176280a03cd035021e05dc5234013845e007406f84bd000e004c130879d204601e406182150aaa2b82061ca951ff62a3a03cc22f003a037c00982610f3a1bac00382e300f20f1410a837902d62b5a03cc22f003a037c130879b2036113c0038d0304022a5a009c013045e007400382f501be12f46cd80bb0572106a009c07904b600f416d822f003a001c0dc82f501be366c1309035017602cc3ce81070dd6457c10a809b09da31dc330818b0c5e004a03cc03d045e007400382f501be366c81a80bb021e0854614403d845e007400380df089e00f427681e7047100f6117801d01be001c17a9035021e366c05d8b42803b01e400e80fd007a030c4ee82cf032a27cc8cf89f513d612fc1db89e909fe27bc13087a70e9e46f40af89e2832b01044f186f106b227d2061c15f03ca030c01e8079049a0b441848ad1032a2b32184c5370e9a1dec18984d6849b007420a848103ca030c01e82d100f203f418482e70a6e0a3c37883830e921d3412684230ef613a4259858115fa2bcc42684f709b22b941fb86c2861303f45688329233e2b1c27f8ad2849b2c6c27f8afa83cb030c01e801d00f203f454a8a8d02be03fe25f82d11d9a2a140c18da70c86120420a874d0bf23df43bd83ef1515030e03c803d003a010429d80c3030500f603c801d150e279416d803d15c20ca456b80ff15ba0656153826081ff12cc5708481082a093201ec03d13c901e60af801d00f20654184832707360bac261919d233e407c8098103044e135c47e879d051e408c52381e505fe171407f439b948a150c53b4327898612041934195803a14ec0ca407980f20e6c184801d05a20bac09f8421045e06541ea865f0616263c07543d5845e108417584c309ae3b1c81a879d01620174375901521ce0f1406a8039012a025c07880d30db2101c4cc869e80f3057c1cd8309003a07c4117819504ba01e45bc439b803a) (ReplayFast.packedGroup 6 0x34c04a80050102004c1c6888f06a60c9c17583e306d60f542558a6f233e29c21eaca67233e29a21dcc9dd13d227ac1db89f285870b0c4f0438d8812034c04a8485002612d41a982eb064e0b341f182cd002602541a984c306d60e34255840f14e229ac4bc8291082a28f46b7801f05f6169c343438d859a29a43788437052228ec5318d6f05f610542d39275003d0c9e009835309860c9c1c690e6864f0bac0098a2d13f228ac51b82cf09561bc40bb8327144a047c518435386a6439c37587490f3a0e9c1dc84ab1c362c1a1dcc94722d10e9e55a84ab156d0d4e4f089e913ea0d4c4f541cf81020ee41d383dd039d0d4e4af8e1a839f004c1ea82d105d6130c76384d711ee40d43cd879d00ba1bac87383c5039e302c0bb8352874f02041d383b887df004c4fc8a2b145a0edc51a43a786b60bac00989f9145628dc5168a29059e0e9c23483fb07de0c7431285a7020637321dcc20101650aee1ff82ba85872a0c55a8329157d080648a801309ae1e743d386eb0e9e0614100823285770ff457942339c362a5a100c6eb21ce405409e83c504662bf20c2ca83078a2ad2059c01305762782040c0050026101c05985c9111e08046e7818505860f740404373895a2eea040c10500263b1c10a80808587004c22d839b020a0d845164185880e10140c284d7047f12fc11f42018026001420380b30b92223c2e2820d0586130c1c7820106e50e3e195848501ea1ed41c743738b8a0834009914f06e60bac1cd8a31145a28a424084d123ea0ff4081831c86e70e6c261801313f228b4514837309ae04b419342c3880e17240ae828d0dd61d243ce84d703cf12fc27a8065156d05764f089f30c060e0435883b88167057421880b303ce130c48182c288e3041420dc4c303310b0e0cc8104816710c40ae8005083611c41618105095a10dc510826b0165106e23882c308362852161c2c308e1106e082841b143111c650682151445116e4ff821514290b0e1ed82c2886300140ae841f085f101c6e7441f881a255420f842f08622a02217c41b042a2a8a20fca9f042a2a22206c01306ea2a0a202c9dd07cb08544ef415d880e00141f284c3040200142038dcf000a004c1f2840702ba10344ff8a5f1452296c1678481080910361f2840d059a107c240836b09b60ff453884059c360a44202441f94f229ac20dc3fd2315103600989f9146e28c451682cf07fa1bc426d8a25023e0c9a0aec013089e0da40ae8a5f086e28a20aec013081a103c0ae8372881f10dc538415d87fa136c0ae812d1355103651b8a2d07fa078a202c7470afa17d20aec7a70e9e01940ae43ef898628dc5168a2507fa211426c415d82ba27ea1b9c3fd06e50f96203891504020d3e4f589f500262784049918b086e0ff44f789e709020f4a086c0b9021a054a126c539078903d6202832b071e19a420a84d11ae60f4c1a780f50287050c12643e385221c1a1e9c32b080a35cc1c7834f01f50ee64f785a513c50de6242880e86c30bd405d83fd10b10c7e86b84ab17490ae625587b318d904865f684ab17dd015e4048baa800b015c1cb84c30026135c3ce86eb000a2fc45278b5110260f8c15c400580ae0e5c26184d70f3a1bac009837906c2292c1e9805706f2004c1cb84c309ae1e7437583611496408c46e879b2036407c002827902420be44058d832486062c32d810300ba18942a08661103a1e743b3879b098604fc526839907f602d42d4898b0eee2944207840d08f20c7c8a783b90812213a1bcc057072e130c26b879d0dd6004c1bc8da9165e457c1f1c09510190de626184d70f3a408c3cd901f0026289c9148a5506f2130c26b879b04f2295c1f0d26d095228e21cbc013072e27921e9ca13111629321b0c2b906c1015e00283d300ad0f76168839a87af205c86b43d5967a0b4417584c3002623dc26b82890f3621146dd8b2c82770b44110813a87a70d6416882eb098623dc81a84d70512040c3ce86eb19fe052a1cdc2eb09861b4a0aec2cf02b90dd610a810486b30d6417584c309ae004c41b89f886b3130c26b835906d70bac41b43598986004c8ce901f145a130c009901321ae040c08284d7064f0b3c3d3874f135646f451242378c4a061c326405780ae08dc193837506b108fe2178aa2846f015c4f4801313c20aec11f81ed895627aa0cac2151549015e02b836b0611015e0098a8313c2065455b82cf097e135c10a879d020a1bac811827903da2afa002c013000a015c11b839709860e2626b879d0dd60e221cbcab10717074456d423780ae279426184d70f36407c1bc8057000a292c4f284c309ae1e7481188dd0dd61e6c80d901f002609e411b438985722d441b0cda9165d0ae61e2910d18ca03bc5f6423790d6196c0c881b79f2e28e202bc0050572130c17584d70f4e1d3c8b484c309ae1e748118ec70026015c0db82370102004c0f8827904ba2cea11bc2d109ae1e7481186eb042a0f141b081050cea09e460441b7802628ac4fc8785042a28d413c810480af130c26b879d0dd63b1c175903500ba1e6c09f8013046e0b4447b814b029a079c06a803900ae02140db889316662cf459a86a50cc20e9c1cc86e513161c020dbc3c5036e302a15cc005064e0e241ba8005064e0e2400989e9047e136c13083ff057108fe4ee879d003a408c4ef8027047e1b6a1c4c2bb06b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2412584070026012c25980fb013604a4041802d04061584199829f0b2a4544096912501b5026e43e91688107045c115404b9c360b8a004c91505a2004c560824b05da031c00981e105121bc48cf8177155e2afc55d82fb023e35a40c887f30cce12dc2cc8203021644dc02588c30012020c33d40818102001404d84c301620bac0ab901f0f361d1c00980b3095645a451640b3802645a4515409b810227744f480b303da27a400989e113d612fc25583b90f4e148c3a7892c810300140588ec70aee277404083e5080e004c2e2801f02ba030a040c9dd07ca004c4f0834f0611007e2cc869b0bcd007637486eb04e245ba002c01d003e0204002809b029e09ac16d807d04f2077c13e8b4c83bf197c009832905aa16940ef42db8026002c348827705aa2fbc638843318510b5616a84ab06290b563cd879d203e1bac86b83c517490b2e5f682a79116041213ec88b1641077e09f8bed174a309c17a90d70442077c37b427998d6222c5d7426b829e026c00e84c3003e02040098279111e01f4135879d0337408c0cd8b2f0ce62d5a135c12109b212ac1fb8c6b0ce6034c3f080950e95066e3759023078a2fb43398c6a829f026c00e801f0102001420385c9029e05a6261801302d22fbc0cd8c7482d31084135848501ea200c5d7816904f909ae10b826b033306645d190d720de19ca0ccc4c3033109ae2318104842f31d45d7836118bd053e002801f080e172404d801d0986020400985c5041a0e3c0a78b2f169e2d5c5a581998c060eba0a7c005003e101c2e2820d071e172404d801d098602040a7819903371acc339405989660e043018c5b0fa6120420a84d101ca07bc02c8f7c8333020400e84c30136101c002801f0b921714106838f029e004c4478bef17d60a9c27b414f98ea085c62f409b803a130c00f8081000a004c51389fd149a0b5404d8a4b11160edc509827914a9026e52684c3080e172452a809b14260d8486b8a4907a21bda04dc4070b9229542e2820d071e021e18884ea803b02044f28a87003e00144758ad90136007420385c915c2200c043409b95b223ac54385c504f20834570832915ae101c1c7808783320ff456a401f8102021c00f8239003a09ac04d814f174e318c4c288f0829f0f6c1268ba48137284c5258723149900765438a9d15ae2b6400e84aa803f066c0a7813f010e020492f80050842004c11c866105f2007c04d889d169a2cbc25583fb07320b5c0bb879b0f3a21640b78777203e1bac05c80b50c4e360c0a580dd07bd007e0a78081010e08e417c925f000a318c47886e90dd605dc80d879d18e2490c01184d9090210541c385a705f60fdc93a80d3092a007a04dc2db05f2198409f82cb09b221640b7851f0f361e7405c80b507ce407c4c786eb24f2360c8af85ef08a6037404d83ea80fb01f463142cb87ee0c3a11cc2cb18da14e463b419b829e021c040925f000a292c52b8a4d05f2198409f842109560fec1cc879b10b205bc3bb901f203602e42f78d8308a603741f486e51f2e04520a7c08701022794075c14f150d021e040800501d6062c0cd8407010e200c1958c75175e0f6c6454087880e497c0e780570902105413582db023a08e42c085990d3a0c740438c74863b0ff47fc411d823a2e8a135cb2107b62d3a11cc4d70f361e741c386eb08a2229a10bc3fd0331015e0e782f909ae1e6c80f901b23fe015a0e7cbb118c20d8463b419b800a0204075818b042e284a0c5c4b313ca2b8c54e82f702ee2b74240841515b2280409a87e915aa108c1358ae081d7020400280930336073c0758b59169e0be411c848107a62d2c1fe831d031644e4081862512f61402075c093080e497c00980eb03320dac1c6848510060f4c63a8c8b04fa09c43cd438d86b20be41c6895118ea05dc3ad82a4871b0ff41388c5f0fae19ca1b5c40706560d6417c830f02ee11a49369035031631c42d38c290206189430f430f84e21ba41874271a03e406c3d940eb812610844798bf917de0be40bb8bf309020f4c5f583fd01d60c74234926d0316366c5fb81030b4e0fb45ed862504e23f721accc6107fa31da0ccc19909b1073e0cd80050126020492f8013144e295c0e7848506560f4c52a838114a10cae20384850656159c25985990f2216e20e7c31109b60f843cd419b800a101c040801313ca2ac45438ad903362b84401867315aa1f843bd84f683372b6420380a915ba09840ccc79d0dd60c3a054c599090209ac56a84f707fa1e744b08ff6810302040e7836b06b202a417584c30332066a054c38d07aa2d8c1b090d716b61bdc20480a887ab08541c6c2eb08e10d661ac836b839e02041b5838d00260e6c174821515062a3441b84aa87372a041268aa2871b02040e7834a86d727744f481ed93be00740f6419b80260414445819a86971194550432795022a5c3288a8c864b2ecc64983db19190a3608283db1459073e04080050026073c13c888f0b8a0bfc93a828d090a102406980af0ade1d52146c42104f20c9c161832505d6130c1b584d907ee0a34375874922d10c9617584c300260d2c19284d909560ffc5fe432580261e6c3ce901f0dd6404c1e2832516750d2e60488ff01d50b0e00982c30696249c255879d0dd6408c1e2867315290d2e572884d15f60aec1a5432784f2004c0ae84c307360fba0e7c1cf0812) (ReplayFast.packedGroup 6 0x293452b89e507b6284c8ce901b11a606da005c00b00f200140a185cd146d050e00280790016062c0a185cd233e0bac5168a350306248c1fd88e71449062e2e689e080170a4416682690a36002c4fa4183837e05942bc8175145501e6002818b0306074c03c8195056628da0cad19f000a062c0c181d304e649b43cd88d314fe011c512407983160bac0c181d300f2296c5358a7907fa065203cc00f000a01e40bb8185146d060e0c5814385d606f40c1844f01be050c0e9c291059a0bac13486de837b0bac3a3879b22d2050c13080de8307407c80d8183037a24420c5c00f000a279c4f589f507fa136c8c5879b203628047cb818b13bd06e62b781af0fce43fa0cdc00513d613dc3ce87672046066c4f08047053205d44f9848f19de17e466f419b845e1d4c4f982e50b361a6c83d867d092a12d44f680bd012a20420cac0050a7e0e944f181e31482462c1598a248317278c4f08185852a01120c1ca2323fe28720b5ca5514ce27cc41f8a6e828727841468a36811b0cfc85240038cd20bfc09287d9011a24d42c085a1040a000c818412f828604ba07ac47f01e905a6259856082a713147eb414f899a0f62075c4a101d504ee2038302811f1a6c047408785d6021a092c0a708e5048626184ba822f13e41a2410d820a2e32085c1cb0009037e11780de800f08bc00340efa09a22b2075c4990425036e6ce82a480ef01dc1bb407393e627843a989ea8087010c0ed8f2c8087010c7ca40418986137c26b403d81de00f45898041159900f6077803d00e62b42061c52b0c35002e260800a815312f4369409785d22aaa03ec2a7182501a660e8679182d012e57d83fb160900ce1c08ab88027401455f400b85da1b7a004c8eb0cf22fc2002c04b001223ac01980050162004c0758069001601f40cd86f70f3a0c7c032c6f70f3a055c09084ab05e231ac61383810ff6319a005c069001200cc02580eb00ca23ac00280b100161a4413b8d9b09ae0bc43ce905f184d01a60048033009603ac00280b1219e08e2032c04b001223ac01980130711012e054800911d600cc0028407009601a4061816900260014004803311d602a40258069111e101c05880c5018e03ec06d8065012e135c829879c812f030c0098005001200cc47580a9009601a44b58c7516ae02c4203888f018e09d462f8d9b02a61e741fe82f10dd630c4468814b0ff600e404b80d51906428408683410bda3c1206dc4b317de2fdc4018beb07fa13dc42c879d05e2408c5ed867501060492061c005001202a405880c3010e366a061c013000a002401988eb0152012c034888f080e02c406390cf0966322c401835901861364041879d116e1582034c40701620cac2e480db0406031c034806d039e015c22684810709036e04190cf01870d644598c3281672fe49368bda809702a400488eb006604f400280b10026012c44780db0166030c5a88c7d18de2ea432f82f521ae06e480f86fd046a0aaa06dc013001200cc00280b1111e433c06d88470216045c70390490fae0e0480f8c7902ae1fec1788c2a822f074463e410b806600240098b2f06922fda06dcc8b18fe381c5fc404b8162004c06d804b010e055c37b86eb10d602041ed886d0895036e2038013219e0e0c06d80ff83a231fa06dd0cf17f102a600488eb006600140098ab1150e2b641cb82d7080e02a4570880315aa0ff426c879d0dd6408c8af8675047a02542c0834c8153101c56c804b06562b8c0c58ad5018e0ff410180a906d2020c56e86450a51030e6d48e070dd22ebc80f87da8167130c08292610fb5026e5588adb1c0e2b82043c2f905ea2ec2040c1051b522ea2019c00913ca130c4fe8005016202045258033010e29341fd888b10b2284c17885231471021e52a83b700f900ce004803314ad02060048013000a00cc52b804b14aa27942618a27010e002400980050066295c02589e5016202047a18a1281030314063833501f601966b9858e8097101c2e480b2806700244f280050162433a004c0050012007e0588ec680130204004801f081a00cc5458a8105d20c9c0e888db151e2a54348800b030500ce0408009003e0d2c10a839a803f007c0198a8b151a12ac3d3874f00ca012c54285230ff62a541c08a908067007c100809b058600cc3a486eb20460f143398afa806701943818032813724ac291831300660b9c14588f680672b1c1268ac8803f004c0c29073074d00260408013080e0024019801f15062a0417481d111b62a3c2e48a94803f0dd4203801f0b9208fc125821501362aac2d28381154d02ce20385990d3614240b586c9055a49a4065871a8137019410a8a9a80670024040809b152e2a3454080131506280409a87e915121bac217803281370204004840d083e10bc00fc1d1032900262038081000a004c06280c70012171400f809b15062a3454a81d109ba0e0454780e515221fec07f409b880e171400f813d013602cc3a4874d0dd6408c3bd901521ce36a407280951136030c1bc82e702762c1427b8aee8167101c2e2801f0136004c0f38065016643ac061c4b30dd6408c8738095018605b4041853d005a12841e640c38ce62b42059d0eb0dd636a40e98b0c81370b440098ab7157e12fc33c8ab910062acc1fe84f70f3a1bac81190e71cee02542c081dd0699012e00982331505002648a80c7018a)) (q (ReplayFast.packedGroup 6 0xad4292840081030014003800b010202fc0828ab315aa2bbc06f811d85d2059c13040bf8102001c56a8a9f00e62bba040c00700ae002c00282a1096a2ba40e880471565001e0408057000e002c26184d70f3a408c3cd901f000a06fc4ac802700ee02c4763815705e202fc82387c917b502fe3e48c30811f2b841798ad08103015c0028007001625640408ab1156e13dc3d3874f0a6e1f24557408180ae001c04087530c062b641c086b109ce2c02040c00b05ae001402b800712b201dc5708b05052212fc36f82e70f922b4203bc2e50b361a6c45d808e80a71dcc02940078016001403b80bf045e037c0038047023a150c1b082f50101047600582610f3a1bac00280ad01df0a6445140e385d20a0205fc07700ae002c077811d017e038c0828bdb17ee0bbc25240e38986135c3ce902301c5047602b80ef00ee04745708ab10ea62b6208ec00b023a04145578abf156e0bbc147821e823b025c27b8b0510ee236a077c00500160b942cd869b0542109c3408495096a02f404a80ef0986135c3ce86eb21ce204c088c2cb17dd03be15d84db0f3a1bac873886e80ef015c002800b00ee037c276829504c21e7437588a3015a13bc10b40ad89de2b8203bc05705fa001400580ad01de01dc2ce80ab080e04ec45390b702da0a5c06983a30d321a543d285d281df001402b80ad0016130c26b879d204602fc077810517ee0bd425240ef8016038e8238216817f002c26184d70f4e1d3c168928705d60a4408284a506c2304a03bc07715c22ac404d83810b4a2b7203bc07707fe241455a814315f501de168813d09b61e743d087a70dd6408c3b1874f202a053401c8097020a215455a8abf00260ba404c865f0dce446c55c8305076a0eb42d28653157601dc25e84112331025e3d3874f0f3a408c823809722d102b6172859b0d360a8421386911176436424a80bd0476121c89a80d10dc502062528c4480af015c04081f10016042c05f80ad18c22bc465584ad04b902b605684c124d6038a073c2df0805038e61d919f184902b600280ad0982234c8ce40bf80ae001404081bf001620d44918165012a14cc05f8c6115e230f417585b4817f076405f80e3103618ac47a816e81c7309461a801d21cd02fe56a870f1589020602b800b017e02046308af11956240c25684a4815b2b548cf8aee810302fc34e805700160014056859d0156101c09d8081074242da05fc057017e31845788bbd0ff2326a05fc05720ca00142cd800b015a02ac203813b022604442b4894d0b4e11a2056d065015a0474192817701be02fc082872317f902fe40d817705a21304330813d0522386c88483c90a163d243a38099013a039c02e9173131e207a056cad515ce2a7c3288ae480af001402b81bf01de16740558407027602b4049816523d642dc05f80d30d3a0abc90284a706a224d407d87fd025a038a077c00500ae14cc00584d70f361e7480d86eb0ece03bc00580050a66135c09187a70e9e1e74375800f021604d40a3814b17f222a4645414b83e2439c29b825d012a314c4a98c22828f2c6c4548ac0826b002c002853309ae048c3cd901b203e07c4936813511a6196c17c916d229e1294418893f189a07241908481073d04d629984d70f36406c3ce8005057604d457088a9156104d621591ab233e2c4c3128abf1076051a091c7a70e9e1e74811879b0016411c0918c8b10ba2c6a091c0051c3605ac4698ae081df166c41a8923012a204c87380b3004635fc077926d18da204463f40ef985620446134081880e1674077405780ae001400581230a6604140408135010e0d842528cca826b2b8c58d8ac112060a02091c057000a14cc082808102460d840238c148247011c560408189ae1e6c80d8105026a340c06f837d156d015e00280570b3a02ac203813b216e0e84040821a81df110c8e14081800a015c055840701a6167409d90b707460324036803b0742129c29988a723620b946a784410bf2048c8ab8569027211d4077828909ae416c14e879f08ae1ad448d40578016015c29984d70f3a1e9c811874f208e020410b8ae080af0014005859b00ae14cc26b879b0f4e406c3a7808102b9015e002853305ae0ffc26c879d0dd6053404a809d013207a4855853309b21e9c3a780570102073c5714081920645a202bc2d70a6613643ce86eb029603943d3874f0f36406c80f8e1b00ae209456c895112dd015e2998a9d01020f2c02b416b9c3620c20aec96518d901ce174814280170014005807313ca293426184d70f361e7480f902321ae284c0df8959004e289c0658673106a29520a1d169205e19ca039c00b000a01cc2048079028606fc4ac85c5004e02c40ae84c305d6055c37b90230ade1b0c3e085811cee05aa0aec9eb13e6057425f82d30cf227b20a1c143000a01cc005840900f2060c2e684c3031612b48ce84131459062e17584c314de28d405d89a8830704142568a208287002c0398409000a27ac25f807913e60b4c33c89ed0b9a057203cc59b0d3637b2039c00b000a01e44ac81bf004e032c41a801f00e6279a03cc07902860bac005800506b6060c17080df0532011c2b982611b3640d43ce80bb0206408c53782070eda141a0c1ca2d06c228a20a1c35b020901e6005800513ce27ac4ef84f705d21e9c3a7916913c205d40cd815b13d1002e00282690016) (q (ReplayFast.packedGroup 6 0x46002853f0011000e00280070066000c0028009001600040038835124602542e680b309860bac35e90e7051e2fa400e8be08007002c00081d107ba008c005800101fe130c0048005106a0254637801d102500060028009002e00045588959000a0024000800315c2005c55882e100162b8c29f8ac31f2e36843f44003800a002400b80011562000c00d925f15c649ac5614001802e0014004800b05a2007c008802b00820b840ac8001006214dc3a48da10096023a018cacb15a22b2446b8ac6805700440058017000a002402382e10062000617081bf052a0114000860902e500460058017000a00240df816500560c0400183a700222aba015c00b002e00140048007124621f441a803b04cd007e00b80050012001c0058485003e00ac02c8959157e2abc121853721a20e9a02cc53f000900ae0058005008e0b840158031806214dc569919f15a100c63a38749203636840a38f9715a100ae0928083052a24d40b98044803f001400480070066007a00bc00b045e005c015809b002e2b64005802b15c2411c3f0877b000e121412184ab15ad00ae00280070066005c005838b004700140048007003f10242bc811302f215bc13d894c802f00240028031002e002c0e8822f037e001c2048027003e00f424284830056008a01ec1bf004e171417f856f0d8621841c9858d124a135200fc4090ff6007c0158b088063005c00581d1045e00c401e869d000a0024003840911820d4c00f884e807b0b5c43e88db16361bc45684031961e467c586401f818e031424280fb010624d4197926708920e5408f92770d8e210200bc005000e00cc1178005001206fc0b28835012a0d4a009c543094a2f9a004c00b0026007c0828005002e001c2048079007a037c0188bef17ee0b2c16f82a9001100c606f8005000e102400b8079003e041400982f50986002c16886bd05120a3c02c806500d2120c0184065855230142d28bde80b3037c2618105111601f46078be10cf21694606403d85ea002c13084a51b361e7405880bb0dd6034c8798c7480770a3c2e68aae8027001c00f8005002617345584013807a001c00b801f020a002c168803b0026037c020cab7157e212c55c401380160b4400284bd04c21e7437590230026038c0564013802600aa01dc00b05a20014154803b01be2aec1d385a50f4e16dc557403b800a0aa408282e90812002c22784bd04c223dc3cd879d051241f437590e7202a025407282c501a61b3405880250076024438a8ab7156a0c6c3de403d800e005c0028033881201e2018c0410b2240d200fc007002e007c00581d109860014204807907ba00c417a8033055200f482380578fae1f8480f86b902ae0ec4409403d84f231d2019cc7d0fea31ba018c00b000a0f740e8803105522ebc5d38057174900c65d484ad1795008e01e8b08803f008c0028017000e102403c800b03a200c400f803305522b6c5658843161900ce0198ae115b22b5c02bc8d5208d00ce174809711b62c142558afa803f002c0028aa50552007a018c0310066169456d8073161900ce56e8073162500c655385a51549008e0028017000e102403c8022805700cc5864023801609841c0809715c1007e54e8aa31542025c25540178056001c00b869d003e021c00280230062037c4608110804704140058023094a366c05d8cca804704140bb919f07b6037c609401f802e1a7401580870016001c002841b118200c400f8bb118da222c63b401f803e0f6c4a880db18e9007e46680db175d005e011802b000e001400f803101be005c088401f800a001c2e680070056008c082800b0812015c04a801f01a5015e87386e9130a407c4904023801600ac043841b03a200c4011844b1751008e0028007045e005c261800b00ae025405380a310261ba4375901f20361e7426c8023057231da011c6e92036130c00e8c7100460d5c0418625105a00b202bc59b05ca10240f580d3038203243d2806d037100c604381771b362ec405d8c76805700ac00580050062041402b804701be04742354047957e467c5604031800a001c015869d1182002c299804715c62a745708ad715b201bc01840478a66240c04b88db00961362015c02b008e015e0828ae315620bdc0bb80de808f001401580070b9a041455b8ac1002e194455a402b845e001c002801700562b8c54e8ad715b20bdc3ab402b80160b5c148802a802f0b94204832b1a9e005c934856f0b962532015c53312061b7a003c007000a00ac02b82ff037e07c4005810b12b2009c03b80b106a2011c02c8beb04ba300202cc4c3000a01dc16b81d10102317c62b8c59208e016481180648103130c17589a6808f2b545598aef02860e041738aeb0ff62b12015c0570102130c0058007008e02a405e810505ea02fc227802b1802098c5f582df21d2142c7db919d02470c8c3a440bf820a0bd42528c5f1946265c61d40bd8016015c0038081008e02a405e80bf095a066462b40bf8016001c17a822f04c61af462f40a98152041417a84a505ea240464c40a985ae074405e82f50152317c62c83810b4a316a054c4ad0152327c2d28ca2817b0dcc5d1404780ae001404084c30016001c172869b05421a0425a80bd017e0744082804705ea098c47b8bea817f32545db888b191d02f634d82a1096a125421385090b360b942768623017a) (ReplayFast.packedGroup 6 0x37a080c1bf019e0344080885f04110a9610a81728547012403c844f00110a86266813484fb18049204265a0b6099413e8f06853f15443ef429d8ad222fa01ec69d00790a6e330865f01650a360729014809b0b3c02683048503060c0ac82010ab6078213bc19b009209dc03c427d86ca3c62132c37109a5063e17e897082e309f40c7817104c909f60c7827d06da0d7c784427d9dfa0d9c7e041a1834206e213dc23501ee0bd40d642118c520bb44bf40a3a0ae219a02dc04902e5015602a805b1ead01ce039817500d20cec05182111339064602482910322057c0c04191803a0a440af82890502016413d853f03221c34185827c851702ac08442238d5a088a140c291036d09f6148819484f70a440bc4279833609de0b2832902b109d6194809f00f207fc173910884e7149c29685ea84e3037c4cb81fe809702fc17c81a90096036a135c45508f64a8a134c23504720c12133c22921ae04d2131d135073a3852130c30d0295097610a8228849b03dc86b8110833f02ac2ce819e849710e489a400180021ee2122c00107f1090e00087a2848300044cd423f8002394211ec0011d6508ee0008e6c84730004718423580021cfa119c001126d08c60008b2884570004554422980022f5210fc0011975086e0008a7a842f0004657421380022e72103c001148508160008c3e8407000461c4201800230ba0ffc001189d07b60008c5083d7000464e41e780022c2a0f1c001188d07860008c7a83bf00045e441dd8002333a0ecc00116ed075e0008ca083ab000458841d3800229d20e8c0011901073e0008cd48393000457641c1800227c20dec00115f106e60008ace836f000455e41ad80022b7a0d4c00112c5066e0008c688333000462e419580022ce20c6c001180d062e0008c18830700045fa41818002307a0bcc001184105de0008b4482e700045bd416f80022a4a0b5c00116dd059e0008b6682cb00045aa416380022dd20aec001141105660008a528297000453e4147800229720a1c00114c904ee0008a72826b0004663412580022692091c00114d904760008cbe822700046214111800231ca085c0011781041e0008a1e820b00045e740ff80022f1207bc0011759039e0008b0281c7000460840df80022c5a064c001194d02fe0008c88817b000458c40b7800232f2059c00119b102b60008bd6815300045be40a78002325a052c0011921026e0008bfe812f00045dc409180022d82047c61d0bed02362cb8e5c810f0bb488440818c722e5203fc27b057a083a03ec7ef0dfa1fb435b84cd017616cc0b1808d07e901e60008c8680e705d4170903f03fe465a034c2e10532380412282c70ad208a4142406783aa075c0ed8f28801b00040048a5300022eb456f800118e62fd400687f5190d015e0048022809700046448db7190d006e0008b9d042a2d12004c001001200340258c1a8013002402b8001001a019c0348073003601de000873f11b501ce000873f05223a2c1678a7b13e2290c32f86030a220884245873880d3019c00e8001001a01a4037821517a901be00087b911b501a6000861080cf000455e8a33132e2f9410a801d0219015e0048001001a019c02b843714f9015e0008eb300ae236c66c405780020a44314805680cf00047598c21183e28cc07b91fe801301a402480090002012e66a8001052229d482387e30e9e43a45884009800201a4025804900ce29ec5bd8cd9162e0a4416680010992331c00082eb21d21b543a38bd5203e06fc004802680cf01a40378291208e1f743f086b90d6a1cc430182cd11b6204c15182e90482019c32e406f800212b44f840698002012460f800118360004024804b00b2308459c8abd00020b440378407019e30446038399003e3064034807f021901be00084c905d601bc728911b0fae1f8480f86b902ae0ec41e1406f8002265c5f2801d021a01a600082d105d61324210827f223617fc2fd80650ca6193c144890b1822435c05d86f70df61be437586b70f161a9c1e180e5007202945ff834102a61164083848d01e20fd436c85b10b561a82032c2eb05a243a428581230e8d01660008a3280970124025800105da10dc53a88db19a9015e6db8655162d012e00082ed1836242c60f8a330c52131c8ff818d0fd21fbc37586fd157a0b7c176818108990126000800c808f15c4351404589a20bfc29e820b038e11ba020c04900823fd41b68fd280830dc487a403d8002187472890028077000462e829117fd00ce0008e0a8063198c031402b80022fd46438adf185e3674644402380022eb40d68ade803f132409f865f094500762e282ff03220a5c3af904f041618ec3f982bc8037313c2198b16802f0004617843315bd004e876842c80230004664400b83520b240c2400981621a8a003c0b100fd001615791448007228c37b40018022002c0048005002e000c00084c3037e001c2048027016200f424284831b360adc14d82f10cf230aa005c0110016001c000800500120bac35e828f07ba005c00189590812004c5f184830079005e00280070b9a000c0088017000a001c204869d0002130c00588c100362fb44798bdb17de2fdc5fc862b07f608c4073401b8986006c17c8057208e30c46358c750c5602da00dcc8b1866411c1788056802f002c0008005000e0bac1ee86bd051e17345f3919f17d1)))) (q (q (ReplayFast.packedGroup 6 0x4a6001800107520134168825b045604a402d816b0462236c86b86f70dd6408c02c86a70786446c33a81bb0aea00e405085ff0da104a600180010092013410a822900de0c2c14a8493203e041420386a90b7602c4081908501a602541e186f30fc603040cb812903bd048e085821501dd004e00981d8820f15ac2d740038006060c0d6804900f2013482387d7203e00741264003800625640b28295044a34ac24981d1009a012403c82fd027a05f42e2868701ae1f8435c827702220f0c04a810703c2020c0b6802d02d242d420b83330332091a083c7dd0f06171432f8601081607942148495063214f41bd825f079d035e02480790dce3fec3c2858103c2066c041816880070134001811080b30b7c32f813d0dd6408c39386a70786446c7fd803901ae03c42fd8222800706b407b82f50926074402480790176000c0b280f7035a0bd403c83c70d51000e14a80030d51013602c804d02ba01cc03040f5852a06140c881dc80b301640ac829102b203d408381c105d6048c024821b05a61b5207ac061009a14fc0ae406182b201340ae820701ea075c0a580590012051c2688061020d052e07a8159040e048c0e0828f009a057407981750b9a0a640fc810702b609140da80bb0bbe3d4207ac0f5020e051e09181590092086c169820703820bac09dc28f0da903d60ac804d02ba03cc004888902b2012410d8207024607042668260809b03d4103804d00b204ec0af8106809b013407a82070276041c3fd81d2827708540ac404d82b20a4407a820702b208bc004811f0092086c0a582ed059e0c1402687470e92050c80f901b2046101c914813b01060704023924306ae085405885a70c4a041c0ce814683a708bc004815881eb096c0198159051e070417382cf237a3edc3a387490276407c80d90230b7e48543c281d30296050c13284d101ea048c26682150a16055c0838103016217144b691f484cb056414781c1090204ec4c3868b042a052c3128871020d01ee03d810884af3c5c0f98fe4846f02ec11b40ef81de066a018c2850061094641782ad211909060bc86030165005e00b8182843f02fc3188200831b012439a40ef82ce087c1208205031a0a3c17382d3060a1d240778142831b210c0c64241843e09040a1825111b60632128c167043e02440a1424185d606f210fc049043d08de266840b021e05343ae825681171a74014401f8dee407c451874712cd004e26482eb027e0b4c32f8ffb0026007c20587d70fc203b43bc901f131e1ae42dd81570786022c38483ab237d08ae0b782150455004e0099004845b05940bb81d902de0ef40ae4221826210d4064409f8902027a108c4c7042100ee1b7803a84130db401d420386ce00ea0f9c363007507ae1af803a80e312040384189851e35e2039c29700e501162e2804481470cdc05140eb895e03aa040c4d1010104be17c8188823309340d6406f80de0432038c41500e2452c08c812e83af012434e41c980f206b41e187cb049906662af8553019101060208395007505c61298306829b0d0401d4131872604c20a3c09309c600b2098c2650075046e139918081930e440b8803a814f444401d40a588c2122422f409f89660b7c37590230846053437384a7023500ee01d8198813716141e2809f1ed5025e098844881230a54128403b812e080c14782e70076024402480c905a646f47db87470e9207ac80f86eb20461e140528407028e073401b83c30d4e17e42c0809501ca125c7be848103e6075a04bc04901920724175809b012e06447db80a7028e1334104409b844200ee02480c90076025c0e4814705d6236c079809a8077029c02480c905a60ba401d822d04060a3c11b403b85d2012406482d3007608de36a81c8845b029c02480c9052a0b841128147068e1dd40e44221842a0242104c8db00c907fe1df84e0829f0e640a7404d85da01320f9c5bf0391079620587d70fba48644c5417d8a7e101c1fb815f0092002403c8111033605940c1817d03c9077688f8e1e80ff170c03f406f81ee01bc08341cf81ce08ac50080bc830f111489240db85b2036a036c06d231905f6120819a811f047c31b822d229a023a0a9c27900f1019e16982dd02c9018617f853d0b8a06fc11b820a806701240ff80330d3a018410d8181044201e414782e7001213440ee80df045243a42e28747203e1cdc49e80b10542055a030c07903fe0a3c14c821b00c206d42ec80df21d21d24375806702e60a34332406780f243a43a486eb0396019c04a88d080c3086c14c869d02fa01842e980df00f207fc147827121d2073c3a38045203e099a030c07902ea05cc167817b03fe0a3c8de80df04361d1c1de8275203e073c10f841d00c2064c1334061805a024c12e4033809200cc0f9807903fe0a6410d828f0412073c31680df021e16fc37c873b0f1604d40308153030e352c06441f380f2037c11481f3054a07e614c85fd0ae601ac6a341f383fe08a414c8135017608540b985fd00d217340ba8773210603240ad828f06723d3c76f83631e9900ce024807903fe060401982a3039e086c104822903bb086c110807905ce037c40d8eb101660774268813521ae07cc37c873b04da09bc0818dac83e7120409e8221059a0b9c86b80bb099a1bdc37d86f90d6e1cec0f981f90e4e12441fa833f0ea1082644480b31036) (ReplayFast.packedGroup 6 0x66a01ad28b019e175492d4031819e101c00680270b8a08340c982b1057e0bfc3438025009203ec0a98031025a120490389a1001100c62038049001a033c20480270b8a08340a98193004a0bfc34380fb229e00c415882bf027200d40048147049e069c0214035838e171474e89251056177c0bf81b48063009402481370256054c2868090805713340324029a19a0292010c5c5007d005611d823d035900362038409002a17442eb85d501a202345fd8029001a00ac09b8021036500ae0068409002a034404685d117f600a4024803c801b102400a80d1011a17445fd8029080e07a485585d500920034240816d229e04040d98e671d06025a006c409002a034404685d117f600a4024800d001214fc015402980520092017c21302260f6c0f640298b8a16f400684d1090210542378476804301242ac914f0146008473385cb09e2070c30c885100a9008629f80f300ee00ca00ac02f00921024018869d01a2033c00a8021025200ec099812d114208e412d853f00b2015c0fe844f1e8e3b941358f44802b034404680cf009200c434e84070812028c8558339009e00d41288015026e04ac14b80290a5e015a01dc409004204dc01d404f8ee61024855849f009e06d202ac23f01c500862048fd5014e008478e403b9f6a018c7d64029819e012408080288063144c0184035853203f42b985db0cc900c6012802f01a20234018829901fa2292018c02500920034268848103de47d431c8633224a049c8878030805f0124204914f005e00d490f81b3238e0834014c02900b100d6144802f0812453c01a82e10e5605d414985db22f607a42a481fb012a3a8413d804d2212008a01ac02f0812453c024803b0a7e016402a811700690156204914f226a44b4037808a807700bc2048049080e015402c803b00ba44d41258ea10c660a1440a81ab03f501762a2800c80ab00cc8a78049037e41841068369018a031c03b82ad225a03ec240837f0776112201dc409229e012401ac0cf011500be204914f0bbe1cac0d981af080e42ac2a585dd00920344017913509f6186c09b80490d3a025c012402f90be152c0d9872b00921a7401284d1082a1a642378141005d00860e5840903e600ec01080490bb6177c01a91c7229e0834014835d00b100d62ef85db039610240f9803b004204947f792951f42069c0f48f85019a015401a40218812175c2ea8fff1fd60d541e0914f234e3dd48038fa31eb200840fb87c4804b053c02e80130812121c203811d2162010c08e801300ba1024243840721620092021c263014d009620485df22f63f5402f8f1c802701a40ae805d0296007408480c1055a0ac402680250b8a082c10785e50ade069c24380cb0292010c00981628183052c01285c50bca0bfc343815d009a017408e814f003a0424090806900ce19a40a480c10dd6408c1a386a720920afc16080e50bf2483412a817b02e1030611a85c50dee055c0588027041a0afc0d3819301f10096026805d02ba0074084806900ce056401286eb0de61d243f191bd0182078a012c14f02ba017400e814b0d4e0f0c072809501a6009409c84870ade0cb46a5415983c20744088820108ba03da0a7c299023904c62b78d4b0f6a04c20a5c01d00ba05740848121029616040a78487009a052411a8286829f01740ae81090242052c2c0856f1a961ed4064871701a6013405881490dce41bc351414b851216040ae805d003a04240268149046a00da0a4c1e103a21474100411d809a017400e8009040206b40f081d11d72060a036c06d053e3bb2084c1e7035a06840ea4069809a00740ae805d02b206144ac827b023a0a240a48109003a01740c2804d02ba0a2c03487730b9a0cf424380728293007402e818512b209ec026815d02b2048408e828902921734243411d85be052c08e814e829309ec2b981750292176480b922d0f2d042602e801d030a2564026815d081203440be8108830b0024140417d812208040d681e103a2044411b80f682db1754053405d80ba057600e8032823b1b5408e414f9f6e077a08ecfb702390176026815d003a053c02e8159835a056412182350399017616f805d0c0235ac08884cd003a0804178866f049a055c4ac80b11ff6054c3f084070d7203a63d680d280bb007422782350c0203043d487d30fae08cc08980e901da407c266815702aa017405a882082bb053c00e822f03ce07840f1828f00ca133408e41598c02079a0a7c01d00ef01340a780770501053e11c8183031608d47db410d821a08540ca414b83c208040e8862d04f9051e85584e082533f64092cff103e63c8207fc2571fa1038e7918fdb03e63fca02fc1f31fd100d601a91db00bd024614c8008811f023c0f582031e05023e78782091f8d01ce7ea8ff904123c72037c857115d018e0f98ef480a7014c09a816b003a0044031804d01ce0c2c2b8901b24561894185901f1b06040c18b821501fd018e026812501c6036c0734053803a08f4026805302690166037822880a7236c04880e2803b000c00e80010092018c12d804d0246014c115805904520ca41184059842a016c0b588db21ae1bdc02c81a503ea053a029c073052e01240018009115e134404785bd00a5018e00180630ff6057c00440638092000c09480ab080e22042ce819f02b6229c29a818f0b82018c039808f0011)) (q (ReplayFast.packedGroup 6 0x16000801d0045000e0008049035201e40d6804d000602fc00280db0305001600180bf035a002c0114001801a003c0178001009a001400e80bd095a00540bc80b1003e011a002c00d0002004400980050b3a02ac0ad8881033e229c198801902ea002200cc66908de01c2002c00f005e00040068011002608d402682d3003208e41348005006e1d2401085c50b0239340d385e4803303f414c86650b0201ea002c00f005e00040e580ef001a00440098235009a0b4c11c800904d2442401b81cd09a2105424082490e920ecc1d685810bf21bac3b3901501ca11248e9885b1d0e352a000c0050002003c01780490032004434e80a9016e06442c2815f052e3ee412084f301863eea00cc01d000217140068013000a006c0048091004e00640128485026100665928019086a4a22013c00d002603f4015817b212a068c06580268057003400980fd0b8a0bfc3438049015e034c03689350192089c20c856f0ad204b484d8449092a429c29e40259ef645d42f2401b846a000400d804d00020bfc2e28d630c660204006801309021a1c007802f004a00ac0168045124a01fc15e806b01f6443c44c857e805b00342b585e50a5a0102015c049224a1b1c29585e4804b1204944882b0ada073200dc2ff0b8a358c319800d0026120420a82350d0e003c0178289048608e407e9289020e0134081882b00fe05ec59280b10196014421d815108461bda002c0050002006c0128005001a004c00e8235001e00bc11c8034804b0034009842f01fa13fc1b480250c1e08842ec86770539009614c800d002603f4049825904a648340168227025a038200dc01d0b8a0bfc0068013111202242f480090122153c32380fd0be2337c1298160800b0004008815f0e0600140044001801e0004054821501590006000800f005e00340098421003a0134018822f0036048c115832902ee0a3c01b802b0049006e0068013001e00bc00e8001006a0a3c00d4035809a0b4c8848037060a076c3a4809f045900c6007802f009a000446d810c805f01240ae80b2801f0124342869d001a003c2f585810bd2169c01a82d300220bb402680370dce14140c89055039d003e0078685002200d4169802f03aa10dc108922f036e0a240c887e9009a228c115402f801e01243428011001a00bc0c8805307b600546f28104805f133c342803505a6012434e82ed001a35bc2d385e70b0213a2007c685001e004200ac011002a02f401a804d01a602541e180870dd2406c0c881ce802b00d402680e90092004402986e9203e435c37987e30dd61d2401a82d320360054056878f06ae193c82440158dd61d24008823d006a0b4c0c88304802300d40268031005e00fc02386f720461b9c2c08011007a00541698039203e013c065830b04d246cc01d403f8062005401a802f007a01342b880b1009e010c01f8d7d0225013e00686e901d1010e05a80b9009a04fc16980490536407c80d898f02aa00fc6be8357248616b42d483e70eee114c2f780dd022a1b9435283e90f5603b430387d2807f0a3c0f64039809a15c409f81f105a6012414d87470e921d3c80f898f0dd6408c6ca804702aa0f0c35386e72236071401c808501aa1c2421286d70d96243c050403d806200bc00a803505a60c143a3901f008e02c43a486eb001a03a4026402f806206e405e80e7005e00d2008c0350062004407380bd037200be1698188802300c401a802f002202b410a80a9009a0f5c86b801f02f100be2b88031006a0c340174031840206b401881d1021e00542dd803103a2087c08880bf099600546b24031889e00d402682df035a04fc08880bf09960804024829b0d3a40046af87e90306408c802904903c217e42fd8481082a03f47be8447033612541cc80311ed21d0403e8218807705bc0bb80a91036013201ac04d00660a5c01a804900f20604059803305a2037c09a83db052204bc02c4035809201e4019803500b608540af8228806b012403c80b30066037c09a80f507b608a2012c16b0b0a085a007c56f000b0034007802521b20124002811f089e096c01a803b026600f4310825508ce0efc01f403d847e3db47bc826b1e4500ee0399159023500d60248295026e00f2007c2970902020c012800f000a087408f8073027210f48ac8273067200d48a79193050611b431f87b0806b47d423c863f048e229c0b480cb00e9009601a84810092009434e4035806a1e340eb4035823e453c01a8297050500d631e81d6800b001402480350c3a124c34e40358092169434e4005852e00d4024861d044a047c006803b050600148a781ff007f023c07f403b831a126c29585ea806b00d48a7811f090211e431b92890092448c6c880a6806b047c2b282830c6e18fc240803523ea12544c0800d2512364406185ea806b047c141863f0c6e464c2b28481027203f421f80350cce03ac23640359b223a0c0d84031828a3e92006c0310092101c006803f007600d4194804c806b0034018840707ee00d40bb801d009d00d60068165006208c4174816b00ce04ec0b740318092101c00683f7006200d4019804300c2054c02a805710360172021c167033606f405b804304090176054809b0021015e06f816f0136039a02ac0330226026c0bb404f8152059c0b5816f07e608c2021c891028500fe0b9825d00f100ee0858167042a) (q (ReplayFast.packedGroup 3 0x4c2108001000e200c0d6820102220bc42668009045e03f413f911b0bf2384c0e8810f0c5a053401485be8013080433480490472060c00b921303a2039426884150902384c0c38070800f00240028003006600040248153035a08040c182f1208e04443eb84cd203e093400381568013000c01982df027a003400280130842197c0008049045e06a40d6820103360bc40a989590222046407b81c9099a0e6437b86fb0176027404c827f0dd606943a086b722361b9c35383f10bfe17ec2c180d901e20d0c37040058022000e001800102ca007405f8049035a01e40068005009a012c0c18295044a34ac6dd87d701ad) (ReplayFast.packedGroup 0 0x4d000600cc16f800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36471 : (runProg 6 (evenMask 217) (s36471,get4 s36471 0) p36471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h60 h64 h72 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s36471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4122 u78 78) u79 79),(R Z7825 u44 44),(R u1 Z3 1)⟩,⟨Z1167,(R Z5093 u78 78),Z1167,Z1167⟩,⟨(R (R Z2053 u8 8) u56 56),Z5615,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u60 Z2958 60),Z6502,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4236 u79 79) u112 112),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1409,(R Z5208 u79 79),Z1409,Z1409⟩,⟨(R u76 Z2272 76),(R (R Z5738 u96 96) u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3208,(R Z6627 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z510 u78 78),Z4436,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u24 Z1611 24),(R (R Z5286 u79 79) u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2515 113),(R Z5992 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z6844 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z926,(R Z4560 u103 103),Z926,Z926⟩,⟨Z1850,(R Z5510 u96 96),Z1850,Z1850⟩,⟨Z2734,Z6184,Z2734,Z2734⟩,⟨Z3708,Z7523,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4147 u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),(R Z5113 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R Z5646 u112 112),Z2136,Z2136⟩,⟨Z2997,Z6534,Z2997,Z2997⟩⟩,⟨⟨(R Z270 u8 8),(R Z4328 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1472 29),(R Z5226 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z5774 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6658,Z3318,Z3318⟩⟩,⟨⟨Z554,(R Z4470 u96 96),Z554,Z554⟩,⟨Z1730,(R Z5420 u96 96),Z1730,Z1730⟩,⟨(R u49 Z2532 49),(R Z6022 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,(R (R Z6880 u64 64) u68 68),Z3546,Z3546⟩⟩,⟨⟨Z982,Z4620,Z982,Z982⟩,⟨(R u109 Z1905 109),Z5531,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6254,Z2778,Z2778⟩,⟨Z3761,(R Z7604 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1329,(R Z5132 u78 78),Z1329,Z1329⟩,⟨Z2182,Z5679,Z2182,Z2182⟩,⟨(R Z3046 u124 124),(R Z6568 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z324 u8 8),Z4363,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1494 93),(R Z5246 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R (R Z5823 u103 103) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,(R Z6688 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4508,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1770,Z5445,Z1770,Z1770⟩,⟨(R u49 Z2586 49),Z6072,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,(R Z7017 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4674 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,(R Z5554 u112 112),Z1961,Z1961⟩,⟨(R u120 Z2818 120),Z6371,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3821,Z7735,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4208 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1366,(R (R Z5157 u78 78) u103 103),Z1366,Z1366⟩,⟨(R Z2214 u44 44),(R Z5716 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6598 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4404 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),(R (R Z5266 u79 79) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z5931,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3420,(R Z6739 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4532 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R Z5468 u112 112),Z1821,Z1821⟩,⟨Z2626,Z6130,Z2626,Z2626⟩,⟨Z3651,Z7245,Z3651,Z3651⟩⟩,⟨⟨Z1140,(R (R Z5060 u78 78) u79 79),Z1140,Z1140⟩,⟨Z1987,(R Z5590 u103 103),Z1987,Z1987⟩,⟨(R u120 Z2887 120),(R Z6422 u44 44),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3878,Z7772,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4132 u78 78),Z7844,(R u1 Z8 1)⟩,⟨(R Z1195 u88 88),(R (R Z5097 u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5623,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z2965,Z6512,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),(R Z4250 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,(R Z5212 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3234 u64 64),(R Z6636 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z528,Z4447,Z528,Z528⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5292 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6000 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R Z6850 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z953,Z4583,Z953,Z953⟩,⟨Z1858,Z5514,Z1858,Z1858⟩,⟨(R u120 Z2762 120),Z6202,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3716,Z7540,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4159 u78 78) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),(R Z5117 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5655 u96 96) u103 103),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u60 Z3005 60),(R Z6542 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u72 Z286 72),Z4334,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1477 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z5782 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3323,Z6666,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z594 76),Z4480,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1737,(R Z5426 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3559,Z6948,Z3559,Z3559⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4632 u103 103) u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1924,(R Z5535 u96 96),Z1924,Z1924⟩,⟨Z2801,Z6270,Z2801,Z2801⟩,⟨Z3765,(R Z7631 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4193 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,(R (R Z5138 u78 78) u96 96),Z1348,Z1348⟩,⟨Z2186,Z5691,Z2186,Z2186⟩,⟨(R Z3050 u124 124),(R Z6574 u44 44),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4369,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1498 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R (R Z5831 u103 103) u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z6696,Z3359,Z3359⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4516 u96 96),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1788,Z5453,Z1788,Z1788⟩,⟨(R u49 Z2590 49),Z6080,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,Z7087,Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1088 93),Z4687,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1969,(R Z5567 u112 112),Z1969,Z1969⟩,⟨Z2831,Z6386,Z2831,Z2831⟩,⟨Z3854,(R Z7741 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4212 u79 79) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1376,(R Z5164 u78 78),Z1376,Z1376⟩,⟨Z2224,(R (R Z5720 u96 96) u112 112),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6606,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z466,Z4417,Z466,Z466⟩,⟨(R u29 Z1555 29),(R Z5270 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z5956 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,(R (R Z6772 u44 44) u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4536 u96 96) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,Z5480,Z1828,Z1828⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6142 u44 44),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,⟨Z3675,(R (R Z7277 u44 44) u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5064 u78 78) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1994,Z5597,Z1994,Z1994⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6432,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,⟨Z3882,(R (R Z7781 u44 44) u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1199 u88 88),(R Z5103 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2096 45),(R (R Z5627 u103 103) u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2989,Z6520,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),Z4316,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1426 60),(R Z5216 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2309 45),(R Z5756 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3258,(R Z6644 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R Z533 u12 12),(R Z4452 u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5298 u79 79) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6008 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R (R Z6856 u44 44) u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z967 84),Z4600,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1867 u68 68),Z5520,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2769,Z6218,Z2769,Z2769⟩,⟨Z3735,Z7544,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4166 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1309,(R Z5121 u78 78),Z1309,Z1309⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5661 u96 96),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3018,Z6550,Z3018,Z3018⟩⟩,⟨⟨Z300,Z4344,Z300,Z300⟩,⟨(R u93 Z1486 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z5794 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z6674,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4488,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1755,Z5433,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6046,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,Z6982,Z3566,Z3566⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4652,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1937,(R Z5541 u96 96),Z1937,Z1937⟩,⟨Z2806,Z6286,Z2806,Z2806⟩,⟨Z3794,Z7699,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4198 u79 79),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1355,(R (R Z5142 u78 78) u96 96),Z1355,Z1355⟩,⟨Z2204,(R Z5701 u112 112),Z2204,Z2204⟩,⟨(R u60 Z3061 60),Z6582,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4380 u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1503 29),(R Z5256 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R Z5846 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3378,(R Z6706 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4521 u96 96) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1811,(R Z5457 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,Z7120,Z3620,Z3620⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4702 u112 112),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1974,Z5575,Z1974,Z1974⟩,⟨(R u120 Z2869 120),(R Z6400 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3864,(R Z7747 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4224 u79 79) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1383,(R (R Z5171 u78 78) u103 103),Z1383,Z1383⟩,⟨Z2235,(R (R Z5726 u96 96) u103 103),Z2235,Z2235⟩,⟨(R Z3180 u64 64),Z6614,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4424,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1565 29),(R Z5276 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z5966 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z6829 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z906 u20 20),(R Z4548 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,(R Z5486 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z6154,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3684,Z7362,Z3684,Z3684⟩⟩,⟨⟨Z1148,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1148,Z1148⟩,⟨Z1999,(R Z5601 u96 96),Z1999,Z1999⟩,⟨(R u113 Z2921 113),Z6442,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3886,(R Z7793 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4143 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z5107 u78 78) u103 103),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u109 Z2116 109),(R Z5633 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),Z6528,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z256,Z4320,Z256,Z256⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5222 u79 79),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2315 109),(R Z5766 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,(R (R Z6651 u44 44) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z542 76),Z4466,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1712,(R (R Z5306 u79 79) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z6016 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3521,(R (R Z6863 u44 44) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z971 84),Z4613,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u45 Z1873 45),(R Z5524 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2774 120),(R Z6232 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3756,(R Z7566 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4171 u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,(R (R Z5127 u78 78) u96 96),Z1322,Z1322⟩,⟨Z2178,(R Z5667 u112 112),Z2178,Z2178⟩,⟨Z3042,Z6560,Z3042,Z3042⟩⟩,⟨⟨Z318,(R Z4351 u112 112),Z318,Z318⟩,⟨(R u93 Z1490 93),(R Z5240 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5802 u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3337,Z6682,Z3337,Z3337⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z4494 u112 112),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1761,(R Z5438 u112 112),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6062,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,Z6987,Z3574,Z3574⟩⟩,⟨⟨(R u29 Z1044 29),Z4666,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1946 u46 46),(R Z5546 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2811 u56 56),Z6362,(R Z2811 u56 56),(R Z2811 u56 56)⟩,⟨Z3811,(R Z7726 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4203 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1359,(R Z5148 u78 78),Z1359,Z1359⟩,⟨(R Z2210 u44 44),(R Z5710 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6590,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4392 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1507 29),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5868 u112 112),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3412,(R Z6720 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z750,(R Z4528 u96 96),Z750,Z750⟩,⟨Z1815,(R Z5463 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6106,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7162 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1109 24),(R Z4708 u112 112),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1980,Z5586,Z1980,Z1980⟩,⟨(R u120 Z2877 120),Z6414,(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3874,(R Z7765 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4231 u79 79),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1395,(R Z5182 u78 78),Z1395,Z1395⟩,⟨Z2239,(R Z5732 u96 96),Z2239,Z2239⟩,⟨Z3196,Z6620,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z499 76),(R Z4428 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1569 29),(R (R Z5280 u79 79) u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R Z5980 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R Z6840 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z922 84),(R Z4552 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1845,Z5497,Z1845,Z1845⟩,⟨(R u113 Z2708 113),(R Z6166 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3699,(R Z7396 u64 64),Z3699,Z3699⟩⟩,⟨⟨(R u24 Z1155 24),(R Z5089 u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2031,(R Z5607 u96 96),Z2031,Z2031⟩,⟨Z2946,Z6494,Z2946,Z2946⟩,⟨(R Z3931 u96 96),(R (R Z7802 u44 44) u64 64),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4123 u78 78) u79 79),(R (R Z7831 u44 44) u64 64),(R u1 Z4 1)⟩,⟨Z1174,(R (R Z5094 u78 78) u103 103),Z1174,Z1174⟩,⟨(R u120 Z2068 120),Z5618,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z2959 60),Z6504,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z194,(R Z4246 u79 79),Z194,Z194⟩,⟨Z1410,(R Z5209 u79 79),Z1410,Z1410⟩,⟨(R u76 Z2277 76),(R Z5741 u96 96),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3209,(R Z6630 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z512,(R Z4440 u103 103),Z512,Z512⟩,⟨(R u24 Z1617 24),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2516 113),(R Z5994 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R (R Z6847 u64 64) u68 68),Z3489,Z3489⟩⟩,⟨⟨Z927,Z4564,Z927,Z927⟩,⟨Z1852,Z5511,Z1852,Z1852⟩,⟨Z2742,Z6194,Z2742,Z2742⟩,⟨Z3710,Z7531,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4148 u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,(R Z5114 u78 78),Z1278,Z1278⟩,⟨Z2145,Z5652,Z2145,Z2145⟩,⟨(R Z2998 u124 124),Z6536,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4330,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1473 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z5777,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z6660,Z3319,Z3319⟩⟩,⟨⟨Z558,(R Z4471 u96 96),Z558,Z558⟩,⟨Z1734,Z5421,Z1734,Z1734⟩,⟨(R u113 Z2549 113),(R Z6024 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,(R (R Z6882 u64 64) u68 68),Z3547,Z3547⟩⟩,⟨⟨Z988,(R Z4628 u103 103),Z988,Z988⟩,⟨(R u109 Z1906 109),(R Z5532 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6256,Z2780,Z2780⟩,⟨Z3762,(R Z7622 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4186 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,(R (R Z5133 u78 78) u112 112),Z1330,Z1330⟩,⟨Z2183,(R (R Z5682 u103 103) u112 112),Z2183,Z2183⟩,⟨(R Z3047 u124 124),Z6570,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z325 u8 8),Z4364,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1495 93),(R (R Z5247 u79 79) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z5826 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,Z6690,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4509,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1782,(R Z5446 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2587 49),(R Z6074 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,Z7029,Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4675 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,Z5558,Z1962,Z1962⟩,⟨(R u120 Z2820 120),(R Z6374 u44 44),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3823,Z7736,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4209 u79 79) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1368,(R Z5159 u78 78),Z1368,Z1368⟩,⟨Z2217,(R (R Z5717 u96 96) u103 103),Z2217,Z2217⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6599 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z455,Z4413,Z455,Z455⟩,⟨(R u93 Z1533 93),(R (R Z5267 u79 79) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z5935,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R Z6740 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4533 u96 96) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R Z5473 u103 103),Z1822,Z1822⟩,⟨Z2628,Z6134,Z2628,Z2628⟩,⟨Z3656,Z7257,Z3656,Z3656⟩⟩,⟨⟨Z1141,(R (R Z5061 u78 78) u79 79),Z1141,Z1141⟩,⟨Z1989,Z5592,Z1989,Z1989⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6424 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z3879,Z7774,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4133 u78 78),Z7846,(R u1 Z11 1)⟩,⟨(R Z1196 u88 88),(R Z5100 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z5624,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6514,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z207 1),(R Z4251 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1414,(R Z5213 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R Z5752 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),(R Z6638 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z529,(R Z4449 u112 112),Z529,Z529⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5293 u79 79) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6002 u44 44) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R Z6851 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R Z957 u20 20),Z4584,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1861,Z5515,Z1861,Z1861⟩,⟨(R u120 Z2763 120),Z6210,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3719,Z7541,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4160 u78 78) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R Z5118 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5656 u96 96),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u60 Z3006 60),(R Z6544 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u72 Z289 72),Z4336,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1483 29),(R Z5233 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z5788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6668,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4484 u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1749,Z5430,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6030,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3560,Z6951,Z3560,Z3560⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4644 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1931,(R Z5536 u96 96),Z1931,Z1931⟩,⟨Z2803,Z6272,Z2803,Z2803⟩,⟨Z3767,Z7688,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4194 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1349,(R (R Z5139 u78 78) u96 96),Z1349,Z1349⟩,⟨Z2187,(R Z5693 u112 112),Z2187,Z2187⟩,⟨Z3051,(R Z6576 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4372,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1499 93),(R Z5251 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2396 45),(R Z5837 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3372,(R Z6700 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4517 u96 96),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1789,(R Z5454 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6082,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R Z7106 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1095,Z4688,Z1095,Z1095⟩,⟨Z1971,Z5570,Z1971,Z1971⟩,⟨(R Z2839 u103 103),Z6390,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3858,Z7742,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4216 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,(R (R Z5166 u78 78) u103 103),Z1380,Z1380⟩,⟨Z2225,(R Z5723 u96 96),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6608,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z476,Z4420,Z476,Z476⟩,⟨(R u29 Z1556 29),(R Z5271 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),(R Z5958 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,(R Z6797 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4545 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R Z5481 u103 103),Z1830,Z1830⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6146,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩,⟨Z3677,Z7285,Z3677,Z3677⟩⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5065 u78 78) u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1995,(R Z5598 u96 96),Z1995,Z1995⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6434,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,⟨Z3883,(R Z7786 u64 64),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4139 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1200,(R (R Z5104 u78 78) u96 96),Z1200,Z1200⟩,⟨Z2107,(R Z5630 u103 103),Z2107,Z2107⟩,⟨Z2990,Z6522,Z2990,Z2990⟩⟩,⟨⟨Z244,Z4317,Z244,Z244⟩,⟨(R u84 Z1441 84),(R (R Z5217 u79 79) u112 112),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5760,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3259,(R Z6646 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R Z534 u12 12),Z4462,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5301 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6010 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R Z6857 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z968 84),(R Z4602 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1869 u68 68),(R Z5521 u96 96),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u120 Z2771 120),Z6220,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3738,(R Z7545 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4167 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1310,(R (R Z5122 u78 78) u112 112),Z1310,Z1310⟩,⟨Z2173,(R Z5662 u96 96),Z2173,Z2173⟩,⟨Z3037,Z6554,Z3037,Z3037⟩⟩,⟨⟨Z314,Z4348,Z314,Z314⟩,⟨(R u93 Z1487 93),(R Z5237 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R Z5795 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,Z6678,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4491,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1756,Z5434,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6050,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3569,Z6983,Z3569,Z3569⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z4654 u112 112),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1940,Z5542,Z1940,Z1940⟩,⟨Z2807,Z6288,Z2807,Z2807⟩,⟨Z3799,Z7701,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R Z4200 u79 79),Z88,Z88⟩,⟨Z1356,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1356,Z1356⟩,⟨Z2205,Z5707,Z2205,Z2205⟩,⟨(R u60 Z3067 60),Z6584,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z4381,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨(R u29 Z1504 29),(R Z5257 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5852,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3382,(R Z6708 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4524 u96 96) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1812 u103 103),(R Z5458 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,Z7128,Z3633,Z3633⟩⟩,⟨⟨Z1105,(R Z4703 u112 112),Z1105,Z1105⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨(R u120 Z2871 120),Z6408,(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3866,(R Z7748 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4226 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1384,(R (R Z5173 u78 78) u112 112),Z1384,Z1384⟩,⟨Z2236,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2236,Z2236⟩,⟨(R (R Z3181 u46 46) u64 64),Z6615,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4425 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1566 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R Z5968 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z6830 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z907 u20 20),(R Z4549 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5487 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2687 49),Z6156,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3689,(R Z7381 u44 44),Z3689,Z3689⟩⟩,⟨⟨(R u24 Z1149 24),(R (R Z5071 u78 78) u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2001,(R Z5602 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2927 113),Z6444,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3918,(R Z7795 u64 64),Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5108 u78 78),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2121 109),(R Z5638 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),(R Z6530 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z264,Z4324,Z264,Z264⟩,⟨(R u29 Z1468 29),(R Z5223 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R Z5767 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3292 120),(R (R Z6652 u44 44) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u76 Z546 76),Z4467,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1723,(R Z5312 u79 79),Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R Z6018 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,(R (R Z6867 u44 44) u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z972 84),Z4614,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u45 Z1885 45),Z5526,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2775 120),Z6238,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3758,Z7588,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4172 u78 78) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,(R Z5129 u78 78),Z1323,Z1323⟩,⟨Z2179,Z5670,Z2179,Z2179⟩,⟨Z3043,Z6562,Z3043,Z3043⟩⟩,⟨⟨Z320,(R Z4352 u112 112),Z320,Z320⟩,⟨(R u93 Z1491 93),(R Z5241 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z5809 u112 112),Z2382,Z2382⟩,⟨Z3339,Z6683,Z3339,Z3339⟩⟩,⟨⟨Z618,(R Z4495 u112 112),Z618,Z618⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z6066,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,Z6988,Z3575,Z3575⟩⟩,⟨⟨(R u29 Z1056 29),Z4667,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1948 u46 46),Z5549,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2812 u56 56),Z6366,(R Z2812 u56 56),(R Z2812 u56 56)⟩,⟨Z3813,(R Z7731 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4204 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,(R Z5151 u78 78),Z1360,Z1360⟩,⟨(R Z2211 u44 44),(R Z5711 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6592,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4400,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1508 29),(R (R Z5261 u79 79) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5875 u68 68),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3413,(R Z6721 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z830,(R Z4529 u96 96),Z830,Z830⟩,⟨(R Z1817 u103 103),Z5464,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6114,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,Z7165,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1111 24),Z4732,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1983,(R Z5587 u96 96),Z1983,Z1983⟩,⟨(R u120 Z2878 120),Z6416,(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3875,(R Z7767 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4232 u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1406,(R (R Z5185 u78 78) u112 112),Z1406,Z1406⟩,⟨Z2240,(R (R Z5733 u96 96) u112 112),Z2240,Z2240⟩,⟨Z3205,Z6622,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z500 76),Z4429,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1590 93),(R Z5283 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z5986 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R (R Z6841 u44 44) u68 68),Z3464,Z3464⟩⟩,⟨⟨(R u84 Z923 84),Z4553,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1846,(R Z5501 u112 112),Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z6168 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3703,Z7493,Z3703,Z3703⟩⟩,⟨⟨(R u24 Z1157 24),(R Z5090 u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2032,Z5608,Z2032,Z2032⟩,⟨(R u60 Z2947 60),Z6496,(R u60 Z2947 60),(R u60 Z2947 60)⟩,⟨(R Z3942 u103 103),Z7810,(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4124 u78 78) u79 79),Z7835,(R u1 Z5 1)⟩,⟨Z1192,(R Z5095 u78 78),Z1192,Z1192⟩,⟨(R u72 Z2069 72),Z5619,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z2962 60),(R Z6508 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4247 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R Z5210 u79 79),Z1411,Z1411⟩,⟨(R u76 Z2283 76),(R Z5742 u96 96),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3211,(R Z6632 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z524,Z4442,Z524,Z524⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5290 u79 79) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z5996 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z6848 u68 68),Z3491,Z3491⟩⟩,⟨⟨Z934,Z4568,Z934,Z934⟩,⟨Z1855,Z5512,Z1855,Z1855⟩,⟨Z2754,Z6196,Z2754,Z2754⟩,⟨Z3713,(R Z7538 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4152 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1281 93),(R Z5115 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,(R Z5653 u96 96),Z2146,Z2146⟩,⟨Z2999,Z6538,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z277 72),Z4332,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1475 29),(R Z5228 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z5778,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6662,Z3320,Z3320⟩⟩,⟨⟨(R Z564 u79 79),(R Z4472 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1735,Z5422,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3550,Z6907,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4629 u103 103) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1917 109),(R Z5533 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,Z6258,Z2785,Z2785⟩,⟨Z3763,Z7625,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4187 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1342,(R Z5136 u78 78),Z1342,Z1342⟩,⟨Z2184,(R Z5685 u103 103),Z2184,Z2184⟩,⟨(R Z3048 u124 124),Z6571,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4365,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1496 93),(R Z5248 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R Z5827 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3355,Z6692,Z3355,Z3355⟩⟩,⟨⟨Z688,Z4511,Z688,Z688⟩,⟨Z1783,(R Z5449 u112 112),Z1783,Z1783⟩,⟨(R u49 Z2588 49),(R Z6076 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R Z7052 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4676 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,(R (R Z5561 u103 103) u112 112),Z1963,Z1963⟩,⟨(R u120 Z2822 120),Z6378,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3825,Z7737,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4210 u79 79) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1369,(R (R Z5160 u78 78) u112 112),Z1369,Z1369⟩,⟨Z2220,(R Z5718 u96 96),Z2220,Z2220⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6600 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u93 Z1535 93),(R Z5268 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z5939,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3424,(R (R Z6747 u64 64) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4534 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z5474,Z1824,Z1824⟩,⟨(R (R Z2651 u20 20) u56 56),Z6138,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3661,Z7267,Z3661,Z3661⟩⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5062 u78 78) u79 79) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1990,(R Z5593 u112 112),Z1990,Z1990⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6426,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨Z3880,(R Z7775 u64 64),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4135 u78 78),(R Z7848 u64 64),(R u1 Z12 1)⟩,⟨(R Z1197 u88 88),(R Z5101 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5625 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2979,Z6516,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4252 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1417 60),(R (R Z5214 u79 79) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R Z5753 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,(R Z6640 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z530,(R Z4450 u112 112),Z530,Z530⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5296 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z6004 u44 44) u68 68),Z2522,Z2522⟩,⟨Z3498,(R Z6852 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z959 u20 20),Z4588,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1865,(R Z5516 u112 112),Z1865,Z1865⟩,⟨(R u120 Z2764 120),Z6212,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3724,Z7542,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),(R (R Z5119 u78 78) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5657 u96 96),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u60 Z3009 60),Z6546,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z292,(R Z4338 u103 103),Z292,Z292⟩,⟨(R u93 Z1484 93),(R Z5234 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z5790 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3326,(R Z6670 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4486,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1751,Z5431,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3563,(R Z6952 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4648 u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1934,(R (R Z5537 u96 96) u112 112),Z1934,Z1934⟩,⟨Z2804,Z6274,Z2804,Z2804⟩,⟨Z3773,(R Z7696 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4196 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,(R (R (R Z5140 u78 78) u96 96) u103 103),Z1353,Z1353⟩,⟨Z2188,Z5696,Z2188,Z2188⟩,⟨(R u60 Z3054 60),Z6578,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4377 u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1501 29),(R Z5252 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z5838 u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3373,Z6702,Z3373,Z3373⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4518 u96 96),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1799,(R Z5455 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,Z7118,Z3618,Z3618⟩⟩,⟨⟨(R u24 Z1096 24),Z4691,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1972,Z5571,Z1972,Z1972⟩,⟨(R u120 Z2867 120),Z6394,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3860,Z7743,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4220 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1381,Z1381⟩,⟨Z2229,(R Z5724 u96 96),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6610,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z477,Z4422,Z477,Z477⟩,⟨(R u29 Z1557 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R Z5960 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R Z6798 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z883,(R Z4546 u96 96),Z883,Z883⟩,⟨Z1831,(R Z5482 u103 103),Z1831,Z1831⟩,⟨(R u84 Z2670 84),Z6148,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3679,(R Z7291 u64 64),Z3679,Z3679⟩⟩,⟨⟨Z1146,(R (R Z5066 u78 78) u79 79),Z1146,Z1146⟩,⟨Z1996,(R Z5599 u96 96),Z1996,Z1996⟩,⟨Z2893,Z6438,Z2893,Z2893⟩,⟨Z3884,Z7789,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4140 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1203 24),(R Z5105 u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),(R Z5631 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,Z6524,Z2991,Z2991⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨(R u76 Z1442 76),(R Z5220 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2313 109),(R Z5761 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,(R Z6648 u44 44),Z3260,Z3260⟩⟩,⟨⟨(R Z536 u12 12),Z4463,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5302 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6012 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z6859 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z969 84),(R Z4603 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1870 u68 68),Z5522,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u120 Z2772 120),Z6222,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3739,(R Z7547 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1317,(R Z5125 u78 78),Z1317,Z1317⟩,⟨Z2176,(R Z5664 u103 103),Z2176,Z2176⟩,⟨Z3038,Z6556,Z3038,Z3038⟩⟩,⟨⟨Z315,(R Z4349 u112 112),Z315,Z315⟩,⟨(R u93 Z1488 93),(R Z5238 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R Z5797 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z6680,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z607 76),Z4492,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1759,(R Z5435 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6052,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3570,Z6984,Z3570,Z3570⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4655 u112 112),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1943,(R Z5543 u103 103),Z1943,Z1943⟩,⟨(R Z2809 u56 56),(R Z6292 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3800,(R Z7704 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4201 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1357,(R (R Z5146 u78 78) u96 96),Z1357,Z1357⟩,⟨Z2207,(R Z5708 u96 96),Z2207,Z2207⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6586,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4384,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),(R (R Z5258 u79 79) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z5855 u112 112),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3384,(R Z6711 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z747 u16 16),(R Z4526 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1813 u103 103),(R (R Z5459 u96 96) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6098 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,Z7129,Z3635,Z3635⟩⟩,⟨⟨(R u24 Z1107 24),(R Z4704 u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1976,(R Z5579 u112 112),Z1976,Z1976⟩,⟨(R u120 Z2872 120),Z6410,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3868,(R (R Z7753 u44 44) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4228 u79 79),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1385,(R (R Z5178 u78 78) u112 112),Z1385,Z1385⟩,⟨Z2237,(R (R Z5730 u96 96) u103 103),Z2237,Z2237⟩,⟨(R (R Z3182 u46 46) u64 64),Z6616,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4426 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1567 29),(R Z5278 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R Z5974 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R (R Z6838 u64 64) u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z920 84),(R Z4550 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1840 u44 44),(R Z5489 u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2688 49),Z6158,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3691,(R Z7387 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u24 Z1152 24),(R (R Z5072 u78 78) u79 79),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2003,(R (R Z5603 u96 96) u112 112),Z2003,Z2003⟩,⟨(R u113 Z2933 113),(R Z6446 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3923,(R Z7797 u44 44),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4145 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z5109 u78 78),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2122 109),Z5641,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),(R Z6531 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z265,(R Z4325 u96 96),Z265,Z265⟩,⟨(R u29 Z1469 29),(R (R Z5224 u79 79) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R Z5769 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z6654,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4468,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1725,Z5418,Z1725,Z1725⟩,⟨(R u49 Z2530 49),(R Z6019 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,(R (R (R Z6868 u44 44) u64 64) u68 68),Z3540,Z3540⟩⟩,⟨⟨Z979,Z4615,Z979,Z979⟩,⟨(R u45 Z1886 45),(R Z5527 u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2776 120),Z6242,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3759,Z7589,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,(R (R Z5130 u78 78) u103 103),Z1327,Z1327⟩,⟨Z2180,Z5671,Z2180,Z2180⟩,⟨Z3044,Z6564,Z3044,Z3044⟩⟩,⟨⟨(R Z321 u8 8),Z4361,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1492 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z5810 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,Z6684,Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4496 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1763,Z5442,Z1763,Z1763⟩,⟨(R u49 Z2578 49),Z6068,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z6992,Z3589,Z3589⟩⟩,⟨⟨Z1065,Z4671,Z1065,Z1065⟩,⟨(R Z1949 u46 46),Z5550,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2815 120),Z6368,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3816,Z7733,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4206 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1363,(R (R Z5152 u78 78) u112 112),Z1363,Z1363⟩,⟨(R Z2212 u44 44),(R (R Z5712 u96 96) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6594,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4401 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1509 29),(R (R Z5262 u79 79) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z5879,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,(R Z6722 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4530 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R Z5465 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,(R Z7169 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z1114,(R (R Z5058 u78 78) u79 79),Z1114,Z1114⟩,⟨Z1984,Z5588,Z1984,Z1984⟩,⟨(R u120 Z2880 120),Z6418,(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨Z3876,(R Z7769 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4234 u79 79) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1407,(R (R Z5186 u78 78) u112 112),Z1407,Z1407⟩,⟨Z2241,(R Z5736 u96 96),Z2241,Z2241⟩,⟨Z3206,Z6624,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z501 76),Z4432,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1592 93),(R Z5284 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z5988 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R Z6842 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z924 84),Z4556,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1847,(R Z5502 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6178,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3706,Z7514,Z3706,Z3706⟩⟩,⟨⟨(R u24 Z1158 24),(R (R Z5091 u78 78) u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2035,(R Z5609 u103 103),Z2035,Z2035⟩,⟨(R u60 Z2950 60),Z6498,(R u60 Z2950 60),(R u60 Z2950 60)⟩,⟨Z3946,(R Z7821 u44 44),Z3946,Z3946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4130 u78 78),(R Z7842 u64 64),(R u1 Z7 1)⟩,⟨Z1193,(R Z5096 u78 78),Z1193,Z1193⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5620 u112 112),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z2963,Z6510,Z2963,Z2963⟩⟩,⟨⟨(R u1 Z201 1),(R Z4248 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,(R (R Z5211 u79 79) u96 96),Z1412,Z1412⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5745 u96 96) u112 112),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),(R Z6634 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z525,Z4443,Z525,Z525⟩,⟨Z1659,(R (R Z5291 u79 79) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R Z5998 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R (R Z6849 u44 44) u68 68),Z3493,Z3493⟩⟩,⟨⟨Z936,(R Z4572 u112 112),Z936,Z936⟩,⟨Z1856,(R Z5513 u103 103),Z1856,Z1856⟩,⟨(R Z2757 u56 56),Z6198,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3715,(R Z7539 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4156 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),(R (R Z5116 u78 78) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5654 u96 96),Z2156,Z2156⟩,⟨(R u60 Z3000 60),Z6540,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u72 Z285 72),Z4333,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1476 29),(R Z5229 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z5781 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4476,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1736,Z5425,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R Z6027 u64 64) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3555,Z6908,Z3555,Z3555⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4631 u103 103) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1920 u103 103),(R (R Z5534 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z6262,Z2787,Z2787⟩,⟨Z3764,(R Z7629 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4188 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,(R Z5137 u78 78),Z1347,Z1347⟩,⟨Z2185,(R Z5688 u112 112),Z2185,Z2185⟩,⟨(R Z3049 u124 124),Z6572,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4368,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1497 93),(R Z5249 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R (R Z5830 u103 103) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z6694,Z3357,Z3357⟩⟩,⟨⟨(R Z692 u16 16),Z4512,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨(R u49 Z2589 49),Z6078,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,(R Z7067 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1083 93),Z4686,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,(R Z5564 u103 103),Z1966,Z1966⟩,⟨Z2828,Z6382,Z2828,Z2828⟩,⟨Z3830,(R Z7740 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4211 u79 79) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1370,(R Z5163 u78 78),Z1370,Z1370⟩,⟨Z2223,(R Z5719 u96 96),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6602 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z465,Z4416,Z465,Z465⟩,⟨(R u29 Z1554 29),(R (R Z5269 u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),(R Z5954 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3427,(R Z6770 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4535 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R Z5476 u112 112),Z1825,Z1825⟩,⟨(R u120 Z2660 120),Z6140,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3672,(R Z7275 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5063 u78 78) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1993,Z5596,Z1993,Z1993⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6430,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,⟨Z3881,(R Z7776 u44 44),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4136 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1198 u88 88),(R Z5102 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2090 45),(R Z5626 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2982,Z6518,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z227 65),Z4314,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1420 60),(R Z5215 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2307 45),Z5754,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3242,(R Z6642 u44 44),Z3242,Z3242⟩⟩,⟨⟨Z531,(R Z4451 u112 112),Z531,Z531⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5297 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6006 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R (R Z6855 u64 64) u68 68),Z3500,Z3500⟩⟩,⟨⟨(R Z960 u20 20),(R Z4592 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1866 u68 68),Z5519,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2768,Z6214,Z2768,Z2768⟩,⟨Z3733,Z7543,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4164 u78 78),Z35,Z35⟩,⟨Z1307,(R Z5120 u78 78),Z1307,Z1307⟩,⟨(R Z2161 u46 46),(R (R Z5658 u96 96) u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3011,Z6548,Z3011,Z3011⟩⟩,⟨⟨(R Z298 u78 78),(R Z4340 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1485 93),(R Z5235 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R Z5791 u103 103) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,(R Z6672 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z601 76),Z4487,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1753,(R Z5432 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6038,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,Z6960,Z3564,Z3564⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4651,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1936,(R Z5540 u96 96),Z1936,Z1936⟩,⟨Z2805,Z6278,Z2805,Z2805⟩,⟨Z3793,Z7697,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4197 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1354,(R (R Z5141 u78 78) u96 96),Z1354,Z1354⟩,⟨Z2189,(R Z5700 u112 112),Z2189,Z2189⟩,⟨(R u60 Z3056 60),Z6580,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4378 u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R Z5845 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,Z6704,Z3375,Z3375⟩⟩,⟨⟨Z741,(R Z4520 u96 96),Z741,Z741⟩,⟨Z1800,(R (R Z5456 u96 96) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6090,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,Z7119,Z3619,Z3619⟩⟩,⟨⟨(R u24 Z1098 24),Z4692,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1973,(R Z5572 u112 112),Z1973,Z1973⟩,⟨(R u120 Z2868 120),(R Z6398 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3861,Z7744,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4223 u79 79) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,(R (R Z5170 u78 78) u103 103),Z1382,Z1382⟩,⟨Z2232,(R (R Z5725 u96 96) u103 103),Z2232,Z2232⟩,⟨Z3158,Z6612,Z3158,Z3158⟩⟩,⟨⟨Z478,Z4423,Z478,Z478⟩,⟨(R u29 Z1564 29),(R Z5275 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z5962 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,(R Z6809 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R Z904 u20 20),(R Z4547 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1834,(R (R Z5483 u103 103) u112 112),Z1834,Z1834⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6150,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩,⟨Z3680,Z7312,Z3680,Z3680⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5067 u78 78) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1998,(R (R Z5600 u96 96) u103 103),Z1998,Z1998⟩,⟨(R u49 Z2907 49),Z6440,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3885,(R Z7790 u64 64),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4142 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5106 u78 78),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2115 109),Z5632,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,Z6526,Z2992,Z2992⟩⟩,⟨⟨Z255,Z4319,Z255,Z255⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5221 u79 79),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2314 109),(R (R Z5763 u103 103) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,(R (R Z6650 u44 44) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z541 76),Z4464,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5305 u79 79) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6014 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,(R (R Z6862 u64 64) u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z970 84),(R Z4604 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨(R u120 Z2773 120),Z6226,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3741,Z7559,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4170 u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R Z5126 u78 78),Z1321,Z1321⟩,⟨Z2177,Z5666,Z2177,Z2177⟩,⟨Z3041,Z6558,Z3041,Z3041⟩⟩,⟨⟨Z317,(R Z4350 u112 112),Z317,Z317⟩,⟨(R u93 Z1489 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z5801,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z6681,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4493 u112 112),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1760,Z5436,Z1760,Z1760⟩,⟨Z2575,Z6058,Z2575,Z2575⟩,⟨Z3572,(R Z6985 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z1042,(R Z4656 u112 112),Z1042,Z1042⟩,⟨(R Z1945 u46 46),Z5544,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2810 u56 56),Z6350,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3810,Z7725,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4202 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1358,(R (R Z5147 u78 78) u96 96),Z1358,Z1358⟩,⟨Z2209,(R (R Z5709 u96 96) u103 103),Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),Z6588,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4388,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1506 29),(R (R Z5259 u79 79) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5856 u112 112),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3385,(R Z6712 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z748 u16 16),(R Z4527 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1814 u103 103),(R Z5462 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6102,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3639,(R Z7144 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4707 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1978,(R Z5580 u112 112),Z1978,Z1978⟩,⟨(R u120 Z2874 120),Z6412,(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3873,Z7761,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4230 u79 79),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1394,(R Z5181 u78 78),Z1394,Z1394⟩,⟨Z2238,(R (R Z5731 u96 96) u103 103),Z2238,Z2238⟩,⟨Z3195,Z6618,Z3195,Z3195⟩⟩,⟨⟨Z495,(R Z4427 u96 96),Z495,Z495⟩,⟨(R u29 Z1568 29),(R Z5279 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R Z5978 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R Z6839 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z921 84),(R Z4551 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1844 u44 44),(R Z5494 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2694 49),Z6162,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3697,Z7390,Z3697,Z3697⟩⟩,⟨⟨(R u24 Z1154 24),(R Z5088 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,(R Z5606 u96 96),Z2030,Z2030⟩,⟨Z2942,(R Z6448 u64 64),Z2942,Z2942⟩,⟨(R Z3930 u96 96),(R Z7798 u44 44),(R Z3930 u96 96),(R Z3930 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4146 u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z5110 u78 78) u112 112),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z5645 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2996 u124 124),(R Z6532 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z267,(R Z4326 u96 96),Z267,Z267⟩,⟨(R u29 Z1471 29),(R Z5225 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z5772,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6656,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z548 76),(R Z4469 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1729,Z5419,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R Z6020 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,(R Z6876 u68 68),Z3545,Z3545⟩⟩,⟨⟨Z980,Z4616,Z980,Z980⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨Z2777,Z6252,Z2777,Z2777⟩,⟨Z3760,Z7597,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4183 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1328,(R Z5131 u78 78),Z1328,Z1328⟩,⟨Z2181,(R Z5675 u112 112),Z2181,Z2181⟩,⟨Z3045,(R Z6566 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z323 u8 8),Z4362,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),(R Z5245 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),(R (R Z5818 u103 103) u112 112),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z6686 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4505,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,(R Z5443 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6070,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z6993,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1070 93),Z4672,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z5553,Z1951,Z1951⟩,⟨(R u120 Z2817 120),Z6369,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3818,(R Z7734 u44 44),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4207 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1364,(R Z5156 u78 78),Z1364,Z1364⟩,⟨(R Z2213 u44 44),(R Z5715 u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6596,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4403 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1510 29),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),Z5899,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3418,(R Z6737 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4531 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z5466,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6126,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,Z7207,Z3649,Z3649⟩⟩,⟨⟨Z1120,(R (R Z5059 u78 78) u79 79),Z1120,Z1120⟩,⟨Z1985,Z5589,Z1985,Z1985⟩,⟨(R u120 Z2883 120),Z6420,(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨Z3877,Z7770,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4235 u79 79) u112 112),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1408,(R Z5192 u78 78),Z1408,Z1408⟩,⟨Z2270,(R Z5737 u96 96),Z2270,Z2270⟩,⟨Z3207,(R Z6626 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z505,Z4433,Z505,Z505⟩,⟨(R u93 Z1594 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z5990 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z6843 u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z925 84),(R Z4558 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1849,Z5509,Z1849,Z1849⟩,⟨Z2731,Z6182,Z2731,Z2731⟩,⟨Z3707,Z7517,Z3707,Z3707⟩⟩,⟨⟨Z1161,(R Z5092 u78 78),Z1161,Z1161⟩,⟨Z2041,(R Z5612 u112 112),Z2041,Z2041⟩,⟨(R u60 Z2957 60),Z6500,(R u60 Z2957 60),(R u60 Z2957 60)⟩,⟨(R Z3954 u112 112),(R (R Z7822 u44 44) u64 64),(R Z3954 u112 112),(R Z3954 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36471 ok36471)
