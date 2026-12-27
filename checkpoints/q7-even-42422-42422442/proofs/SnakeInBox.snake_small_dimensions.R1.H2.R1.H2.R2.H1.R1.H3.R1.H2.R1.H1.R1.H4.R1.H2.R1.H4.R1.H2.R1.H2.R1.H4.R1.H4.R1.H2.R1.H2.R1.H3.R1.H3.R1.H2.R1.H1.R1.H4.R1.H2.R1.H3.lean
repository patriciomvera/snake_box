import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s28739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 7822230222052832739358) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 9298239994716249522262) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 6789149494732342476814) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 100066497314832) (lf 11476770955) (lf 11476770955)) (node (lf 131953275027628) (lf 918828890037256236) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750363153) (lf 1130494776941264932) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 8781442902787499622436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925125) (lf 1135007172595253302) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 828739306377379852) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 9076861030542101807152) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99517413499013) (lf 1080950779503951888) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 9298113881832055013440) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1062957273326649412) (lf 1876163) (lf 1876163)) (lf 3408145))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 8265006123018195828766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 138001997955142) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630988) (lf 8781587005880947834894) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758472331) (lf 810737553727979550) (lf 13758472331) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 9298239971626505338924) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 828759092217905179) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 8560181053094384680996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532423) (lf 1135017070347386952) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 1080962874669400116) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 1098956383531728910) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366077) (lf 9076861034940148318264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981531652258) (lf 98961281417232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 1008916274136858696) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 6051171644292049518604) (lf 7047258181) (lf 7047258181)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 9298113863140357341214) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 1130533258238197772) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 7674584207470803320854) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81604190059559036492267526) (lf 819749701120606252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 900815588220796974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 1130538758749208632) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 7305703377987562766374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1548437) (lf 138551552344142) (lf 1548437) (lf 1548437)) (node (lf 2056383) (lf 1135007169977630774) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 891802895300214820) (lf 6510338127) (lf 6510338127)) (lf 991345)) (node (node (lf 1333122668064800804) (lf 1135012667535654928) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 125908377247941) (lf 1135019264605536332) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 6494001588452941152268) (lf 7449944167) (lf 7449944167)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3211639) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622097) (lf 810742498980167724) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 1130538755930636302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058031) (lf 9076626829067826954262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225005488064806924) (lf 819754099167117364) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 135802102669491) (lf 8265105211006091182126) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038103) (lf 1130534362313244752) (lf 14967038103) (lf 14967038103)) (node (lf 1135041812513980596) (lf 7674674293757002055728) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1581215) (lf 123153356161059) (lf 1581215) (lf 1581215)) (node (lf 1548469) (lf 9298059838636526469184) (lf 1548469) (lf 1548469)) (node (lf 1843423) (lf 1044931879700856880) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 90673421238059478307651620) (lf 1080987063388209168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127007083520135) (lf 117655797940302) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 6051207674188580175886) (lf 16577781927) (lf 16577781927)) (lf 3473729)))) (node (node (node (node (lf 90119) (lf 3539279) (lf 90119) (lf 90119)) (node (lf 8707655931444491223180) (lf 7084369466302363254814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 1135030259722158176) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 7231916388498450808846) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 10939383824) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 1130517866685792292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194641) (lf 7674674287159932289060) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 1008911876090257472) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 8265042163909842763828) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1062926487001071628) (lf 680011) (lf 680011)) (node (lf 66528440393833) (lf 7674737348549831868472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026919682631049378) (lf 864785690750451728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 9298122889031309770816) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 936857583271673926) (lf 1892547) (lf 1892547)) (lf 3522833))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 97318524510375) (lf 8265042151815214858270) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 138004682309742) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 6493992585651732906004) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835717) (lf 954870333990141982) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 8855247898978539700270) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1130517867491098672) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 9076689887159191650340) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963857191810515078) (lf 963882476215304259) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12886417590) (lf 864791189248278582) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 1044916486538067988) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 9076861042636729712710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3288653861) (lf 1135006070465789968) (lf 3288653861) (lf 3288653861)) (node (lf 1663171) (lf 8265105225299742343240) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 6789077436038792790028) (lf 15906709733) (lf 15906709733)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 9298122870339612098590) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 1130485979371716622) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 6494001593950499291158) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 1008913530458210348) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 918829986730311726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 1130533261996294212) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867093) (lf 9002803832771928522790) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120958896734348) (lf 1008922877850550356) (lf 120958896734348) (lf 120958896734348)) (node (lf 1126004373065187498) (lf 8855446061760190873654) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778327) (lf 1071946880395362340) (lf 778327) (lf 778327)) (lf 925761)) (node (node (lf 11611234443) (lf 1080976068271767568) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 963882478497087564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 8560081960708442816524) (lf 7449927751) (lf 7449927751)) (lf 3473717))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 7527136367765052981292) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412365) (lf 1130512368053829652) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268718) (lf 6494001601647080685604) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1225023082331250700) (lf 1008913530995081268) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 101717107859607) (lf 8855446057362144362542) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1130534363923857512) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 9002839867066505691184) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15033958558) (lf 1135030262339436640) (lf 15033958558) (lf 15033958558)) (node (lf 2072765) (lf 8855355995265201438784) (lf 2072765) (lf 2072765)) (node (lf 876645) (lf 1107982274484158512) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 97318390292645) (lf 1135039055815114768) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035937878814244998) (lf 1135030259721961550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161895) (lf 7674521152677973508110) (lf 7584161895) (lf 7584161895)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8855256897381701435422) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 137998239858702) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 8781442890692871716878) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 131952334995472) (lf 42332338626571) (lf 42332338626571)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 1130504672680280102) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 7305793448880598712356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691241495) (lf 105564055994432) (lf 3691241495) (lf 3691241495)) (node (lf 4362543157) (lf 1008905279020580916) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 747675612596191246) (lf 2056413) (lf 2056413)) (node (lf 8121131065) (lf 8560226100085774745656) (lf 8121131065) (lf 8121131065))) (node (node (lf 1368103) (lf 900815587817930768) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 1080969471739166784) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 1044949471886901328) (lf 1925283) (lf 1925283)) (lf 3473689))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 8265060166213724373022) (lf 97318524477583) (lf 97318524477583)) (node (lf 59929625468997) (lf 1130484879725854732) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639725) (lf 7674584206371291693076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25839664226315) (lf 1080953531370700830) (lf 25839664226315) (lf 25839664226315)) (node (lf 103916265447589) (lf 819750794927980590) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 1130537658700693552) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367650955440) (lf 9002947946860493013028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026205551422750854) (lf 1135019269370642508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 8855301946572114755638) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 882787999464062998) (lf 14832804045) (lf 14832804045)) (node (lf 974959) (lf 8781713142954398154832) (lf 974959) (lf 974959))) (node (node (lf 7046832167) (lf 900825483422728208) (lf 7046832167) (lf 7046832167)) (node (lf 97926681115943860034904130) (lf 9298167929425630068808) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3309935) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 1080950780041494558) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 1130504671069667342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 819750800632234030) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424633159703) (lf 954858784151945262) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 1130517868967493702) (lf 65427317907527) (lf 65427317907527)) (node (lf 112434676557187077582389332) (lf 9076626837863919976486) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10551960965571011592206) (lf 1008923970718318659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 9298239977124063477814) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 936839991085629478) (lf 778271) (lf 778271)) (lf 8389599297)) (node (node (lf 8633859947400709554314) (lf 131948912164880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 9298167931624653324364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 8707691942095406694412) (lf 16040927463) (lf 16040927463)) (lf 3424567))) (node (node (node (lf 9195012228) (lf 3473789) (lf 9195012228) (lf 9195012228)) (node (lf 7583834161) (lf 8265006130714777223212) (lf 7583834161) (lf 7583834161)) (node (lf 44535523123217) (lf 1130534358286712852) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 7674593222366639472676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 900819991971561526) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9298239972726016966702) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150857) (lf 1130537662727225452) (lf 14430150857) (lf 14430150857)) (node (lf 66528440148023) (lf 8560181059691454447664) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 417827) (lf 131949449314371) (lf 417827) (lf 417827)) (node (lf 532543) (lf 963875879145553984) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1044936277747367992) (lf 942187) (lf 942187)) (lf 3482023)) (node (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 1008922872817385556) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 7231862345302922264590) (lf 7584161865) (lf 7584161865)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 7527136360068471586846) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 137999850471462) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478797) (lf 8560117990604973473806) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797105876965343236) (lf 138549404860432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 8855446056262632734764) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 1130531060959739942) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192107185) (lf 8781532974780047196196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488019) (lf 1135014321366990912) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639541) (lf 963869284357554228) (lf 8120639541) (lf 8120639541)) (node (lf 2056395) (lf 936826796946096142) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 9076734934150581715000) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1008901980485435408) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953526449) (lf 8265060189303468556360) (lf 12953526449) (lf 12953526449)) (node (lf 8929278100447367282850) (lf 1107999866670202960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 86869472296990) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 1130511268005314572) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 6125057705276382412822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863553039) (lf 1134996726899245086) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662547) (lf 9076843009546522525732) (lf 16443662547) (lf 16443662547))) (node (node (lf 18790940694) (lf 8053702723) (lf 18790940694) (lf 18790940694)) (node (lf 1548459) (lf 918834387595395126) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 747687707224096804) (lf 1810637) (lf 1810637)) (node (lf 1024121) (lf 9076861061328427384936) (lf 1024121) (lf 1024121))) (node (node (lf 7046897701) (lf 963875879145439248) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115943859833552900) (lf 963882476215320652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3228021) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 8264925065921484406828) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 1130531059349127182) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960527) (lf 7305739397988488773654) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175854093) (lf 1008913530592428078) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 95665565319214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672278) (lf 1130537660177088582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461525) (lf 9002947947960004640806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819095703) (lf 117660831383638) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 7822320312737077985344) (lf 12953559213) (lf 12953559213)) (node (lf 123160269340830) (lf 828759097586679856) (lf 123160269340830) (lf 123160269340830)) (lf 8121098337)) (node (node (lf 59926672416805) (lf 116556286296080) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 116556286296142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 8707754992490189996044) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 13422895238) (lf 89620801110032) (lf 13422895238) (lf 13422895238)) (node (lf 132503030849709) (lf 8265042159511796252716) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388905489) (lf 1130511268676403222) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 7231916400593078714404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704425491) (lf 1008906383028650038) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 819754096281436212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14363033800) (lf 639588122027474956) (lf 14363033800) (lf 14363033800)) (node (lf 135805995245751) (lf 8781587024572645507120) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 138551552344184) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1135012667535769664) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1107986672530669624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 130304007577765) (lf 8264925058224903012382) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 1135023662652391508) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 8707601871202370748430) (lf 132506789388489) (lf 132506789388489)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 8264952079822667284510) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 1135024762164019286) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957033582792) (lf 7674593210272011567118) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624254603) (lf 105564055535632) (lf 13624254603) (lf 13624254603)) (node (lf 131954281685166) (lf 1008900880974069804) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843385361) (lf 1130504672546062372) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194665) (lf 9076590807967389319204) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295408773) (lf 900825483422752832) (lf 14295408773) (lf 14295408773)) (node (lf 3825655861) (lf 8855301945472603127860) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 882782501905924108) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 9076870037741356564528) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 86869471903760) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 8265105220901695832128) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 1071964472581406788) (lf 1876131) (lf 1876131)) (lf 3440913))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 8855301933377975222302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 138002669043792) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 9076861011850404134926) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112711552835723) (lf 819744752982736926) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 1135001672419835948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1130504673351368752) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 8707755005684329529380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782210711) (lf 112163272900684) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 1135006070466347060) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 1107963582786486286) (lf 6241820749) (lf 6241820749)) (node (lf 14020088509751603462204) (lf 8707908145663846449220) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1035923583015338118) (lf 954862082686615568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 1080973869248528456) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 6789041407241773760524) (lf 7315693637) (lf 7315693637)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 8265105202209998159902) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1130534357749841932) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 8560027923010472411158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370651179753903570950) (lf 864785697394393132) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002857885867424759956) (lf 7822320302841473335342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 1130512371275055172) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 7674638259462424887334) (lf 2007157) (lf 2007157))) (node (node (lf 1810581) (lf 963886874261880899) (lf 1810581) (lf 1810581)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 936838891574001700) (lf 794719) (lf 794719)) (lf 991329)) (node (node (lf 1400875) (lf 1008916274136809488) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 954875279242330188) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986815079) (lf 8707610877302113878028) (lf 7986815079) (lf 7986815079)) (lf 3522863))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688721) (lf 8264961094718503436332) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929432590) (lf 1130493676355878932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436268774) (lf 8560226081394077073430) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023080250851340) (lf 954862087988478004) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015777091751) (lf 8855401021365870575662) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 1130537660848177232) (lf 16577650887) (lf 16577650887)) (node (lf 1135041812513849524) (lf 8560118009296671146032) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1843359) (lf 123156242038880) (lf 1843359) (lf 1843359)) (node (lf 16980091061) (lf 918839882334961728) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 1062946278210371632) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 90673421184014633310388236) (lf 123153356161040) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023044231) (lf 1135024762163740750) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 6124994650483552600078) (lf 15503777959) (lf 15503777959)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 8707709976289488486540) (lf 7527091324072197799966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399365) (lf 1135039055815180400) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 7305703364793423233038) (lf 15906726091) (lf 15906726091))) (node (node (lf 909820592747806859) (lf 123156241842192) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282405043) (lf 8855392013067104190508) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 1130533259848810532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722499121) (lf 8560118002699601379364) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080563219) (lf 1008913531800387648) (lf 2080563219) (lf 2080563219)) (node (lf 466999) (lf 8265060178308352278580) (lf 466999) (lf 466999)) (node (lf 12765570287955020955674) (lf 1107962483274858508) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8121147497) (lf 8560181064089500958776) (lf 8121147497) (lf 8121147497))) (node (node (lf 1026915284114751620) (lf 1008900880973791248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1044943974328762438) (lf 1892515) (lf 1892515)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 900806794946347038) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 138005084962932) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 6789140490831622602772) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758734477) (lf 1008895937332641822) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740181) (lf 810743598491795502) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 1130531061630828592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587504) (lf 8560226089090658467876) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870386419851410) (lf 1080976073842098252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12886417588) (lf 7822284278442500816950) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 1098959682066612244) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 8707908152260916215888) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825524773) (lf 100060793061392) (lf 3825524773) (lf 3825524773)) (node (lf 1728707) (lf 9298122893429356281928) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 6125057699778824273932) (lf 16443580645) (lf 16443580645)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 8855446048566051340318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 1130493675953225742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 6789149499130388987926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 94568939716652) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 8265060175009817395246) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130534361507938372) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 9076590809066900946982) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 116559172272212) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 1008906380142968886) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 792724803009511462) (lf 6376054815) (lf 6376054815)) (lf 794689)) (node (node (lf 15772000427) (lf 112158239719440) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 9298122895628379537484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719)) (lf 3506485))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 864785691690139692) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434573) (lf 1130517865612050452) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436235950) (lf 6789149506826970382372) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 1080962877555081268) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1008901982096457774) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 9076626843361478115376) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 1135030259721961539) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 918839885153534016) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 882806691161735224) (lf 827427) (lf 827427)) (lf 3318163)) (node (node (lf 97318390292621) (lf 138546787581968) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 131949449314382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032805) (lf 6125057700878335901710) (lf 8121032805) (lf 8121032805)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 819742001653530654) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638077641) (lf 137998642511892) (lf 15638077641) (lf 15638077641)) (node (lf 15772246187) (lf 9076590795872761413646) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217674763) (lf 10939727888) (lf 42334217674763) (lf 42334217674763)) (node (lf 16308953267) (lf 8855401020266358947884) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 1130511269750145062) (lf 132505178579145) (lf 132505178579145)) (node (lf 7583965233) (lf 7674728330355460833316) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838725143) (lf 105561169879104) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 98964100202548) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 792711608869978126) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 8707800052675719594040) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691372583) (lf 918829986595848208) (lf 3691372583) (lf 3691372583)) (node (lf 12953575601) (lf 9298239982621621616704) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 1062963870396416080) (lf 1990851) (lf 1990851)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 918821193455861790) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 8560027921910960783380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43431850270727) (lf 89620801847326) (lf 43431850270727) (lf 43431850270727)) (node (lf 103916265447573) (lf 7896026214343152943150) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 1130511270958104632) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085497268139327664) (lf 9076734923155465437220) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825393685) (lf 116561319460942) (lf 3825393685) (lf 3825393685)) (node (lf 11584834534455200006170) (lf 864791192066850870) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353237) (lf 891795198718820374) (lf 16980353237) (lf 16980353237)) (node (lf 7986864223) (lf 9076861048134287851600) (lf 7986864223) (lf 7986864223))) (node (node (lf 7046897703) (lf 918839882200645648) (lf 7046897703) (lf 7046897703)) (node (lf 97926090784102505085681668) (lf 1080973869785677896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933)) (lf 3375405))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 9298239963929923944478) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 1130511268139532302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 8560081966206000955414) (lf 7584211023) (lf 7584211023))) (node (node (lf 95668115988618) (lf 95668451000366) (lf 95668115988618) (lf 95668115988618)) (node (lf 93694038668630720082395158) (lf 963865983540903982) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1130531063107223622) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434528969722038816768052) (lf 8560172046994641551398) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960982613777399830) (lf 1080981565829988419) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 1135007169977974838) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1044926382142717990) (lf 15101321431) (lf 15101321431)) (lf 8389533793)) (node (node (lf 1417261) (lf 8053702672) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 1080976068808933452) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375)) (lf 3359035))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583703057) (lf 8855301941074556616748) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 1130537656821645332) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8560036937906308562980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 918834390481076278) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1135002771931463726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255881) (lf 1130538762238869612) (lf 15101255881) (lf 15101255881)) (node (lf 7986896983) (lf 8707755012281399296048) (lf 7986896983) (lf 7986896983))) (node (node (lf 1351843) (lf 131954482544752) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1008911876090347584) (lf 4228309039) (lf 4228309039)) (node (lf 876611) (lf 1062950676256882744) (lf 876611) (lf 876611)) (lf 3514795)) (node (node (lf 130303739125901) (lf 774706005379743774) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 9298167936022699835476) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 7305649321597894688782) (lf 8121032777) (lf 8121032777)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 864777995108745246) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 138000521560112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 8781478919489890746382) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017446539126980612) (lf 138546787147792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 1008900882584829996) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 1130533259983028262) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192074449) (lf 9002893903664964468772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171532435) (lf 109964249645128) (lf 118208171532435) (lf 118208171532435)) (node (lf 532537) (lf 8855446060660679245876) (lf 532537) (lf 532537)) (node (lf 1126021967398977738) (lf 1044913188003184654) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2056427) (lf 8781695115361749106744) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 1080959575597105168) (lf 127005338427527) (lf 127005338427527)) (node (lf 869299194305118384) (lf 8855355999663247949896) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1071984263790706792) (lf 1876069) (lf 1876069)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 1134993975838097438) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 6493992586751244533782) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603750411) (lf 1134993975838007326) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025301) (lf 8855301942174068244526) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 1130533261190987832) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662515) (lf 9076861023945032040484) (lf 16443662515) (lf 16443662515))) (node (node (lf 18790940692) (lf 13087211598) (lf 18790940692) (lf 18790940692)) (node (lf 2056381) (lf 1008906378532208694) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 792723703497883684) (lf 2072797) (lf 2072797)) (node (lf 1024113) (lf 9076870068527682142312) (lf 1024113) (lf 1024113))) (node (node (lf 7046897713) (lf 1008911876090232848) (lf 7046897713) (lf 7046897713)) (node (lf 117111747322053) (lf 1008918473160114252) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 8781388846397831544844) (lf 15369543845) (lf 15369543845)) (lf 3506477))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 8855220876281263800364) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 1130533258372415502) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 7674674279463350894614) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898509) (lf 1080959579020197934) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 1135002771931119662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134471) (lf 1130538759688732742) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461493) (lf 9076861025044543668262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966579351) (lf 1135024764781297750) (lf 14966579351) (lf 14966579351)) (node (lf 1581245) (lf 8265042170506912530496) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 882802293115224112) (lf 1843297) (lf 1843297)) (lf 8121098305)) (node (node (lf 59926672416781) (lf 1135023662652096528) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 1135023662652096590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 8707908114877520871436) (lf 16040911047) (lf 16040911047)) (lf 3375425))) (node (node (node (lf 13422895236) (lf 94568939094032) (lf 13422895236) (lf 13422895236)) (node (lf 132504104607919) (lf 900814491527741484) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192781) (lf 1130517865746268182) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 7305703376888051138596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704687637) (lf 1008913531129298998) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 7379562419573154644020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034138824) (lf 738667313829806092) (lf 15034138824) (lf 15034138824)) (node (lf 135805189939383) (lf 9076734929752535203888) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 819741997224149008) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 8265096213702441074752) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 891820487486259268) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 103915728511117) (lf 8855220868584682405918) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 1008923972329013334) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 8781388847497343172622) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 6936768500368374268044) (lf 810734802398773278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 1080987063925211232) (lf 15638012103) (lf 15638012103)) (node (lf 131957033566408) (lf 8781397854696597929998) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476787339) (lf 105557613084688) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685164) (lf 1080958476085739564) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192721) (lf 1130511269615927332) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 7231952429390097743908) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295670933) (lf 105558351306816) (lf 14295670933) (lf 14295670933)) (node (lf 3825655861) (lf 864790092555223092) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 936825697434468364) (lf 761883) (lf 761883)) (node (lf 135805122822326) (lf 7674728341350577111096) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 125905692565637) (lf 1134993975837704208) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 8855401031261475225664) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1098986070345678916) (lf 1925351) (lf 1925351)) (lf 3457297))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 864777997927317534) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 138004279656552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 6051207677487115059220) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988677) (lf 864777994370547742) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 7527082325669036064814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130511270421233712) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 8781541981979301953572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145159) (lf 954875276826345507) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 7379562420672666271798) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 792714907404861460) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 8781695121958818873412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035927981061849222) (lf 1008905279020367888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 109959216480328) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 6051198665889813790732) (lf 7852564549) (lf 7852564549)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 8855401012569777553438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 1130537656284774412) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 8707601875600417259542) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81605370723237347941498886) (lf 954870334929666092) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002839869819446395028) (lf 8265042160611307880494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 1130517868833275972) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867123) (lf 8560081975002093977638) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1548429) (lf 1008922875703066708) (lf 1548429) (lf 1548429)) (node (lf 2056371) (lf 8855401025763917086774) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1044925282631090212) (lf 6510338079) (lf 6510338079)) (lf 991297)) (node (node (lf 3154485291) (lf 109959216431120) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 9298113888429124780108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 6789194529629104635916) (lf 7047274567) (lf 7047274567)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3309943) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 819749698234925100) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 9076861016248450646038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10035389090457605750796) (lf 1008905283517022260) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015777091735) (lf 963865985822670894) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430036119) (lf 1130538760359821392) (lf 14430036119) (lf 14430036119)) (node (lf 1103514964915290292) (lf 8707691961886615994416) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15101075615) (lf 123153356161091) (lf 15101075615) (lf 15101075615)) (node (lf 1548461) (lf 7896125303430559924288) (lf 1548461) (lf 1548461)) (node (lf 1843409) (lf 1071953477465129008) (lf 1843409) (lf 1843409)) (lf 3195139)) (node (node (lf 90673421238059478307651596) (lf 1135030259721961488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575462789314) (lf 1080987063388209230) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 6493929531958414721038) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 819741998834958366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 138002668584987) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 7674638246268285353998) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 123151745310736) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 954857687056285740) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 1130537657895387172) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584161873) (lf 8707691955289546227748) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838659603) (lf 1080969474624847936) (lf 5838659603) (lf 5838659603)) (node (lf 8120639543) (lf 8855355988668131672116) (lf 8120639543) (lf 8120639543)) (node (lf 1810643) (lf 666610819303374862) (lf 1810643) (lf 1810643)) (node (lf 66528440295481) (lf 8781541992974418231352) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1026919682161262724) (lf 94566053412880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 1008911877701107776) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 1071965572093034566) (lf 1990891) (lf 1990891)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 131403519221931) (lf 918821190637289502) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 138005219180662) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 7231862348601457147924) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 1008893184392585246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 9297969756748374245422) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 1130533260654116912) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 8707800041680603316260) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963870385950048390) (lf 112158239719491) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 7896071254737473241142) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 747680010642702358) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 8781695128555888640080) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7046750245) (lf 1008906378532012048) (lf 7046750245) (lf 7046750245)) (node (lf 1613893) (lf 8855446071655795523656) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 6493992581253686394892) (lf 15638241477) (lf 15638241477)) (lf 3375401))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 1008893186003435550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 1130494775464869902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 9076545764274534137878) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 8855355985369596788782) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1130537660042870852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305913909) (lf 7674674288259443916838) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696838159) (lf 1135023665269669972) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575917) (lf 9298167919530025418806) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 828753600028540966) (lf 778319) (lf 778319)) (lf 8389599345)) (node (node (lf 11745452171) (lf 117653516173328) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 8855446073854818779212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 7674674273965792755724) (lf 7986798663) (lf 7986798663)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 7822284272944942678060) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 1130531059751780372) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877742) (lf 7231871364596804927524) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 98966986227764) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 9298167915131978907694) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1130538761970434152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 8560172052492199690288) (lf 8121147479) (lf 8121147479))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 9298077853035035983936) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 891813890416492600) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 130304007577771) (lf 7084324430306089467934) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575395639430) (lf 1135039055815114830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258185) (lf 6493992582353198022670) (lf 7047258185) (lf 7047258185)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 26941189349391) (lf 9297978755151535980574) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399305) (lf 137998776729622) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 7305739393590442262542) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582149) (lf 8053612560) (lf 24740152582149) (lf 24740152582149)) (node (lf 8929043885775664726162) (lf 963864886311043116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 1130512369261789222) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 8560172045895129923620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 107215269593152) (lf 5838921751) (lf 5838921751)) (node (lf 466997) (lf 8265096207105371308084) (lf 466997) (lf 466997)) (node (lf 1728715) (lf 828740405889007630) (lf 1728715) (lf 1728715)) (node (lf 8121032761) (lf 8781587028970692018232) (lf 8121032761) (lf 8121032761))) (node (node (lf 88859811120685952352403462) (lf 95662746484752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 1135012667536113728) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 1071971069651173456) (lf 1990819) (lf 1990819)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 1008893184392675358) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 1130500272888872972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 6494001592850987663380) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603766799) (lf 86869472206878) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859493557) (lf 8264961095818015064110) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879364) (lf 1130512370469748792) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913395) (lf 8707908128071660404772) (lf 7986913395) (lf 7986913395))) (node (node (lf 153935386165268) (lf 117653516173379) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564861) (lf 7896125297933001785398) (lf 1564861) (lf 1564861)) (node (lf 1810645) (lf 936831194992607254) (lf 1810645) (lf 1810645)) (node (lf 7986864191) (lf 9076870055333542608976) (lf 7986864191) (lf 7986864191))) (node (node (lf 3825606693) (lf 105558351282192) (lf 3825606693) (lf 3825606693)) (node (lf 97926681079912863791333380) (lf 9298239987019668127816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 7674584201973245181964) (lf 15906676901) (lf 15906676901)) (lf 3391789))) (node (node (node (lf 2617434119) (lf 3178869) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 1134993975838441502) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 1130512367651176462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 9076590800270807924758) (lf 7584210991) (lf 7584210991))) (node (node (lf 95668115988614) (lf 107214061289518) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855654) (lf 1008901980485697582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 1130533262130511942) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664576213) (lf 8560226090190170095654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399822) (lf 117658683899990) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 7527172407557188288576) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 1062940780652232742) (lf 15101321375) (lf 15101321375)) (lf 8389533761)) (node (node (lf 26941055131685) (lf 138546787237904) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834057990151) (lf 9298239989218691383372) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 9076626823570268815372) (lf 15638257863) (lf 15638257863)) (lf 3391803))) (node (node (node (lf 109960357789828) (lf 3473791) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446929) (lf 864785694508711980) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 1130494776001740822) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946225) (lf 9076545771971115532324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 945853788350218387) (lf 954863187500105782) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 7084369478396991160372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239497) (lf 1130537662861443182) (lf 15101239497) (lf 15101239497)) (node (lf 7986667575) (lf 8560226095687728234544) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 1080969471202017344) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 1071957875511640120) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 103915728511141) (lf 7084333437505344225310) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 1080980466855444564) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 7674584203072756809742) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 7822284265248361283614) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 138001058431032) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 9002839848374808018958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121270128132100) (lf 774708756708950046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864341) (lf 9298167914032467279916) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 1130534359494672422) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074417) (lf 9076680879959936892964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 1008916274136809539) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120705081) (lf 1008905280631341108) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 1062927586512699406) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 9076843020541638803512) (lf 2072701) (lf 2072701))) (node (node (lf 127005875298439) (lf 95665565057040) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 918844283200045128) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1099005861554978920) (lf 7315726437) (lf 7315726437)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 8265096195010743402526) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 1130517865075179532) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 7231862349700968775702) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863536651) (lf 783720904101576748) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322458773) (lf 864786794020339758) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 1130534360702631992) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 6789194543922755797030) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 138549404860494) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1080963973643878454) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 828752500516913188) (lf 1826911) (lf 1826911)) (node (lf 1024097) (lf 9076870070726705397868) (lf 1024097) (lf 1024097))) (node (node (lf 1333096279248781348) (lf 1080969471201902608) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 125907840344261) (lf 1080976068271784012) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 9002749775282748817420) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 3288719377) (lf 783720901215895596) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 1130534357884059662) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 8560117995003019984918) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398543) (lf 95668451344430) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107957927) (lf 8855392014166615818286) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 1130531063778312272) (lf 14430134423) (lf 14430134423)) (node (lf 139104664330421) (lf 7231952435987167510576) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 1135024762163740739) (lf 12819095695) (lf 12819095695)) (node (lf 16980123837) (lf 8855337980866691924032) (lf 16980123837) (lf 16980123837)) (node (lf 6510321745) (lf 891809492369981488) (lf 6510321745) (lf 6510321745)) (lf 8120967233)) (node (node (lf 59926403915789) (lf 1008923970718318608) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023060679) (lf 1008923970718318670) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 9076861010750892507148) (lf 16040911015) (lf 16040911015)) (lf 3408193))) (node (node (node (lf 1006739467) (lf 95668450738192) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607917) (lf 7822338316140471222316) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395921) (lf 1130531059885998102) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211025) (lf 7674638258362913259556) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147925139) (lf 1080963977066709046) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 864790089736650804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034122440) (lf 747674513084563468) (lf 15034122440) (lf 15034122440)) (node (lf 135805928259798) (lf 8707908134668730171440) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3557138469) (lf 864777994168942608) (lf 3557138469) (lf 3557138469)) (node (lf 516127) (lf 8855392024062220468288) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 936856483760046148) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 130304812916909) (lf 783713204634501150) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 9298167937122211463254) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582820) (lf 9076536752677232869390) (lf 131957033582820) (lf 131957033582820)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 286725) (lf 286725)) (node (lf 8707709976289488486564) (lf 9297969747952281223198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512009) (lf 9298240000213807661152) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 6789194530728616263694) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 5234778128) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 94566053691436) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487368) (lf 936838887815544859) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722695729) (lf 7305739405685070168100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087049461892) (lf 963875879145463872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 9298023803242437673012) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 1044912088491556876) (lf 778315) (lf 778315)) (node (lf 8121147509) (lf 8707746009480191049784) (lf 8121147509) (lf 8121147509))) (node (node (lf 810742502000967812) (lf 783720896249823248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292319) (lf 963875881427320896) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1107993269600436292) (lf 1990887) (lf 1990887)) (lf 3490065))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 9298023791147809767454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 138004548092012) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 6125057704176870785044) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13758472325) (lf 89620801503262) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 8264952088618760306734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 1130512369932877872) (lf 16309215443) (lf 16309215443)) (node (lf 132506789224625) (lf 9002902910864219226148) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819742003734659206) (lf 954875284275494988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416630964) (lf 7527136373262611120182) (lf 12416630964) (lf 12416630964)) (node (lf 8389369933) (lf 936830095480979476) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703836) (lf 9076861041537218084932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486322024707295297670) (lf 98964099989520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 1135017065582280776) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 6051207673089068548108) (lf 6778560549) (lf 6778560549)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 963857189729648670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 1130538755796418572) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 9076536757075279380502) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370723245044590043142) (lf 1008900885470511148) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002857884217955877012) (lf 8855337970971087274030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 1130531062973005892) (lf 14295802005) (lf 14295802005)) (node (lf 68727329415253) (lf 8781442903887011250214) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1810621) (lf 1008922871206674499) (lf 1810621) (lf 1810621)) (node (lf 2056363) (lf 9298122883533751631926) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1062939681140604964) (lf 6376054863) (lf 6376054863)) (lf 925793)) (node (node (lf 11745468587) (lf 112155421147152) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 8265105227498765598796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 7305703363693911605260) (lf 7047274535) (lf 7047274535)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 3288702993) (lf 7379562415175108132908) (lf 3288702993) (lf 3288702993)) (node (lf 44535523156041) (lf 1130504671472320532) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 9076870023447705403414) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023082331250702) (lf 1008905279020490804) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 135802505339063) (lf 9298122879135705120814) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650839) (lf 1130533264412213352) (lf 16577650839) (lf 16577650839)) (node (lf 9298262528114529304756) (lf 8781478938181588418608) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843393) (lf 123158389522528) (lf 1843393) (lf 1843393)) (node (lf 16980091053) (lf 8265060184905422045248) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1098975075229401136) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 90673421238059478307602444) (lf 131949449314320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963880284776317062) (lf 123153356161102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 6789077437138304417806) (lf 1908841) (lf 1908841)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 8264961087021922041886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490495625) (lf 137998105640972) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 8560081961807954444302) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582155) (lf 123158389325840) (lf 24740152582155) (lf 24740152582155)) (node (lf 16308936883) (lf 9298113870836938735660) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461164236816) (lf 1130500274633703462) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161841) (lf 9076626836764408348708) (lf 7584161841) (lf 7584161841))) (node (node (lf 2080563207) (lf 1080971125838446656) (lf 2080563207) (lf 2080563207)) (node (lf 8120639543) (lf 918833288083767348) (lf 8120639543) (lf 8120639543)) (node (lf 1810635) (lf 738668413341433870) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 9076689898154307928120) (lf 8121131113) (lf 8121131113))) (node (node (lf 8412526040113556504708) (lf 864786790262095888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 9298167925027583557696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1098987169857306694) (lf 1925315) (lf 1925315)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155303) (lf 7896125284738862252062) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 1130481581190922252) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 7305649324896429572116) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 7527091332868290822190) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 1130534360165761072) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 8781587017975575740452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870386419851398) (lf 112163273244748) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 8265006136212335362102) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 828744803935518742) (lf 1843421) (lf 1843421)) (node (lf 9335178535360133824700) (lf 9003056057440805912656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825606695) (lf 100063611633680) (lf 3825606695) (lf 3825606695)) (node (lf 46734412161093) (lf 1008916275747618888) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445)) (lf 3424553))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 9298167906335885885470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 1130500273023090702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 6789194535126662774806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86871016292486) (lf 810743601377476654) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508503) (lf 918829989548884014) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 8560118003799113007142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551816850382935736334) (lf 1135023667417153620) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 1080963974181027894) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 891803994811842598) (lf 6375989279) (lf 6375989279)) (lf 8389599329)) (node (node (lf 15772016811) (lf 123151745400848) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 1008918474770874444) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 8560117989505461846028) (lf 6912794663) (lf 6912794663)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477585) (lf 7896071249239915102252) (lf 4362477585) (lf 4362477585)) (node (lf 62127843434569) (lf 1130533258775068692) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1135006073083625524) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1080959576134516782) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 1130534364192292972) (lf 15101255893) (lf 15101255893)) (node (lf 8121147447) (lf 8781532981377116962864) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 131952335061104) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 954868679756595264) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 936849886690279480) (lf 942183) (lf 942183)) (lf 3449251)) (node (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 138546787582030) (lf 1646665) (lf 1646665)) (node (lf 8121098345) (lf 6789140487533087719438) (lf 8121098345) (lf 8121098345)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 7379562407478526738462) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 137999716253732) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7674674275065304383502) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 13087211536) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 9298122878036193493036) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1130517866820010022) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 8707745998485074772004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 1135012670153392192) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 8265105214304626065460) (lf 8120639541) (lf 8120639541)) (node (lf 2056403) (lf 891790800672309262) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 9002947957855609290808) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 954858784151683088) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559217) (lf 918844280381472840) (lf 12953559217) (lf 12953559217)) (node (lf 1597603) (lf 1098992667415445584) (lf 1597603) (lf 1597603)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 1080950779504345118) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 1130504670935449612) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 9076861015148939018260) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789811215) (lf 107212987891742) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973625493) (lf 864786791201767470) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 1130517868027969592) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 8781695104366632828964) (lf 16577896691) (lf 16577896691))) (node (node (lf 18790662164) (lf 123151745400899) (lf 18790662164) (lf 18790662164)) (node (lf 1548467) (lf 8265060179407863906358) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1107967980832997398) (lf 16980353229) (lf 16980353229)) (node (lf 1720439936224313406) (lf 8781713156148537688168) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7046832165) (lf 954868679756480528) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115941660810297348) (lf 1135017065582624840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 8560027917512914272268) (lf 16443547845) (lf 16443547845)) (lf 3440941))) (node (node (node (lf 4764917767) (lf 3195253) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365777) (lf 7084333445201925619756) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806791) (lf 1130517865209397262) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856700463) (lf 7231952421693516349462) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206178758790) (lf 954870335063883822) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 1080959575597367342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 1130534361642156102) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664576181) (lf 8781587019075087368230) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546511) (lf 117655797940291) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 900825483825446976) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 1071947979906990118) (lf 14967038111) (lf 14967038111)) (lf 8389402689)) (node (node (lf 26941055082509) (lf 1008922871206674448) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848834) (lf 1135019264605880396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 7674728317161321299980) (lf 15638257831) (lf 15638257831)) (lf 3506491))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783085) (lf 9298023798844391161900) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434513) (lf 1130504671606538262) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211049) (lf 6789194542823244169252) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8264961099116549947444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034138836) (lf 1130538762373087342) (lf 15034138836) (lf 15034138836)) (node (lf 113038991888536552793096246) (lf 8707800048277673082928) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1400995) (lf 138549404860536) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 105561169969216) (lf 516151) (lf 516151)) (node (lf 942115) (lf 1098979473275912248) (lf 942115) (lf 942115)) (lf 3195149)) (node (node (lf 97318390243469) (lf 7379481342685233922078) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 9298239993616737894484) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 8560027918612425900046) (lf 132506789404873) (lf 132506789404873)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 7896071241543333707806) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 138001863737412) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 9076626824669780443150) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988683) (lf 783715955963707422) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1080958476622889004) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 1130537658029604902) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507191877809) (lf 7674737337554715590692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488007) (lf 109959216431171) (lf 100615985488007) (lf 100615985488007)) (node (lf 991289) (lf 9298167918430513791028) (lf 991289) (lf 991289)) (node (lf 6510321741) (lf 1071934785767456782) (lf 6510321741) (lf 6510321741)) (node (lf 8389566573) (lf 9003074058645175894072) (lf 8389566573) (lf 8389566573))) (node (node (lf 819750800901554310) (lf 1135002771930857488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 9298077857433082495048) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1108015259832991852) (lf 7852597349) (lf 7852597349)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 954849990474891294) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1130531059214909452) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 7305649325995941199894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 9298023799943902789678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416787) (lf 1130537659237564472) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 7231916401692590342182) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220749) (lf 138546787237955) (lf 1220749) (lf 1220749)) (node (lf 1564843) (lf 100063611830326) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 882795696045457444) (lf 6510338135) (lf 6510338135)) (lf 1024065)) (node (node (lf 1333122668064800806) (lf 105561169854480) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 112713432342661) (lf 112158239735884) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 9076536751577721241612) (lf 1892455) (lf 1892455)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3162487) (lf 11208302727) (lf 11208302727)) (node (lf 7583703087) (lf 8264952087519248678956) (lf 7583703087) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 1130537656418992142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090799) (lf 9002839852772854530070) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44533509398541) (lf 1135002774548742190) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 9298113871936450363438) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038151) (lf 1130533262801600592) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513980628) (lf 7305739412282139934768) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 999903581552427150) (lf 1080987068958376032) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058221) (lf 900825486644019264) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 936845488643768368) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 7584096321)) (node (node (lf 90671650296583557193433100) (lf 117655797940240) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118210990497927) (lf 1080981565829988430) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 6051198666989325418510) (lf 16577781959) (lf 16577781959)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 98966985670672) (lf 9597722763) (lf 9597722763)) (node (lf 105564995961004) (lf 8265060173910305767468) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843418129) (lf 1130534358420930582) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210993) (lf 8560081973902582349860) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295408787) (lf 100066497855542) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 7822284277342989189172) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 792710509358350348) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 8781695110963702595632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88255274414894044026257412) (lf 1008893184392282128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 954868682172563520) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1044942874817134660) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 130304007577741) (lf 9297942726354516951070) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 1080981566367072342) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 6494001589552452780046) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p28739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d481d500b8bbe402a409c86f102503ce35c851b01e612aa84ec39d076d4136306904ca1370d8c1a45097a12e3aca84cc231046637d42048eae903705d440d43ed874e01b41f650978e163aaa40dc2e91035425638a8eaaa127019c7be503b8bc240ea848c1f30691423e0368f7aa11b155c276508b8f5615e43ec883c89d70e9c03584eb07d542261f78078908b21ac42250878b4a12cc3695085829604a2841c0791a851dee434877a909b218c426508183b6168c2199054a05f16b4817507f82ae04a2828c01120a141f6749803f00e540be263902e8fa721cc3e98332a0f705b416582e106420654108827ea0f31adc37e44098b9211747f443e9874e175420483e8a0ef05d440d5075899213f2839c03b00e541c61ac82049d57350c8068eaa87970e941e5506f818a1df43fa506d8ba617f2835c343048941a601d8070a0cf00e4038506586720912831c03900e5413e1d28045209d418622e865ca0bf0aec82ec4c90dc9416e15d832aa0b30bb4194505785660aac1a450558c0e18927a1c6071e850b8617082e703d5414e1658328a0a3055c0675023a0461fda827c4490791111e223843b0a35413611581ed010a07427e7c6bb069120e61cc82828fdb21ac41c85788e4b192432687251f9d1dae3b587ec90bf21a442f504b8baa0ff4824c5ad0c01411e0248ff6a08b1fdc32e882710a1410e03f80d0a08303446fa503f8b5217f281ec2190cb940ee17581a4a0731a542e88666a05f0e948175037839e0d22817c049205d40d62eb8fb2a06705d40d25031874a16b4817c40d079540b681381fb8e1e3ac20f5c1fb03d60d22815d02105da139c38050299ede1fca813c00f0036409626482bb020d408e41387a8a03b1fdc80e85f4a0431c2c759501f83fe112405644e18b1a19b226ec4e109ba146a80ec8271085406e7ea883ea03301b47c350178b6e13147ee466b874a19aa17dc5cd09a60f6a17cc2f9067a0bea80ac5ab0c01404e027807d00191df6431877ca023004c0078126a01f003c09443e5874e0f92806c41900f10b2603383e8858b0b2419b82c4903701b440d500b89c60f92097c03900e20064056412b825e006c095500982e6010c0c346e9863e0c6c58246e38dd215fc3715007892214ac22a47b990a61ee2802c6cb0d9a2e02801c1c5044940061c282f29fff03bc0944ffd8afa19927fdc4770172195c7104ff988ee121423f8bba9fef03bc0834ff5820a0b0a7f9c07f01991c1603f80ac8e031c042c387049def3bdc77c86711de91dbe1c0876e8fa3219c3e8485790d6215a7f8c07f019d3fbe0bb81c900553fb600e85989fd7173c7f4c39f07b1216e1cf805907b5213e427885a9fcf0a2c1a44fe582ea17742cc4fe381e6137425549db8bba017c0d149a980b63f324d1c9db13521b244d149db8d961b344ed4fe19faa202a7d6c01b1f593f7e3848ce498e7071c1224299997e0a64639481590ce20527eec3a5081e00fc1e54fdb8b321c6435e851a9fb317442fe4fd7873a0ed21ebc39f07ad1e8e3d18fd590d21fc27e9c05d00e51ae638c86b89fa30e742d083f707693f3e0f683488d731ae428d4fcd838e02140664fcb8dba1caa7e4c47d01c93f1e09e83750222054a7e2c13d06f202fc0aa4fc38db21b542cc476f838e09dc12544d989b21dbc3cd4fc18e761ce46024fbf8e76292a7decfbd17161cec5c74fbd8e921cfc603472d8a6e1cb2005c7170e561cb435b85b10b3100160058005013310b404c407b82e600f42dc82b9031901e603d800f00f13eee02e80789f7301241e34767801a1d9c3b24fb580d63ed27dbc82d0f1f219c3c74fb5874e13ac2ef83ec9f6705d417481a49f63132427b4faf82ea175c0d14fad8042033a7d5c52f02d13ea614983489f4f14c42284fa585160bd242ec049020d0f9e1d383e68ed71dac42e4fa398ba146a7d0c5bb00960f227cfc8270fd93e760ab8127004203327cdc15701a53e6635b870287cf139420083e69f2f17547c64f9581e20d227c4c1571f113e4e117822906913e4604380ce9f1f0e9c1f34f8d874e0fa27c3c3a71f0d2a863a3873d15413e0e1c0839a8f2f3e0c3cb445f88be3e2e3b8879c9f13033c01081269f0f178c1f44f858bc206920d3c175034d3e0e439882881ff040c07f802a9f03071c1254f7f8bbe3df61d383ec9ef70e9c2f183ec9ef314ac248844c8ef3218c3bc480390e6200a423c863108d3dde35b86de9eeb14ac2264f738a5a0d8c7b8c7170e593dbe43587e69037178c0d24807908e218c3f447718ee2201a3dac86f0f691dbe3b7881a9edb0d647ac4f438af23d0c3f24f6b8fce21ac4204f698c12192a7b3c1c7048d18162bd86fe8983130428d46038c0615ec3024f658b0e16343314f638af615f43314f618bb21bfa7afc2fd1ebb0d0c1274f5b82ee05e41a44f59838e082a7abc4230a353d5638b83670c8e1cba7a9c011019d3d4603180ce8f0f1dc43c280e48ee71dcc3c347c790de1f1a7a7c3a90756146a7a6c2a9106d3d2e1458837838e0d7c1a447c385120b5a335c5b7079519a643487a681ab19a42c2866a81a7034c00c80d48eeb1dd43e147638ec620dc2bc4f49844a21d643a87bf90a61efa3dec8730f793d1e02d80ce9e8b21cc3cb479f90661e7a7a1c869106d3d06210844a9e7f3cfc5e9846917d53cfe239847b177d) (ReplayFast.packedGroup 6 0x17147f44811a17220421f5c5db07d53a4e2e286911fd23a267f0848c9cfb10b47e84e718b660f22720c02f0ecd38c673d81bb1d4121ce4358df308b63a92437cf650df921ae22c84571bf521a64348e7f035e39ca434c1b3037639a2433c23310c717740d148539cf61a44750483d859604aa41dc5e307d520ce2ea83ea8e4b16c439240f39e9e03ca418c5c920c1209e0318f9c904b018c7c44441874a1102410c05b00e11f8e33a908085f70e7c17d417f8e2e3f2a0a7c13d029d055609e815482d705ac0bf43b1873a0ec21d9c39d07650ee61ce83b882a704f40a94151827a05420cac16d03290f6e1cf83da8f431f8c3d047958fc61e523c4c7e30f111ffe41988308fb320cc3ff479390661e4a3b6c7d90ed91da641387688fef209c3fb47fd90a61ff23d8c8530f611e1642987848f5f219c3d7433390de0cca3fdc86f0ff51d8643987608f9b21cc3e6480f90c6203a3bbc86b0eed0036434800c8af320f42bc481f907615e2285c8250a151f56410850a8ec3207c28543338faa0cca006c76100191da63b4800c8edb1db40064df58b9e016422c8fe89b6b176c1f2440980a610226a1c05d20cd0b261d382c893b705d44ed4c8987563f8a643c0591fd51cb638b872c9047153c7e247f1874a3ee21f3c06b07cd1b060348fb2884b1c6436041d182ee07420d1c175034506860ba81a087530ea4212418f82e6063a0c6c173031906260b98188831705cc0c5419f82ea067a1e3c3a5078d0f361d283cc8c2b1c6c30a472b8e2e1caa394c7170e511c9e38b872687d70e9c1f5429582f20a52255c3ab0955061e0b981868e5f1c5c39743c9874a0f221e2c3a50789056e034815a89d7177c27547ef80d240d23f3c17720991f5e1d28fa08f5714dc7aa47a780a601646f5444188820f221dbc343067e0bd2048c7a71d3e02446a183b700ba014c6fa905100e11e9e6a1840721051d963bd87e4841f052c063420984120ce410743b79a860edc02f87a70eca02423d3cd43076e017c72080571d3e1d962f184071f190ede72083b71ce115de030807089a319c42fa40f98a160ccc07c8822876f350c02a83b68963018403943d980fa03121dbc09105bf101c03c42418bb63e320fdc0611f0d02461db8e891d56024481580911d563a7c6a190b101223aac81080911c820f6471881331d12090473e81fb07320cac194828b05ce0b7c2588df483f70e641958eab056a07ea258cd4300b632241a4822b213d0ed68148fe885bf322472083d91c6204cc7448d43048239f41cc832b06520a2c17390a505be39c40b68079081e3a4c01a8eb101da3aac74f85c5073e0ed43ec876d0f56404c83d8db4876b3a7c1cf87f90fde10241da8eaf1f0a3ab216fc0911c820f64718813305bd12be0a58168848339041ec8e3102663a240488eab1a86090473890bb20410f6604890951a863a2401d8eab205a01c216fc2df1d110ede84a809085bf350c85d9096834b00ec83e410d8b66413a048cd432112350c04881a505fe04e43c58873103e15dc73e83990fae38c472090a71d2600d47588eab1d3e17141cf8c89190e0ca482c832b05ca0b7c75990a50cde17d4420883f10d621a43f387f1076e0ed41ed83d9096212bc20f84d10a1502463eb8e31034a3ac40488eab1d3e17146a18c8901da06c473e839900f20ca4195840f05960a2c7498035021a17d43378283070a4292086c16d1d563a7c2e2839f1a86210441f886b10d21d943d387f1001a06541ec821121523aac74f85c51a8601c400880391b6a043482050a5850620dc14247d79a8600ec3eb8e4120fb017403847d79a8606942bb8e7d00f2103c74987d700b637d474f80911d6205b475585c519120e6409f8329065636d4019810d0bea19bc7a5c283050a21961c28f4a8faf41a46a1410d873e210441f886b10d21d943f89013021a0f6a2bbc091048306c475541a59d5602440d98e8881233aac74f8d431ce2017c04883ef07e641f207cc8330fad0246738809101f1051e02f817513b6177411e8241034903e66a18e310076024e02f8070812339c47558e9f0b8a024404987f7104e210c7388eab1d6217d40ba8d431d561a3c33b8e7d1d5e08cc4ed40939a8642ec759805f1d563a7c2e2839f07b60bec2678e4105d24292048cd4300be3a240998e4102b63a2475881331c82350c02f8eab1d3e17141cf8eb3217a39f4853906700e23a4c6da8011005a051c26783db0fe61fdc185831b10d6209c3f3876510ca0edc1da86f701f215dc006809300fa02444c68df5137e09dc0ab80cc9d63350c755859f0b423ac480b8e92a17b06ec75550b187e642c474950bb80be40ea85cc7d90f5542de1c48168a16b0e1c1944ead8d323ab20d2c1a521670b741a450b1a02e07ea857c05b00e542b602d90ab80e2004406850a9817a42a27c2cd431912109c2198f851b6942a602d8df4a14f00fc2078fd2a133017484c50a59a864266096801300e13e160f5812e82b705d41788f84828f350c02e80710026005c8338db5006a3aac2d085c5073e3224094812d070e056c0ab82ef1bea42643f987f710d6209c3f38843076a0edc2fa8427086612b4259866f1d5a3ac42d887250b1a18343058fe30692051c28d509982ea426420481a30bba3aba7a9cf5300e1428e1758328a14305d417585e10341427e04280d0a077)) (q (ReplayFast.packedGroup 6 0xb9c10890a504fe1a641af820d0c2219b2006c42d001a3682166c39920b21c2c6fe40c18b42321c3468838801b109c215812f03fe37e2002c079083202ec03c83ef0122001422c8053001a320473985c51fd21fcc3bb840f1cda16843138dab0d1a1c5438588391cd639d4213839906520b8409740bd9c4e0146256803521390036048845900f20fbc6fa87f30fea3dbc3bb880f001a103c74a86271b6e20c475a81ff025e109c09f8e33006a0ecc25684f70ab6059c243866f050900361f780911bea1fe485c87f31ede173c0298459079e0034028839906520cac16581950bde17ac108827f017a103c06081ff059a20e438583ac90731fd440787f31ede0ec424384ad0ab613da1d6c42b1d76322c83d42cd990a41ec3858e9c81830e640298df50ff242e42e78329059606541088283043e0cac3f9877701820aec16686270e1e36f2166c70f1d3503066fa87f30eee3dbc0b6802f0c4e36946dd80350d323f442158db8805f3dbc029839f1c5a36c4076807d005e1d9a05ec3ef081e38f46d3813f10723912028c3ef1bea1fcc7b7805308b206cc20783b51d0a01447e88035027e38aa028c42708564184097400d9bea1fe485c87f5101e1df42e7816d00a6116402e8d4320fa004c01f812d059606542f781b30422087c1da839905da0a0c00680db0e1636fa006d07d007e350c02e82cd20a2122c6dd842b0d3236e2002c079075a024403c80bb000a00342038ea0801b1dec0288e91080e38fc38a8e870732414c0068e2f027e36cc06d8eb302160302006c5c7073a01440b680ed006a3acc6d990b11fa21f94334800d017a0652748c77b07de101c71f87151d0e0e648298e971c5e04fc7488db29d2f171c1ce805102da03b401a8eb31b6642c47e887e50fd219a4006880f032a17bc058848a9d23036c86140059a86001406d84071b6539167228e6f88563f42712cf9d0915001600283ad880e39ba002c77b075a01740b68051080e3a846d9803300091dee203904e817701e420c80ba8c4f036c04c42cd80ba350c83e8db1002601f48268128818716ac83640bb80f20fbc04882df0176312c6f58df71be63fac20787a71be216848408e7d1b42350c8148de1107e19a47ea81b305f637bc6fe8399065241ec19540bb85be01e41f78091081e189c1cf845900a6030c0b68feb1bea02ec3f987f901b642e43bd8e951b6e350c721813f1c6600d407687670162065416582cd1d160e6419448318856168c7eb803521511dee22c8053018637d47ea883f0fea21347f590971c4a06cc3bd83990eda3a5c0ff828504fe19bc34c82110bea3a642b488309c4b116402980c31bea3f5441f80db1fd61db46d840c39ce639b42e285a11fd23f5441f90288177189c029845907de3fac6fa87f30fea1fe43bb877d101e42e405d80c31d2a390c04c8db71c4a031c08881949c4b084410f8eb7217a3ad421586890915026603e80330131030e1f78627017637d47ea883f0fea1df43f98f6f1fd6014c22c909703661dec1cc80c31c4a031c108821f050642fc33785a10be938968628e3d1c8a04fc41cc0351c49030e1f78da7218a030c063807d0422087c6dc82830d3236ea3bdce850edb168481440bb9bea3f5441f87f921721fd43be87f31fd605b40298459073e01746a1876d0176425c06180c700fa084410f8db91b7606cc34c88390769189e1f78ea11cde3a442e380510366168474383990ef6036c313477b87de39bc75085c71d2206cc74383990b4201448608e3f218a0304313cdb320ce40a4420883f108a3dbc3349053032a084413f828303a607fc3378ea30856189c7e8871f006a3a9c8138e2e818301f473e8033085a1f943f4877b0ef2030404d821103a609fa862c11313bd430e028876502163aca860ce911cde01440b68ea100ba350c83e8db3005a00160029050a17f3a5c74c90bd83fe1a641404e459c7a39147e881ff084e04ba05dcf6f00a205b40a5812902563ffc07582cb032a02ec3b3802f1b6200d46d2402f9cfa00bc71650b1884e10ac09781ff1d453ace1ce805102da3aca3b2c07d0eca39f2854c13f1c651db602e90671b6e01f4061814b02523ffc0758e33005e1db284fc59d0d0a407284bc59d0d0a17d284ac05d1ffd42162ed8f7ca107419c6d05051873a01f473e803320a21f92840cf6f108240a2830c1ff1d1941463bd800d018603ac842504f881e3a42826c14b01853ace03e80331d650ed67458daf076a3a12820ce7f1cf20ed46d64e7d806639f281ac2fb1bf940b62d2909ca057131c1e550298d1a17d2810c33505f9404e2d683c89fd7171c2e78ea0896300fc2584e399c72390c0d88e3a9fc7017c03a4fcb8ba641e27e2c29101e921a64348e8b1cd606c473b4eb39d6639f27dcc0330b8a39f47d9d02907b50ed60198e7d0b8a0ed27d0c05f10cd369e6d38e431c7e38f42e2845900a600cc1da8e7c9f3b203c3f44f8988b611647524f87899619aa045c42301153d7e1c28f5e9f0b10b47eb45679fae159c7f44f6581ba036c6d6400588b23a846d98e911cde01f41ce8e7d02da01443f287e9001a1de40024f558d2219e46f688671bf53ace00687e49c6338c474347658eca030a758c0531bea1fd43be80c3018e01f410b8dac9d5f3a8473781b11cf53ab66d5842d1cd93aae742842d1b5d3a267448c869d3f) (ReplayFast.packedGroup 6 0x388a3bec03d0315083e0628f01041e06bc76d420f818a3c0410781bb1e711dee02f845708b23cf40028e228ecb20543ea46278b720632107c0c51e0233cc10781b51d7515ae02f81408ad315ec7c6450f86be3d62107c03d00be083a246c5af0315113e22c8e92840308040c3424380722082039c03d00e5083e2eb85af03f740cc0d1818d10ca062a063c5bb0319031684482431db63e8479e805f041e388c0fd8f2900a6102422e87f30fea3dbc3be844f1bba01f422a8f3301b603141088faf1e7239f40638f2688ab105403c444f84860fa676d83b580be419a178c5bb031507ee1218edb080e07ea173c1f703150b3603083e8848742241078e23048638dc03c840f080e105420c8f271e523ccc79c80351bea1fcc7b78fd11cfa109c6ee812f03ee06b475d4259807a061a121c2431e5201842039072848700ec0498edb00f2103c79384191e721054799820f1c46014c2e283ef08b23fa43f98f6f1cfa377401d81b31e4206b475d81f7056e061a107c05b00e2083c76d8079007a3aec0d684191e71083e02d82312155069e02d8140828f00840834141807a01c205dc44f0a1e115204cc63f0d5900be12185dd034d001612188628007001402f8003005e3dec6f9402f805e000c002805f00f20fbc0488071002600fc01c8df11b42037c6f688671bf621ac04c84191bed02662e486790b4239f43f28f6f1faa21047f485f500ae37840ad812d1bfa0ba43868dee809f17841788f98805f024403c8005000609646f9804f1bc2015c02f83ef0832103c6fb8df1005e37bc85d8dfd09a63ee4841402f800601e42078df1083237dc048800504b237cc1f7802f10d63e840dd8dec809f000c12c8df3000a01e4048805f07de10642078df71be200bc43585dd1f4240cc6f682e9037637ba017c05f20ce36842168e7d0fd2203c7aa848a800701e420c800500be01e41f780910176116402983b52176419c0018eb91b6e173406d8fe90fea1df41078e4309a62732001c3b5000a017c83390bb0176014c048845900f20fbc2e28fe91faa20fc00180db1eca01c41668dbf007e19e46d885a10c4d000e04880bb08b2014c03c83ef0b8a3fa43fa884d101e1df43f987771ede0ed4002805f20ce0f3c107840f1b4e0264246855b0eca410401784f7095a05044ed8211009e0314001909c8283116402985c51fd21fcc7b781411b6236ec84e80030ed9050622c80530b8a3fa43f98f6f00fa39f43b68e98805f171402f906708b215a42b585a105ce32140178e990282051a3b2c07907de024405d845900a617147f487f5101e00141da87f30eee1df402f820f081e0264246855b079e419c6d390bb073241a40b489cd110e052c269802f0eca36fa04cc05f20ce19e43bd8867059a026474c477b8d220f646d689db00fa0844062460d83e6132e30680ea876b02441da807907de001402f80bb081e132c73f80dd1d2a014c22c877b0f4e419c6db480b86fe0e6a3d3c033085a159e245880d10163dbc7ea85668ef702441da807907de001402f80bb081e132c3498e7e8997014c22c85c51fd21fd4407877b0f4e132c06e848b0376419c75547a78d22132a3bdc5c51fd23f5441f877b0d2217d42d081bb1d091dee83390408edb014c204821b20dd0f6634886791d010ed605d805301221164002805f00f20fbc834840f20ce0ed41ec80db059a36c46db85c51fd23f5441f86790b421c542fa43d986160c6c18a89ab136a26841cb828b057d031e01f80928177001402f807907de0244203877b018e16841ec90bb20ce3aa46d985c31cfa3dbc42080bb10a6189e38585f48177017c433862701750f6603c8407000a017c04883d90c4e3e8471843d980f2101c063877b000a0fbc0488e310177017c43390671d4a36cc33c80db0175013e71e8db1009e0f6232ec1cf0b31189e7bd8f888bd721042fa420f85d2067c0958211041d132e73f87151ced0eb680e8fe885cf086c32e42e189960f32166c05f10ce419c6dd4259800a017c7bd40eb81020742063c40708323a8205dce7d085a3892028cf6b0be9001603c800500a237ac6f68419017502f62ec886e817706c46fb4051800a01e41f78091059a116402980511cd2037420c840f1ce639b42e286910b423fa43f987f51ede1ddc3be880f017612342ad84f7027e02f205dce6d01ba36ac756807d0066122c04d82590189014603c841900f20fbc16680911bea1fe485c87f50efa173c0298459000a014406e8217018e065405d81111c71014603c83ef059a02446fa87f921721fcc7b785cf02da014c1cf80051cfe03ac71c81b31cee01447b2840f1cf2168409f8e29006a03b484e8767095a02c427b819502ce414a028c00500f20fbc16680911bea39fc0298fd5107e1fd440787f31ede173c22c840f1cf241042d0876d0bde12342ad813f09ee014471440eb9bea1fcc0b6805308b20e7c02e8d431eca3ac46d6814b00fa3ffc0948e2901d6390205dc0bb018d0b3603c8005080e106475740c19ec63f6205dc14b107a0652006c5d10b521a542fe400580f20fbc04880bb000a312c6f584071be61e9c2e78419081e37dc6f887151bde0e641958329059a378400680c110d60b8409f8ddf006a3f443f286691faa41ec81a42e19bc20e6419482cb06560a2c2e78c4b1b4239f47dc87e509a619a46fe81950bb2))) (q (q (ReplayFast.packedGroup 6 0x27e2797c0b5017228d276cced9205a3cba062c35f05520312886c04507991af635e8598a217017c0cf4f4d838e0d7c7a68204a21302ac5e650ef816e153c0aa45318a6243ba883c207220b0aa41a45103820a0522880c0971ccb11b473250e58c3e4392072c09701c943fe0e58614a1fb0d94055820aa1f702d4088814ea1f302dc0aa50f7870e0d2287ac2c30582040474d450b8f42142a173c04305cd43ce05c8224a1e3145422550ef86be04140558148a1db06f40bd82c521d703dc09d45bd877a16f2363c6c70fd943a6104820d038e0a0a873c78f0271439604b81e4a1c70c6c86550e18fb21eea86fc7bd0fb5436e1af90daa1bb11b486b50db84f2060c86cc1c7040d435e04b8eb4a1ab197c3308598a1a709bc1c74d3386f234ca3d3c3f10f4d41fe20b8fe2889f037422741d586a207527dcc3f51f710cb62db832c89a317042684edb88d23b6a7a4c54b1e9120f6031907e806300c441e501f808a407a4d5c0651355213601b884c9e7316e479c4dbb806a36ea736c3551cd9013e273804e9b4b01246d250d18b5e063203bc04300ed402e1d3900a85f7015c17d44458b6a1112078c2af01e10b862db82e085e3012c1784ea986ba3aa2756c53b1d5920ee036883a9ceb39d40ef50cf8fae043410250cd82060522865c34d04d60e3a196c3c50a720cb2864c05b0491431e288814889b313640a950c582aa430e69680e6a183152c08981528a17107c291850a9c5b091c125807f1c5942fe323872ca17b156c0b444458086080c0c7432f8872111428d42db8b623e7216cc2db065e0b62078c0f11b610b8602482e089a3167426850b18ba61802855cd111a2606c468d50a99a2206a46874a13822604545094fc98c123f2284dcf6f210510fe21f864881af018c06b490f871a243a843c0651fe13fb600f8feca10716847eb43f987f210fc3eb504f8086413a840c047208141ee0259040a0df19dc5fa506196ea1d145f550518e862faa3b5c76b210d413e2da820303152b462598ad0a09b00f482050438d4616a432648398d4616a441c504183f23a6a81cc23901a540d62a881549ed717d47b58e7ca05b06b4048502ba05226ec3a289e2a0531d2c80ec743137d08060368200889f0fd422745ff8d3617fa004c42d00111dde304903880130fc4019848b0f4e2034004877701353fae5e7874516cd2b1e33f8ac6849b011c1264fd18ba2198a7e4c5db0cc53ebe2c6864e8edb01f406c845d0ed93e763048fe49f330604102495989a625627c4c5b3081610fc1e44f87843e2b227c2c5850c9d3dee2eb86009ecb01f406c809a9eab212c7cf8fd69e93044c0a8417f8a660d8c0bf4f3d8bc601b46d54f3985720622799c62b0c6e1662794c71b0c1e146a090c17702ea091208dc11b024200aa793c4ed094a13f2126c2bd04993c860e6824a9e0312fc27b4edb8a3e399275dc6350c52166275cc6d70db6166275bc5870af61b9241ac78910693ad613380e8865b16dc43783cb03cf029c0a441e383ce0cb40f14eb387e235b2758c60b07513ab61b4872a8ffb149c3fe8e6c9cd714ec7354255869a09547564eaf80ce13b2126c5b9031d0926126833f04913ab60e281e4876f0edc1234eab8cb60892754c52d1ee13a9e32d8f490e6d3a9625480f49d430d747b84e9d80ca067a275c4eb10760bd274dc5b503151dd6112877508c13a660cb83269d2f1af42554e939d0a0892748c5b503113a1e19987cf05a53a163cf87c09ceb0cc41514e73831216e42da872e9cdb187c29387229cd70da47b841d5866207541514e65883e10d2722c197200118b631c862d0b3138de1b38e369c8716cc1e54e418a5a1caa71fc2d71c7b1f443cd4e378a5a38aa719c5dd034138c61028e2f8b6a0632716c065005538ae31e8f709c4f1fec21a4e259f161182711c5d90df937f637786f517fd37ee19f8206902b205425a4df9897e146a6fbc2890fa517fe2e885fe9013175c0d047758eea20226f9c5b9031121c61d4851a8ffb21c43fe84349be3011c0c34deb8b5e06226f0c06b1f1d34ce04b80b504ae05547e48d2d8f0a1e7202ac05500b2015c69640559a9e01546994ddf8b5e1df26eec6e50dbe0a2c84d40f9894603e26dfc0f1052936f603382409b7712cc8164d9f8b76102c220400580ca0012017c02f1b3d36e6021818a9b6f16bc7ec49cd8b762732435c04710d536c635d82949b5716ec02581fa9b4f068c4329032878f01141e34da587f640aa679c5bb00960f32308c61103a1322e2c6857d0dc9321607782b7020d320602382bd0c4d273602583ca89bf137c26d851a935708c482149a1898e1fc2443c35b029121be0248f8688830114220486b8b5e218e15b818c90a701ac7cb484d8b4e3f5a41ec5a71f0918562108614907317542ff483185160bda3bdc0671f2d0fa620286008403178c0d140c583d20d2203bc2b1040100be03c802f018a3c0420c8f3903620fa2017c02f08aa3cca017c0c51e021194017803f081e01dc02f8edb035206c475d8f390b5e180c107c6010ba21aba017c0c51e02377406f802f1cca3c9c019842d00f2031478083ef080e10647948f3900ae1a440d885670ef63b6a017cddd041e3c840628f0100ba429c793807907de101c20a84191e523ccc79c80df085a39f434887e9101e06c42458edb08ae11641748f3d005e) (ReplayFast.packedGroup 6 0x2ae4016836b051a0e1c0ae8159165e064c5b980b910ea38041678de29c9746040df802d051a0e1c0ae8b2f157209740c9914f1bfd0a360b481bf805a0e44016837f037e465c74e819f221601a41bf8383051a2ad4507820d816a0832146c28d1e5e0832146d1af13f1083612e8d12837f06fc8cb802d07060dfc1b5833d1c962ad4507825d016a154488a879d0f0a430c1b5833f06be4314070808d04160834881863f079a2cdc2168d5b1c12016c1464e4ba32e00b41c1833d221246ac4fc830b0222392c8ba8d4ca21300b41c1819313f2431e1858f99822245fc7a6d0e70f3506fe0df802d06fe0e0c8cc91971e9a3efc8ce8193016a09746ff4f4d805a0e0c069402d805a464247dc0b7226900b601681c706be09dc47d91b302c246247cc85dd03361dbc7f88205218e3d327ccc32102ea09dc0e3835f2066449c00f805f231612748968f990306081c102800d221245260488d91036e357a896c71b0c12441a5a1cb4b0dda2d0a7ccd12d1fc92f761f98d8891f700b413b81bf1ece3f0439c896312ce462a146c35f1f3100fe14582f2805b46040df919b236a00b488c80318642067c74e8069006246ec12e87391696444452681111bc900c60cf80691d3a06440af85572376097439c837b16962f9c8ca8bfa805b46048a491b5233606fc190802d006200fc39c828c8f4b09740c991bd00b63cbc6ff428d95d6444412e8193237a016c6ff4031864200fc8dd825d032646f402e805b1c92057c6ff81150aae02e45ee402da36a0c840df803f037e466c8da8321005a0a340e9829700610a361af8181057246e2016c35f03a60a5c0bc8343051a0aa4102809f014a00ac46c802d11f500fe39c8b4a806346ec016c25d032646f4734807920ce01c41f78dc1005a00fc75f85a702d61e947cf8031082a3b0a8dec25d0326352a8dcc071237209748ddc73915d546e660d8d67236f07c41a44d679ace1c7c6b151b5a30246cc8a451ab84ba46aa8d9d19b06be0e6a8d8cc1b183a06ec61251af8616044469751ad9e5e344a67fcd1319fe036c6af482782220c3c70388271c9d46ae1858ebca3530d0c1024d1f9d3a442c7198ab91a3e2dca8d3c8470c4903161af80c503ee431e15b90c6a34b343c68a81b91a35468e07387918f0a1e420d1c5e100ca068a8d0c05b00e20044066519fa02241f28cec73b15d13476690871f1a39466e8c89197a32e06fa8ccc73b1691465e13e8fc0a2eb0d7c02e917500e1465637a88758cb615348bd88750e6d347e32d80b91a3d464e1af809322eb06048ba5191a30245260df91198e722e32861c35f0302040415f41bfa3022e3c8a4839123022e3c8a4832118120e645a682ff12da25a40df81c72322293c08890c304e6301c8c59119048d430e8c08b8f22920c845a69191149e044460482ff223206fc0e39181171e45241908399232246245e88b4d149e0dd4088896d12d23d9c122918b015e301c0a7847f218544668bf86ef032244627cccf9900e106fe8c08b8f22920c846048b4d05fe2bb48b0825d06e6464452790fb02221e743cd87b10fa206fc38582d8a29346045c7835f2322293c8a4828b06fe0e6c128827704fa2bb460383790aa244548ab86550f3e064443b82f50dd61cda8a4d191149e46045c7835f169a464c1cd838115da458405a825d061645228c9d191149e2d341ba9181171e094413b827d15da45846039157816a445432a91570f3946468c08161171d463e0cc8246a31b092c12285dd00be40ca7ccd0671f31462e86d865f0cc24354896c719225946261af915501560adc1025187871220da86dc63921b50b563ce80b50f7e0882111c7bd0f9a088c39882d4a2f7196c8bd518581722fa28c1c11105ad460639f916ca20714d4881517f8aa23f1a876c19321d945f623880e6a2f702e4113517984420cc41695177816e153c862517580760afa87dcaed149e43ec5a65161a2c22d328b9c9ef222a29628b8c36321e545be3a28749180945b63a28c08a2d7023404b81490a722f428b4c63f041144267fc910922cf11b45f251658c7a39aa8b1cf4f001543ce31d872ca1bf2a7487990df219543ce5768a9d17d20714879516183262bb28afc36f21dd4576286851508a544be0bc912e9e0b10cc782515b88ca039a8acc71b03960d2288ac5512229455e3df8226a27344e45745155815644a23c3c7870f39454e3b987baa2a30de40aa514f81722dca8a6c28d106d032606580c883cf04040f345bd8c6e16f28a5c30b032645267038e9d1d79451e6a1815ea28b124c8a1c63f0d51026624980989fe73fcc0078704a2831ad4384876a841b0d7c31c8183041944fe36f82c2900f201c312513d81fa0404015513b8a9e3f1a1ddc3bb01753fd61b08ff4a203149c30f9100a27302d45254ffd8af63ff289bc3430672197289ac47701cd0326064802a8ed71dac6dd513385820b0c898c047031543e65f290f9149544be146802aa25b0d7c41b8f5b051e1662749c82306f23a4a864c05f219144ae3fd8780a25314e40a45127848e446c1255125839a093a32ecf5b0cba0d22891c0b721894486130826b14b1447e021848ca23b019481d511b80ca40ca88cce3d05b1445e1478348a22b02d40aa5113822e053a888caeb016a2932887c57f0af61c0a883c35f220d40b65f3846d179d3cbe7978ad5016e)) (q (ReplayFast.packedGroup 6 0xc6016814302d244b41cc839106420d848e391bb038a0dec16a80310f4a209c5a547a583261e948de906920ce05246e08539012e478a413c73916990a1e1bd8287149904de07b81368f7b1ae436f47ad84c636e415f4263857e16e4161414384c61eb48b7836104c643cc3d68371028639ac30b802d044645d48df91c1038a432c3ed87dd0f7a1ed47558255012e2eea3d6c143171a46240a1802d04462ae453881c506c243cc5b387e716e5098e0a187ad171e098c1bd802d04462fa432d831b21bd1f9e1bd80b90cb61534236841f0ee91eb60a182cf8e7e4462131caed02861cfc55c4227851643da111d12123a62ae2110c73f1539039623680e4828705840a18875005a088c0a1826306c208840e28227236d0a1e05a91b91d0a4452113c0b506f60dfc88a879d0f7e46e46f18393104d088654c87411535050e1b0816104460dec0a18ead0dae14ec735817f0e2e00b48798629044e095c0e282cf050e29345188097063e3cbc070877f0f061ef43c78221027206440c98109007e283a143c39b0d460584113837b0b6202d41438ddd09961f9c0e881490032093483491a4850f02d412b91150f3a1e6c3c287bf0fa20a1c8b042cf84ae39ac1bf82cf115622bc5268a31141e1bbc75d8097061e46cc7f983931dd6381c7b08ee71dd6087c2f08ebc859f0dfc1bd91150f3a1e141c980b504ae4784143c09701c1089e1bd85b113de2a6c8b9879d0f361efc3c7822706fe37741cd81c304a23aac541422794c6044418781388447050c1b08161005a29644fc8aeb04460e6c167825113f20df48798acb012e4762111c37f156a04448bf830f1e99050e0a1816104463efc5274223805a0d840b08143235e44b4140839b06d60dfc8ce81c5016a0b548a591988287089c8d581610286370c4fc8257038a0dec1b0816113f200b487a82870516283c0c9830b04461e2c3d690ec9b870d840b091ab044e050c8ea813d005a43d4143828b237607141bd911505aa1e641aa8332844b0c2c7a64143844e46ac0b0802d225a08944fc8a4f06f6050a20ec54d1d4d050e1b0816113f20714016915b05160b041619133008e0bc409f81430b5e370c51880bb08a63cbc51a8465083a196c2a687749b87025c30f8ddb1ba234240d980931b85456e4fc8a0f03260c2c0698f2f23a108968dd80b506c205841bd8227038a46ac016912d222a1e643ce879b0f0a1efc3e882250ca2456c14582c1226616bc8bc515b8f6a02d40e2813d06c200b416a835521ca0ccc8b0828705820b0c178813f22b602ea87dc0970c3e078a840c30b027104d63cd878f02693c8e43b8736844f00b48d58a5906c205844f78379016a45cc3ce879b0f7e1f4411391d506f243ec531828b06fe0b0416190810735089e0168161235644b40168a5913de0de48b9879b0fa21e743df8551016a0d848f3808d21f64314531846505160b0489982f10b5e02ec3548a7f0ca210bc21682271e0e06cc79151ab82c246ac8f28a4ea357477c8e491bb038a47541b0837b011a440c05a91e905160dfc88a879d0f0a1efc11082250322194417a86b70dbe456c8d551e9816a07141bd91150f3a1e6c3df87d121f63aac59d5179a2b61aa28b0cb3721f704440c9830b22f10b5652790fb22c20b528f3c37b13de02d48eb9172a3bf46ec0b091e723be293a8f3d1df23cb1ce452651df805a0dec8e3825723bd478e39c8bcea3c32cdc51880b52295477e05a91d7222946ee8dd8aeca3bb132c1a451db86fa43ba8ecc9f915aa3cbc87791d79a5a03828eac02d2259474e130825714e1474668a910b1c01473e2ab815ea39b0c2c09a51cb8a22146422551c9805a471e54e91c58e722a6a8e1d16f232147063a28a9aa37f1d145754eab86f602e475551b9980a0dec32a8224a36f0a041cd51b58aae048c0af51b3872637128d7ca9d0e762a62131c26304ae2a628d6c1b91d8946768ce8aeca35716c42d586a8a337353469c81b91aa544b612e826714b100b6016912d22dd00b6016912d2321465e25184d98a96136289ad1351ac1465683e906700be0bf28c9c3752189067675c802b033a047c01f5191a3122e328c5c05b00be09128c4c741171545d618d831f1719453e1c38168a21309bc12e8ab8857b0d7c15e9091840605226fdc63d1bf60e6a0dfc71706be39ac29d8ead05760ab48488148805b06fc884835f005a453c8ba81f30a763ab48c0c2bb029145d6016871706be0d241568eaca2af0d7c15491b6a29f39ac01651359a7606b46a5512da2ca00b2884c391037d430e1e68cf3008a08120dfc35f037e42d61c082770735392e2c4858f0cc538ce68a8d0101b635ba0dfc1bf04fa00b438b835f217e0e4c29d8ead1cd618c40ff8725055e05220dfc35f037e0e0c1cd430d8bba19920dfc35f07360dfc0168e6b0c7a378c0df815903260c2c1868ebc837f2ad44fc830d037d378e5a487411695347e2eb85fc90eb292c3a08a4c861b00b40d08e331d3a442c2eb830d02b246b2186c63d0d5506fe0ac81bf061a3af40c982cf8e822ba20dfc15906ea3014575819322ad056612e827315d100b60168159070242da0acc02d230206fc0ac82cf05c6347a167c159230206fc0168201067a05a48c9838702ba2cbc719830b1aea34546b6845d16e505660df802d02b20a3685a816882b3392c1289181037e) (ReplayFast.packedGroup 6 0x2f345749139222a43143ce878501c20234216814919020b841028d5b13523822085c08f04ee2ba40b0839922720c5436d40f18d922c5204acdf31d221ca2047c02d222e209c73586171d5a1b0c29d871723860d6c26587b70e822a6c1a8817d050e0e040478de305120c0c15187c90f72078c0f0808d038603c40a4408f859608440be83510e8225944b0835b005a189c3b98161011a02540478a4d02920df42a880f7054e1e0c3e4810f02161ec43b481bd03821ea42f48194850f2a6c2658aeb02c2071414347b7904e470c7568e6b153205f41a88c05062e185c36184cb02c2292c1be85511d6a078419882a30f6e1f1275ac7b30f6f3d1487c47afa0d200ec00d81068f0704d40a947738f06078c3db87bb0f5e1dcc0e0868d1d691e0e341868903821e0c75a5199a012061c01e8d00a3270d2c1525189808e08128c2c34b069a297a8c1c157049d4606253851aa0c743ac831421384260b4a7edc5df1fb545e68bf86ef22eb1e6c3e8916ca2e707141a88332a1fb18fc87e516d85120c148c15073882a41ca8b5c65b08c11c8e1a9872289c3161c2704e3f9636292c5a48c0522fe0a241be86ef022238fa0a3c011028d459e2ac851aa2c302940a4412180460074090515b86ce0d228a5c5b50c9144b6011801d01992fce3668bf29bef0dcc6fb512b8c7a066c394512585120a8a88bd117163944861b390bea2370e0c88cc3270735445e3a08b1a88c3107c2368460a1ef18ec3934e3d9e8a38f287ac7451639437e299872aa1a30d74395502d8baa16627c1c38723693d2635b8eb70dfd38f63ed90ca8f9b0dd43e68f4505a6053c0c88ddd815e09123e5c0b71e91021611f80848f2704ec3c987ca8f1316d43c442ef85de09125bdc1c71eb22d0e10387ad808643423c1c7af0f051e2601e818c8db7034c06a8be50cb6386a1ddc4930775189e18a831f16390e562eb911a818f012c06342d7822e152c16b8e3d02a50ab613d8f8281e303c41a4419d8026006c038419b8416081c0a1c0430c4d00c65a186ef0dea2fea016c2ad238600b40a1817f1cd6185c756836321e614ec01882bb029202340cd87450729066e54d8bf1205a2f3c5f38eb50a4644ac73240318062050c38b8ead0db605fc156816907121b5c0cd8ddd039a0d8c1458dc3005a3d6c29d87ad072a052408080fd0e0606720cdc2ad23860e540cd87038e8a259a0cdc02d0062050c15681691d5a0ca41ca836321e645d436d86d70e2e0e247ad8e6b0a763aec86a87030292066c3528745153640b45e780971b991c0e0a18363055a39ac0168329072a43cc8ba90df025e1d1438186a51ab11c0e8168d6e872b050c1b190f3055a00b4735861702fe29c45bd8b67012e148c5b9846d0f123992156c2ad0e060c840b083949f63357c3468d60872b050c1b1802d09960e52455cff100ce016c20d47038e060a2c0a1802d00620ab429d83630e2e1eb40a4810101fa22ac7c98fb112bf259c3a0895e9f630d8c1c0828b21ea00fc38b8349039a3d6c01581251f6143d61b190f50e5d1eb609f87aca1db3fe48b38bcc8e0700c41c0814306c60e6c12882ad02c20e566f187030e820e52875c019001e02b281ac55106fa054a7e0c37d20690ab6018838102860d8c13d839b064205840a183630e2e3d6c17f90f3006200b429d8e6b1d5a18d431486d705760ab40a48349039a02b400b800f1d7243547e0802d02860d8c879853b1d5a0aec0a4812f00623fc412485e11aca40de3988d689f83099c4f78f9914c521361f7884c85b3161c2fe42cf86360c2c5974143859e302416c81428e6f1a0c61342d9859e00c416c827b0e6d34b62c485d9224a00aa167cd2d059d3a16615871f184d34b601882d904f63f02400c1cd0142022a3c4c8010f123ad2603c0ad02910e565258be506ea04443d2854f016e1e6c8c98d2d0f1e11b404691cd072a2f3243bc5af0b560b12413cfc10e6f30243a08c0685b340dc16c832104450b6616c82228e072d2c5268be706ea04443d2854f016e1e6c69691930f1e023481691cd072b14e407b814885b340dc0b090eb05fe00c41ca8b4d1812293c1be855122fe1bbc088879b0f3e1e3c3e88877104e0b6439b8d2d032219440578248872b40dc1ca816121d600b48e287390e0534b60708d2d029d1c0e5a58a4d22fe04443ce879b0f0a1e3c8e680f71d0a038405b8be68b1b16342c28702a1d7099c8e450df84de099c538508780d2092281bc8ab0445066e7df810101fa03247908249033600aa7dfc17702ea091a7b0cee51cee07746e24f2f86c2440c08287ac9dcf092c84382468243033c0904ea7857e098c0c54e85811a025c0a4853923c5376e2a890c48c9716d43254dc38e3640da08fc5850c95046608f8119005537061b68069048922ae018887586ae3e0a3d2c37521dd184638c91168997099c1398a9886db092c12285dd20650216042861084470b3c3d241438e8a2e3a018c22302d200c401683630e2e050c1b6828b070e0d2429d83631cd63ab4265918086db050c194822380620d8c38b8143005a0e4429d8e6b1d5a0aec15691dd029100c60a182ff005a00c40b0822311562a745768b8f06da0d341c787e10fbe1e143c78874915700c40b082ce90eb209c8c280e0904f00b454e836121d645aa0f3c53906c2079a3d2d16d171d0b5683490670291)))) (q (q (q (ReplayFast.packedGroup 6 0x307a32cc3e721120fbc61083f3183e0bc4063853113990f9e1f78ddd07cd17b61a3833b030e06342da820a8af31464288907b238a11422bac70d0e1232cc3d88ccc8ae733dc3848cf48883181c338862487f333243258ca487cf40b461285ed07ce307c8e685db1852144c1d381730a221c6c28c85bb1fb630b48ce8c1907de273425687d7084e031c14b82f103a640b461285790ae615d41fc8c230cf2131461587090da62164423862508810fe62bc857507ce307c0b985bb233a30641f789cd095a031c14b902d184a0fe4424884f0be606cc3698c1d057230aa2bcc17307ce307c2dd919d183247342ed8c290a260e9c288871b0a323f6c616902d184a05b41f789cd095a47342df80c7052e131461587090d6a1b4c42a87630c0e110661381b120f6306a1fcd1cd0bb630a43eb842705e2074c2dd902d184a0d1c19d83f90882082c61391d920a90f9e1d3871b068e146438c8513068214441a28173073a47c42d08579233a3f6c2cc85bf0bb60f9c026806b00ce01841f18c1505fa093c6088c19185a30a4168821f02da2acc55881950cb21bcc84543e7a3e205cc2bc919d07de0fdc6ee8c1902da1c6438d83a70b32176c61485130a2214647ed8c2d184616fc2d0839d07ce3e3c60a84cf05a23e242f981b3183a1ec461586b50dee21843f686070c96309a7c4cc190362306a2bcd1f107ee0fbc1648ddd18450b262dc85b50af616841ce82c90ad20134035806d00c2305460c8c27185630442e38f891852181c10f857923eb47a4616457982da1ad4168857923e742e40ca51f1a05a30941f78ddca05b05cc2d7902c9f131c6c2ed8f8923df1a7c331519d8e361c641d3919c8d8f211436386208c33186400387eca35f273426391aea3db1c642f086fc990b011c64251e98e3247a28f5c3f31b7510fe38d87170cde1a443438c23087e309a8f4c5df09c61bf26cfccd90e12336a025c04b068e0cec6cf47b18e321c5c15c87b0a3cf16d43594f898e360d1c1a085db1b7a09143364d9f9b3e3e2410551e59f5a20f2816c71b0e320e9c81651e3808607dc382464b8d4a192a8f0d1af1399477e2198fd6a3bb131436f464b8e361c5c32551d98e361c5c3378671184e192e0fc864aa3ab1c543858cc0a3a713946f051d1996a016464851cd8e361c640b983a50b7616628e4c5c50b8e32528e3c5a10b3e3332039c05f00e53c8e15b90088f3f15441bd88230cb61e7c79142ef86860bba425c63f0d5d050e15c814287730ee442551c583ee0bc27aac1f7223d216e2e7885a8fc710cc0198f550fc505ae01b816aa38316a473551bf82fa0c5473b51bd9aa206ac6b74d5586f202d42a290c49a8f351c6b981ab1aa90ee67cf83b8a37714bc0a451b986ba43ca8abc5d507c942468ab85112121113e029844ea2270dd48894e2d9f7e38b273ac3511ce9159e1f8856689d701ac27551b7836e06a476a5139874e05d489c51b5837606d46a251b3866a0bda8b5c5ad22d546be26282c2a2a30dbc8604d05816a454206cccff01b2037468251ab81be33e28cec5e30b31466e02283c89d6b112475a509186be0adc84851759ac2356c1f98d5c9f173e2c266461f812e187a8b7c021002602b28b6c1a91aa1458e0b99162a2070d8488150ed939a07dc05d4a57a1da295a8b5c0450795458e0bb8206a2ab16d4327513f939a02ea89cc5e31e65445e89985870dbd44562d585af058144462d683caa21b1bbc37a8b869a0334046ac80df1add22de3a188b6a20b34146c984331af943e61b18eb90e5d43b687681b103763532876cd53035e35c27d7c57f1f5d433631a863b079942fe29c844a9f171f5c162426184d6098445e4f858b6a1df27a9c57b1f0937e6008800f0199130e2618df89e0b3c147894eb58b66443271fc33d066a0b1a6f1c03b058d377603080729bb71e5c0a942b185624412603cc071bb634f40d6919a9bb7301c0d9919a980f35146b881ab23352fce1a18339058d295e6a58d61036635623fec7fd17e6295c133898e8ffb09bc3fe4c058b0e15ec36f49878a42147c28e8bc484c7098c89f47fd84b609944c3461f8c3e0d543fe4bf384ba094c4c44b8b85e23a4480480ba962b14cc7e1872a953345b414491730f9d292e0898135218126a6144917292c305f4580482786920b7412247cd8a76458a3dbc37522e91ec62dc86e081e303c45f98b1e81e31b2c07846dba25a1b6c2cc47a98042004c6034783860a379a3b9c05b1ea51da6008800f019d0a560c6801b0afe0a5235ecf4f0d7a146a36dcfed004a0332313ce011bde06b470c45e99f5a0a52265cdf31d221c9a16bc37505ad0c0e2a680b922d50a8e1b29154850f04443e6408f805a023c88b41c185960652085c53506ca0294866408fa2de042c04791c282b3354404881ad1b21023e3a0808f005a0d6441382730e2e42fc5e7847f02b2071c1c0827707360d240b08a4d064e0df42a882dd1bba43120acc08f06b242fc5e7847f04e62bac1bd8161149a44446ed410f86f64452085c08f005a2e2c1ac88270e2e42fc5e6810b02c2292c1be8551021e05640e3838106920e6c19382dd048e091432880af17ca43e40decf8b08c1043e0858ead0a76023c1ac90bf0e2e301418b8161149615441be808f06b200b471f837f0736043c0e3834905ba091405790ed2189043e525855106fa) (ReplayFast.packedGroup 6 0xf9c38d871902e61cdc2178c3905ce329449d85bf0ba2175c6658c930c0e40f249dc71b0e321c5c431c59910b3250439c893a8e6f2ef45cb89230bee1662368c73d128115d60278cc508960f9c2e287370da2314c32b87f50fee203c4218575194a21846648685212e122c61c82e70b7233343898cb310b2307a245c42f01b6122a430c71b0e2e16d40fc864e90b30f9c826807b1992333438790968aeb0f9c0dd81b10d2232cc60f8c9300f6017c81d91c7199e15d42fa4737809e331422c8c530da3069c60f465780a6116474f44538e361c6438b8173209e16d461f85990bee19221fcc71b0e321c5c0b985af0b32174c2fb8649005d0fce2d085a519d50f6e0fb812e80ab00cc8ef4051885610b4637904f1861013e0288415009e0f6c2cf85c500aa0fcc1f3871723621c3c3258c270e3e1a0c2fa8c0b107e124c7ea8bd7183a307c0d98c1907ce109c2198c0f03ee26ac8758c1110ce1024614405180f215941ed804f00aa01441f98c1d0e1e167c2e283e70e2e06cc0dd8079236230644908c2d0e3e1a0c5da8bb10bea1a7c3a5883f18522d847ea840904f6068c60843db87e61154612405790060c0a027c05500a20fcc1f3871906821c5c1a2804f198e32e46758ced0b72320463686df006a12b402b8ce70b4642743f28fd50cae326442d8c25099e1b4202bc64b10c5013e02a804f0b420fe40dd8cb2809f01542298c810b72171402a805107ce1c6438b86a7198232cc63380350dbe12b484e87e51faa1cdc02791ed18ee133c02b83da8e6f17141e783e706820d148e883db099e3074368c70110c20bca353c1b30cae115460c4657990221246168c13009e04cc60a4453997e06cc6158849193d01563d8805508aa30aa02ac05100aa1154616405587e60f9c22986570cca015463646658d4e331a32cc7190bc20bac37f46578cde1ec48e385c507ce015432b86650cb247aa332c455183d195e22a8c1289cf471c2e287f710861732229c3f307ce1c6c38c80550da2171432b86fd0dfe133c27382cb05d61cdc02c845310b619943fc821123e51cde6498c6518ea36ec02b8fb28caf0f9c1f980550a22145c3d884cd0da217842ec86571926319464e84b30e1e41ba32bc5d90f620f9c1f980550da2471c2e2845305961c04267885b0fee210c39b44538f62216402c91c70b8a0f9c22981b11d3e1fdc421870f0cae17d242cd1c70b8a0f9c334883f0e6f1c3c2fa81b10caf1a0c33b8cef0c9632ba229c0590f62471c2e283e7032a195c2e688411ede1c3c2298bb31b762162229cc1318e2105422946578cae115461446d1998e31b4353cdbb0fca19a47ea86d10b7e17842ec8c9919d2016442d8c87099e1a9c38046d18e321bf437f84cf05d6216c64c405587e60f9c42a82b70b3615ec2da832705da0bac22a8c250b8a1c6437e84cf079e01541ed87f710861cdc2e646a78596196c0ca46599ede21042e6c70f0be9014602886590d4e19bc2e683f3073e0f9c3d8841510b2309461585a10e1217d4420883f1ede3f548f582fb1826305442a8c85095a1b4242cc415183d014632c86a70cde17341f983e70f6201446638575238e17d441f8fd505f631e44308c1e80a31ec433783f310b2218402884ad190a30ac2598c1280a32acc2d083f30cde216443087b10b9a0e7c1f386d110aa30ac609870900a236ea368c3e70b6a30ac30cc5a10d6a1c242fa88411ede215c84e83b10da218646134ab387e619bc55988598dd60f3c1f385130e2e145c276885918fa134c2b28bab0e7a2ea242cc3e70b9a168442c85f5107e3f5417d807918291966353865907e6218c34f873119d1218e65c8cab236206bc4248c988cb32eb435383f30b4219bc2e683e719ea1c340d985f5107e3f5417d886323621a7c32c4cf58b4219bc2e683e710b21cc42fa8cbd107e1a7c7ea91b105f6218463b486390c2218a5d6c3f3198e32cc0d98c1f1092324a431c84918e91a9e1f988630d4e0f9c38b8bad0e761d1c2b28bb0975b0f9c38b8bb50e7a15945d64c7f8e3e33aa559c8611849218e39885cd07ce1c6c38b870b10c6332c2d08ab319de413c2da864b0c92310c657842700661a3c0288fd69567168438585cd07ce1a0c2fa883f1faa0bec63f886118510eb662d8cc900a616841d6430d8e3608cc18648638e1617341f3871b01aa198c10885dd10c620fc5598c930b4217d4341868f1936192c6474ab38e1617341f381b107f217d434184551243309c3258c1a87f316842ce83f890c70f9c7ea82fb0cd217344318059032a1bd442d486398ea3064430c03d082a3f4a42cc6eb0d361ec48ea4855808e218a424c03d082a3f8a353c41518491a6e385870719d5114e32d865517450fce22983f30d421c6c7e885af185217f42e985318e6230b21f9c3f308a7105c03c43f387e6104c30143f38b5e0f9c38d87190e2e05cc34d8c290e6230b42e9859907e63f2c30084f10dbd0fce38b8e85082624821f3c3ef21120fcc2d784530fae42c461683e70a6217fc32cc731185114c661183f1183d0f9e84483e71841114e1f78453139a112c2b284fc88971464288844d209e112a229c3f307de180c229911f0a621eb2229c5190a221964178844d0d42114a32cc3470a320cec288863f08a21a9c10543f387e6422461243f387ce42241f983ef0cb21f5a1f9cc2107e6)) (q (ReplayFast.packedGroup 6 0x447c0fb8ca9048e08640d78c23196e069c03d886b18ae338c63584cd08ba2b42324c16d0b460e7c02a87e51faa1d8c379885a875b00240278cdf00a2338430385750b4616bc22583e7002e12340e983ad05ce30f4219805512461fa432991a6875b00240278cdf00a233846548675002e12341a3833b04160d041d686af196e0e6c48740518012013c66f85af0e360d1c38c833b06821c5c0b985d10b32005c24680510d3a32a410583ad196e0e6c1c684e792320fce39c8914875b00242ba804f0a221c5c28b886b028631ac2668ce309661c7c4a740518e363f42004c575009e112c38d871902e6002402885af0ba23fb42cc8017091a0c34331834706761c5c34e820b075a10ac1d943ada0ce309a186c71b0e2e1a5432440518aea0144215842d061a339c8278c3e861b0fcc004857500a210b438d87190e2e1e9c186904f0b6a30d438a8c2f1fca113c22c86d0861b00241f9857500a210b43d385c508560c3433783e7195a309c3fb81bb0362116465d8c9b075a42ec03d802f0e1233c21f9c0090aea0144215842d061a19bc027844b07ce21846738c4105ce478c2dc8c5b19e2139c32b430d809e112c0268ce718821a6c7b182e680a300242ba804f08960f3c1f3871700a201341f98ce7061a169465580050d1632645ea8b9b035e106c65c807b18fd0c360268ce7061a08e406a430d861a32642d183e718b23d8c6fa82e70fe630fc7b7805487e70144027844b079e0f9c3468b9b083600f4410804f00a2112c346800910863d8c5de82e708b20fcc617484380a2002434dc7a70b4b1c6c1a383410cc603542ee824480a300242ba804f08960f9c33780510b4a413c4308c3f0d361e9c61747f78b8a0f9c62d809b189e17740dd8c1118a242ec03d86c118c2317c6248709213e0bea3d3c0050f4e069c60c47a78362069c60d4715986a06c461945a580a219bc2ba804f08960f9c35985a50d361c548f181a7181d1c5661783db18211a6e2d085c508b2195c3fa87f7101e210c24387430be9169638b8ce7187e010c0fb82e70e0a16e462c8ceb08b21c7c5e040518cde00242ba804f08960f3c1f3871b0e2e15cc02886b30cca0fcc6738c591932168c02a82390fca3f5442d84cf0cda176467682fb18fa16943d881a719d6106c38f8b9e8b4b0d041a282f5213230921f9c71b001219942ba857307ce39f42d287e51ede3f5442083f28ccb08cc247c5dd0cd90fce1f387190d36216c26783f31c4647521f9c5750b4217141f387b107e6069c2e68c2a87e71c3c62f40518aea19bc2b980330012013c22583e70b6a218402885a51956037c1f98c59000a32621f9c575009e112c1f385110e2e145c0d78c25197201ec42a83f319d613346368fd709661fa45e2880f0e7a123a2d2c5c50b423daa028c04f089621842da800900a21a6c2d281b10cca309234dcc990e1e1c5464f87b1192119961f381b1035e32e403d885519d61a6c636866519d916966558c8f183606cc3878ca300f632c22b9c05308b2036c3d3409b98b2313c0d88c4c80a31c6438b8f9d0e7224c2004c575009e112c1f3871b0e2e05cc004809b0cde0144677904f0b6a193c4308c43195e10b461485a519d217142d08e7d037606c47b78cbd193a210403d90bb0ae617d22d2c7190e2e0ecc31685f7173e1ce45ce43b392621ce44974051801230a42ba842b0b46185c04d8009009e112c1f385190a26144428b805119d21ab40d38fa30cae1fcc7b7805507b6310a028c66f07ce1c6c38c81730b5e1cdc22c805081370024027857508960f9c0268cef08560ecc674809b195e1a2c5cd84191851026e2d7804d19de10ac2d183e705ce310c01980550fd21de461485af05ce310c28c85130a22145c6ef81d3034e3e8c06d807d01350ece2ba8009009e112c0268cef08560f3c1f385e70d0a2ef45cd8459083601460d38c5c8013013c2ba844b08ae0ecc0048941009a339c33c8bbd009e112c2ba83cf0766115c00483e71282013467386791746106c2168c4107b60ed449d404d8e361c5c8a54009809e112c2ba83cf0766115c1f3871b0e32144438b851702e619bc2d2904f0b6a193c43081d300120134316891b1246106c2168c35037630dc42a807b099a014462284b3126501362ba8457209e013c22588610e361c5c2da864f03a600241f38589009a10b461a81bb036230dc6078c3310aa01ec01e85e100a231140c68c4708a70a5c8a0404d8aea115c827804f0896218438d87170b6a193c0e980090b420f3c1f38b970836114c7eb8f6f0099002661f8cab01be0022229c8610b6a413c01a80331862114c61a8855037630da026c4570b920f9c3f98fe9009a05022d2c04f089615d435483b388ae1c6c38c871702e616bc43185af08ae0f9c38d87190e2e175c42886491282326c64387f312763dbc1738c41006610b41d98fd7095a169436f8cf092770d1c1a08247127525062158673177924ee64d8cad0d02086456b485187ce1c5c2fb8ba70e722e922bac04f08961c6c38c871702e633142ba8cc70b5e214466486490d2a332c22b88590b32174c3988cce90a315d4663804f198a1c6c428866f0ce63f446654851809e33144d58ccb08ae26ac66585c907ce24ec42887f71fd201344a049ab8aea331c2d787190e3617447f689418282307a49dc575198e16bc0278cc50896) (ReplayFast.packedGroup 6 0x26e21586850b3a39f43f48f6f108e21042fa856d0b8e189460c81db00da219c60d40758e1247d2028c04f07ce181c339807b184a307c2ce85c1085601d460d809b181e39f43f287e91ede211c40788410c42425c0288c1101f23064118820081f3307c1ce816d03661d8c60e86c50f6230aa028c67300a1026e0278c1f08561944232844b068e0d0417391e30af616e46088c2b08b6026c7be806d1832093c7c3409b89c630b43848bbe80eb013c03d8c1f08560e7461285c10b3a19cc3288617074e119422583e7068e0d0438b83450a2e09440b887e30d5a2b346078bd500ea091c02191b100ce206c81d8e2d0f6203d46168c2b056e18643678b0c80f700f42bb407584a219441a3834104960804566821b0135014622d848a809f0024027805100ea061466940758b5e40b461084170bfe01cc66b405180a2013c03d80f9185201d460d82fb02dd01ee0048455184101d638d85db23dd014602785e700f601d41da91b1009e014403d8143076a19c42e0807500a216741f38c1d059221042fa87130e1a1a9c61542c9983e01442ce83e71ede015460782c905cd0ed603a85c100a219c42ce83e7076a21047b78c1b0f62307c61580551b76303c60981f71e450ed6028859d07ce17d43d8870f1855050e03a8009184101d600480f9082a01ce01e865107ce0d1c289834100e642bc03a8c9518aa093c02e821f158226440af80b713ed01ee027807b01f2050c60f42fb8bc601b42008f8c8287013c03d85c100a219c42ce83e70fc60bec607814318560ed47b788410bea05bc384865918590ed61f38dbb18262154164c40105910bee12885e7236105c610882190402306203dc00900a20f9c2ce8cc30fc630ec0d88c95076a3082028c00907ce05c46618cd50b6a192c65382fb19a6308401e818d052e0fac66b867b037606c465a8c95217601ec15b8cdb19b231a4384805087d730847c281d3209e30ec01982fb19a6192c65383e70d2e013421390830fd21de47b28c55000a0eb60d88c9485f7192c2da86a105f630821c6cfd119ad0bee65383e7068e0d0401e841720fe17fc64a8cd7048e08645634171a05a05c40c2c0f9184905c60b98171233a16d480c8403184d05c60b780f9124105be0d88c1901f3100c6ee404f801205cc2258cd1205a33740278cdf0b6a21848ce807d995206c464b404f80fa33140048cd1205a33742d083e7071a338c02780f9196e05bc67084d110823dbc02a8c3d03ee06ec654416f81f232dc0048cd1205a102466e40f9801233448168cdd071a338c027807d03a633142d08c0d07ce061464b907700da0b2c1758ce50d6a170c07c8ce110ce32a434385f5107e217c37b84cf05f60faa07cc5c30d6a16841ce86070ce21344420883f0e6a1ccc4228f6f0fda217c220862302de001c0b886f7085210c439080f9213906160048cd1071a338c03e8cc5075a06142bb8c22875b40b466e85c702da16841ce83a707ce1c6c28c87190a2614440b98fdb10aa16646728c6b0bb61ad46dd8f4319c10e360048cd1205a33740b985b9233a0e3203ec00919a2112c1f3807d187a027466f83ad07f2338a1d6ccc508661c7c1d64409837606cc6548c231f42325a1d6c717173e0bee2038c22813b1c6c38b915480fb0024668902d19ba33141f3904f0086402466f818b052e16e4671804f00fa0adc635868300a101f60048cd1205a3374225845280a316846dd876b1ede15bc2f5404f8e1247a4672400987ce013c22585750012014466e85c50b420eb4671809d19be01f417d8c3d008640240c58453056e31ac8f587e51ede3f544208409195206c43438c23192e17d485d8fde881317141f391e318ae10246708f630cde1732229ccb70376308c1ed8ca885f7013c22585750012014466e83ad19c6027403e8cdf0b4217141cf83e70e3601547b7884105f637c415b8cb7036606ec3898c97195213443328ce085f7168402a8f6f10823e7c2198ce30a221c5c28b8c6b099a12cc53e8925178a186c40f861d0d8a17d204ec3e7209e16d44308ca9037606c46118cb7192e00f485d88550bda33942298c6a80fb074c2ba804f0012014466e85a107ce337c03e8ce10c0e19c404e8c3d0866201c02a409d8012013c0288cdd008607dc65481b11846024c64b407d8012013c66f844b0aea014466e83ad19c616842e283e700fa30f40fb8ca9037606c43438c23196e325c85d85dd19ca1b043848c7b0bea406c17d407d8012013c66f81d30aea014466e85a107ce00cc21980550fd21de461181a718ae01f404e43ad8b420f9c38d85b9075a32a443082e719be30f421980550fd2211c1fc81d308823384332838d992e06cc1c643f98b72062c01e8c22875b06ec1c6cc2300f632da028c009009e112c2d7805110c232a41c687b1196e06bc6118c9708323dea1c6c04f00120f9c22585af00a20c3467088611952413c61e876d18ae1c6c1e787190a26145c0b98ce3075a175c2cc838d223a1fbc6728c7b09da1c1c4ac438d99520cec1a08cb707360e343888914875b00240278ce3089616bc028830d19c2218465486170aea0f9c1a383410a22145c64b8247043206bc65b886b18d613342598ac311ae1cc41fc40518b5e00242ba804f07ce1c6c1a387190682144428b817319be014467085c90c0e0eb42cc85d30bae339464b8649187a))) (q (q (ReplayFast.packedGroup 6 0x3d3c42c809d01f2338422e8c56813b069c1d38cd7013a33421f9c09122da357a0d3c40b0052059c0d3871d07e5069e2058029034e086e2b0821a834f069c48c43f3834e0fca220c1a709cd10fe0d481b71aa510c6003820488533af40d68ee28817102c20b42c986ae0b2220bc74b0e862452205c09b1c96156c00b440984ce05f46d6409b8e86026a201c5410abd0fe6003820687b7001c1a3833b04ee081a1d2c0b708c1031613b80c4861b0a2c75341b38f2e157a00bc53b06d20e9c00f8017074a39ac756830d029206cc35286a300e2106c83a41b3a3723ab4735863d02c20da429d830d029200a41ed82ad20ea0fbc1cd836b043614f426481b30e86225a0d9c5890b1e19b40d9851d07f2157c4148f45116e055487780b511a90fe633785970b1e16042c9846508ea11f439b86b087b73ab41b4853b061a05242c0859320bd07ee00381fa80eb18ec735402980ea0a5c014895f0b02005c735863d1192063c38183db12150e361b38e2a8053223c014890b04de01d4188896d069e0e341b8838f0fbe1e3c09d4135a2a2044c09a43eb838a0f9e05f8e928053160400b8075052e00a4464818f07b7223c00f801700e205f418a82671a7a0eae1cc8d3a805301d414b895f0b02005c0c68028841b04443c1402984fa0a5c0b088af111e0d6c00f801700e200a429a83ab027e08140e38fcd041a23621dac0b51a250eae1d283ab076a1332014c29712da0e342c08029002e164c4a486e7020e1b3c69543b58b02164c37086e50a660ece31e8ea0876318f486c43ad8a9e04f4251850b22a10e3644780f70b02164c1d283ab12ce01d401680fb129214d426686e106d205241c6874512150e36047830d802e00948dc916501590bee1b4814885930c8440542c3816a469210dc7170a763d3a10cc28b06420dfc1794151815e05420eec78501c506ce454892711ae34cc46241a78e7e1d144bc4185830a117422b8e02830b3b5c22c8e0482e309dc7b6416f9de639ec0ee8dc6818b0e04639409b8e7a25e203ec5370e5501ee13c850e80eb223c01688e880e70b8c85940558af616143264051910e05a2025c52d21a1002679e8007800e031c19d83450096002420591ae80130154004805119b901560258007018e0cec1a2840d205e4782028c00900aa014467140558012001c80b8c2280a3179c0258007018e16ec19d83450d860b0c2638cf31fba15e48d8404b8012001c06382b900a2338c02591cd00e6178467287090b3e1ad438d83a50e3216ec7f28ce10b7e0a5c1f386770bea210442b86d3095a3f746114051800e1c6c1d287190b7601cc7f291cd0bc22124028404b800e473403985d700120bc402a804b19b901ce0048007239a0bc402a804b00e633742e8840d0fae212c30140738012001c1788055009601f202ac007018e0d0406282f08013001c0048033881e01e2004c00700aa00242dd8173184e308483d902d00650156004800700aa41ec61340558e36001c1d287190b7601547f280732399015600391cd0b76015460d843f0d0230942e88c2880ab001c8e683e71f120d1c1a08c1b183230942e882471852115c10c8ac10bee2b5a019cc1b184a467404d400980aa00cc0048c251836026c0048007239a16ec1d2871b0e323f94039c5e100a314c461440098012185c02a803308ca069c0284009800e0bc430b834706760154105803308ca144c1a080090d5a01cc0d3824b01f22b5c4e8825d189e02d48a38a3680e701ec66b8007081e37740394033800e01548e685bf07ce179c81685d10bae00cc03a8143882201e207cc45908ae317203acc21183630a460c860708ae08648228c8680ab001c06391c508ca15e48818cf2809f272c23a8bbe809b1d144d940338d1619cc65585d1195d0026342867319d1001e0278465089600241f3871b0e3205cc00385af205a330c6108033009a3354215805519ae1cdc0d3809c80ab1c6c38c85d10b321c5c1d9404d801240b466185af009e1194225871b0e321c5c0b9904f061a30ec66b842d076616642e9873119b500ce0048007205a00cc653804f08ca112c337868b009a3352019c007001240b46108ddf03a6330c2d7804f08ca112c1f3871b02e621841738cd51876168c21580550fd2211c019866f0ce60e32019c71b0e32415466b85d10d3a24ac2cc40078012001c6108cd3007a01d461d8071001200cc66a805f192a47240a1407580ea03e20a1c04f0012330c1f38e7d1ede06cc4208cb5212e1ec43878cd881f300246698ca70ad60eb204ec45b18a9014635985a48067002466185a1009e119422583e7209e2184026809d1876329c33781d3006610b473e87e91ede1de44208f6518aa0eb40028cd70b8217d40dd8cb50f6242ec6cf4007809e11942258173000e014403d8c270b6a21848ce8f88813706c460c4075809e119422583da80a3001c1d3804f08ca112c38d83470e320d040b98ce7198e413c2da8861187e46742cc8cab085a32642ed80df19d2091c10c8992800f01ec02883a7009e0f9c38d871902e630946148c1f0b3a1a142ed839d085616642dc8c2b00ea026c60780f9212e210441f8f6f10be39bc6dd83b1000e304c3638571028630640d88c1b03ee402415b81b31839050e2ed907700da0b2c7be84cf09c61bdc61640f9984a171c2e18c19185a01b4433903b2361) (ReplayFast.packedGroup 6 0x1b9c37b47138e961d1c48646f785f609fc13090b70d3511061c984408dcf0d741b546a78a8a34ca1b5c3931eb50bee00a801d00e214ec17d81170d4e05d40b9836b1a9634ec0d586e68d4f09bc13388c286d7045c130914f0d35098600e852d0d360da439b87131c6e1a9c0a48e6b02c60dac1c28261225a1cd483480d90d421bda39ac38b04fd0dae3898e3702c61cdc1b5869a8dcf0074834873486d70dac373874511fe22cc4658e3d22fd1c4e38987368ec707fc735473786d21a6c2968175003a05cc735873702ce1d8c71b86a70d46052413f838520d20ca4603476382ce1d8a39bc16706d23ab439b86a70ec724343a089108e6f0da4296801502ee00740b9814902ce081448888c300e20c7c133905b1ab11cd61948d588e670e2413f4721870a0bf238ac17702e60d7410281168da31c5c36847138e8a1d244b7470b8c4602d43c347099a9e06b46c54703a1ce20b237fc17902e60d7c15f46e7863a0c2447f46dd8e8a1cfc4bb46838a8a3f1a2b6c75b1121100e29b90f6860f1cf448b42d186c246ea160c4750805064e29d82fa822f1654381837f0b161bfc08b8381070600740138127032615b40ba817305821bbc0888e4703523932160c8cb04a623720c9c17505821bbc45988dd0326044472442c182ea3b2c72a81930222227a08bc1170e060dfc460837f07022344129833502f205cc18382d107220b02183c37f0b2a162c37f81731d0623fc0b98739060e1d04385873112023aa447e8e7f0d2a3a02168c37f11fe16542c586ff070223441298175002a1ce4183874112023aa447e86dd0c7623d486688f305a23b2c75f86ed075e23dc27988f085a30dfc1c088d104a60cd400e817902e606ac1c882bf20d235620eac73d11f1045e3818383022e0e0444f889d11420dfc451817502e6094c0c9817d1cd1045e08b870307020b440ea88bc85a3009c381837f003a0e0c0938381004603341b5858b0b2a1bfc16888c111fe23844408257016a0c641c88e0685a305d437380b505a2095c34188be85a337fc70982d11bc91b9e09e889310fe21ec3778a9883ab0dfc1c088d1119e04f41c1801d004e049c08881d50f3240d20eac37f07022344182828906a20dac3e3833303aa0e447274683a2f2232a183c8ff0e8623e2098c6c31d59045e3618117009604c44658743118d04c608b870306fe0e041c1836b026223b445988ff11ba04f414491730f32043c44941318d86012c19a87430d86239436690df1289045e381838106fe0e0c1b586830e12045c4bb88ef1172240446f8289027a45cc3e78743060e1b9c277895a822f0dfc1c083830e721c4c09e87150e1216542c586ff06d605d400e802711da237414491730f321cf437384ef0262255408b86f52226393410b8e548e2b23fc36588e08e2722cc36588a08e07059c381873d0e72258a381c70302ce1c5c4bb874312d11c26384897711de1b344a647098e12238c36488ec8e2306c46a2470d9d1a3b940eb8dd08e131b2c367894a8e070d6c7ad46f782ea05cc89a46f3802a007403846f182ee05e41ac83488dcf258c47286cb12d11b461c1835d1eb51ad639f86b48d5b1ab448b46c78fb63d14877893c8d8b224405a88da85af1bd416b46b58e9225d2356c73b12191a9e00a80231c6e43cc05643b184f20ec234dc71706d23d6a341c8cb117e1b2c4664671866a0bca090c381024119961c281c704960d941a482910526105c04f80a50055036667f80d923563462331c48508ea2a1232ec9e30dde26b2099cd351a4e04cc6b7465984961664122464b805a270a064c24b1f7e0322183c117060e1bc41ba87c28a8f0a2c72244638a8e11c41e884628c932d3c3128745166118963128167169118b682b83268c4b1d0c5a746238a8a341220bc1c7048a3d6420b82048c3b0d8c395461b8226465a30cc5d30d7e123a2ffc08f111507f60fe835d050917be1fa84871fc23a7a2f6c5d91ee2182400545eb8c12176c24745e78a8a376c2af45cd808a3ad41e685b70e5d020e30580830751005e00b90f88b8f005c89745c3802e2c522e0c0172279046600b81188193005c06445a1802e19722cec017226d166600b8f9c85b7005c16d4597802e18b22c9c01721a9046e00b811a8b1f005c75d4589802e3cca2c0c0171d7103fe00b80fe8af3005c7f74577802e3f0a005c0170015123e00b85988057005c015429f898e411a14ec4c710b90a6e38d848e8533001c14c8c83191a0a74631429985320a6c14f8c668aeb001c0db8c168ae31c6438b85b723b915b644f8253113915ae0d48c188a7b14f432d865315c514f6569865517bd14c638c85d30df9144e28985170fde196427645118af61bf2220c7170691078e0be81e2882f005c2da8f9c8437004c80740298e861d2c5b54017843600a400b84168437086c220450f8aae3c9a285c4c91d59110600b844089cf17bc79d44d184e6039a00fc37f003d13361908fa487f30e0413b8f66813720d42af401f864220c200bc09b003e005c1fc802889470df4860448b86fa114e05b844b84ce4312214c8690817102c0da81b703523b3a205c429035646b204dc01f013600a21fcc7430e8e25ca1d3c1b50121069e11d807281f306b460c409d868e0fe200fc5630ac2007a012c3f51af5007e00f87171e9d007e2b281a702ca007c0128561019e)) (q (ReplayFast.packedGroup 6 0xda41cf832d0ad2064a050c0a1014e008a098c1310e7a04c422f815502c215243a183a123721d1c4b843a187421d0c49643a1827a150c1d183a10a3e1d843a188290abe11f444a415588be04c40b088bb06fa055222fc4d502610e7e024886f1c861e0a1cec0831cd5055625c889a82630e7c22f89510262117c44683150d7904c622f84d7115a05544a384b50261055622f84d7115a117c446837d09e224dc48e847102a904c62a8813d08be0e7425b896b0262205c3ca813a896f0e8c1d085250eca0e741d18525096d15a675a878289af117c2b4845f0e8a259225cc93f08ea19921cfc4b9073e135408985cc873f12e41cf84d70b9b05842a4c7431169135e25c84d58e961d0c489439f873e0e8c29f84d7103a1e8481a44b988be25942a4845f07460e7c376874509aa242440e81610f42128c4564131826212e2170c3690a7617340c9804905c20f342d98782896b03ec25a46bd805a239a2b4c161121112d6473845f005a223222fc1670ad212d4481845f110a11c4482445f8ad224142b4845f0ad21af444246c78842009a35ec37d02a915a63a28163096a15a2335c0450cd515a648f8895127211c445a856912711a6e3f883c72375199645d8155127d15a61b781548a97003c2b44155816e055225ac4b50cca1d142a5466582c622d22a5c167096a117e0b188a482ab0e7c1d0854f08be055227fc06120cd12d627a84f309fe204c25a854b0cca20743d084a2896b0e741d1894312ae1a6c4ae86c90a4a12d234dc6bd0a4624a41b48167120e43cc3ad895289ff13cc40c869b09fe19944ab81670e8a241a34dc4f509e61a6c2a7854b12691a6e40c813d07460e84332894312ae1a6c4ae87650d7b0e741d1813109691a6e1ce83a307421b2440a87d48ccb0e8c1cf811309ad192e18a813a89770d5c7f344b98972140425d460b8c1602e405a8a368c172b5c05b89fa8b8704fc8c481068447088c3a582230e7a170a2ffcf830df917b60f782b08bd700b44f240e982721e4407445c38e862e522e0c28b1b720b1a2cfc1c7066e0a4410387970086008a2cbc62f004d07760ee879c8b2b0c141848b048b27019c41945918a5a1cba078c0f1163a2fc43678c088b1f18fc0b8458b838a095c3f3435584ae071488090e106a916263258b088b07071c1274581867a3d722bbc7470e762ec22b6c5b10c16009a247c59f0da5005600a85ea87d700542f643b1802a199200bc015002d0dae00a86bc860300542e14261802a17020eac0150e25046600a811882f3005437f4177802a165a0bac0150b25046e00a811a82e700542c74127802a162208bc0150b0103fe00a80fe805700542bb400b802a002a013c015091d008e00a802a803b3f3c3954015802a009c0bc8117004e008c4484015804e008c441802700461c5c00a801d02ee09841bf839120ce0c0418588808243196c1f54117802a009c093811700461f32013c69b02ee007483380150d3616442c585830b2a009c0b081210db5009e0ea817302ea42a434d8015022e03140b0802683ab1a6c0b3836b002a1a6c0bb801d20ce0c0408b835907360dfc18581d512010dae00a869b0de6306c1c88260860f06bc0da8d38804f009c4448879017e21f20bbc01502ee05cc8388116851b1a8c735420d86c61b9200ac20d051a0ec413d801506d5083614683b104f2005413d8917119a22641b88307041a22e418d86c721950ec62b685ff002a059c1d8428d851a1b7439a81670bfd1cd6146856d802a15b2146c28d04fa1b7600a869b8dba0dac48b428d8b22162c2c181750b2a0a3413f839907260e5c0b08f5b0db6009c6268735035631422b6c73d0e8e25d21b5c6dd0e722442146c01511320a3439f8882851b005444c873d02ce222a106c16312d105e6011820c802b0da40bc852d051a05d400a801d02e60dac7b886a3088301c4603436b86d20dac2b6417986d20dac38b817902d20a0c1c48f5a86d71c5c1b5417986d205dc0bc844106d21c5c7ad81690712459413f428d87321a6c2b6828d1c6e0ca41c2827e851b1a6c1cc828c8f9b220c3a288928adb008c449856d11050c1e3a5830686030c046ac47c38d62182435945c78302171a222c2b908891ec61488ea48f4f16ec42a479784f23d623c1c3690e5104b62d585a90e4d004e009800f02591de617482dd01e91db61fb8bdc85df0cf4177461982f2186232bc359216913361bf84cc8b4f0fd432b416b8b4e05aa2cec33f0b39020e21e8082813b0cec04e476b8c6643fa39bc007182d1cd60038c4a8e2b00e48ca47138e2e1f32385c385104d1bfe2f08d2c8def07e487646f186ea45e21aac35521c91b9e1bd917a883b0dec20e46d1a39a36aa158c007056116761a3859c8d8b0da43d5864701560a8c64090e88d6b071c87e46ad84ae1c2a093c367024d189638b915a87631ad4356430182ea05cc17dcd3d03523532130c6f1022d08363ad889282bb0c041449192824f18f48b140cd86ce0ec2013c027017202dc44f402791a602d445340238e2e008c1b38f5b00460d9c130817302ba1b441c8839307020dfc6fd8715019a023c09f86ff0e8e009c00e81270c4a22c4362820d11d50576011826122ca1b9a011c01500460bec34d815d015a051413090f30dcf1c4c047415d8726045a066c01d0046057406646c58d8a22c217dc71705f6) (ReplayFast.packedGroup 6 0x3b5244ecf11035a3b322f8c2730be23bd244dc277038e0d64718817091330504102467b9dee1a1c795867b1e611a1e33a86871e59225e05b8ada912b1cf455647c38d621f0c33641b38a8a06cc31145758aea3092388d135087e1c4469c48938e7a2b7a448c87f01b20fcc3d68e2f0d65223e0d78d509117357c68c888b1b29223609f8132911719fc30548898e8e182a443cd5f1aa206c46c84885840a220442a4883a316419a440c20b0b6a081243fc0a51bf2036243ec85f22ca21e243dc0b9016a28e243cc55b044521c655f874f157921be39e8b0690c31d2c430485f8e96217a405c0fb1016157a430c73d0e8e2e4a42fc7430e8e2e4242bcb2b164e0ebc59244a790ae129c50d4857816e02e44fa450d8a1a43c229bc4b513a5005e29b8016894f02d455b436786ce1434253872b0c863dc22bcc9a310ae276223dc5790146008a239c47b08e611a44e4447b93a211ec4e3480980de20240d0857b07991656430859510be2cca3fbc7f7147d21862ca886090d3049408e802290c72b6c05b89fe90c30c741898af890bf0c6457a485d90ba2c145ca86cf16fd21768028b070d922bfa42dc365069245640e3866c90b311a44e9485793d61b3c4d3485192fa260c3a889848b2b0c3c2ca484b85160bf2319c6450c66009a2bcc5790045212603c806e908f1ad406946f98df61be47f64845881a104c05d480980de202420d4843890a11d423e8bbc907f36443b68d7c8af315e40454481890211d423e8b96906740646de8f66807700ec0c947e7804212a443846c58d6a1b12372c09f0fcd190e32186e4904f0a44312481f838e09e4102481d88ea11f45b1481788ea11f45df481380e606640bb83da8fef1b3c3648a048dff1cf43a38a528d7b1cf43a189ea888b1cf43a18a5485871cf43a389e8849b1d2c39e89c083230644064881308a614ec1d98167096e0b0c3a1824c876b01cc3e78175048d0b0e1338a94849b099c54841918192204c229853b1d423ab41d991b902ce0d7425b8191058609ec156824d088a04bc37f86bc85870644064881308a614ec75083b32372059c3fb84b7049a3fcc827812f05861bfc52183b515c10b0e8dc86290732410c37f8a4305862b8237fd1b90dfd09360c880c908a6204c756853b076646e40b384b70326093440f881d0dfe205a40fc24d23720e6440e86ff162e2a445e3831502fa025c6d7481d8dfe00b20c8c0c908a63ab429d81670fee20740c846bd805a2c5c35e8a90903b3a8438b8f010106459a40dc17f09ed0646064881308a614ec75683b32372059c1ae84b7032609340c8827b055a0aec40d8743102f2c5c5488817178d206e58c8a951792205e0be80971b5906460648453102614ec1d991b902ce1fdc25b88170e86064240cc01b001e041a40bca4315c2154433248158c4602d48eb481388a6059c25b808f0e861d1c5ff480b9f6e192a3fbc16108a51d860ba86ae88a7032422980750ec11fb63c7864a8ec303243f684531c6e12dc3b081630fee09ac40547f78fee202c40987450f222f22409c74517c11c860cc872090171d1454a47f78e8a291a3f8c27f0d611e4604b87868ec303243f684531c6e12dc5b28a6f012e2dc40b18a1f0ec21e1a229c80b096e03243fb84530fe229141b787911e8a1f6c5ff831d21964484549480b8e92114e3fb87ed019212dc5c281632242287c537855106fa2dc423b84528fef1fdc405874517fd202e3a487f6900f1e1486b47f7896e2e145b287f1143e2dc40dec0b70a9e476c32981bc8fe3058c3f6c7ed17061d145fd47ed8e961d0c5c341eb852207aa3f3c0a500451f8e18a81388fbf190c31880268ecf4434596476184de099c53746e79bfa2d122a4c1e903ea0d220c8cae5152a291c3538bc8819312dc2a487670192059c1378b88819312dc3b387e301921f7c5c4819118020dc43b08a4917c643bc7a287db0d6a438c54b41918ece1f7c3a48b8881931d9c0648745180503263b38ae70fc6152425b8b890192292405a810f0f3a1e143df87e7092a2f8c090879f22fa3aac3738a970dd62eac0e1819106b218fc13e86b30416081c60185f90152063437784cd168d1f9e3b38b890192292457384b7021e1e743c280b50fc615246008be301a603548be8ffb09222eaa3f1c767096e1f7c5c4826f0ece12dc3ef8b8917961d84524836f17c6154423691228f0f11b405b87868fbf059c2a447d580f2301a3e7c7191f511e465ef90ef14891d9e39f8790826304c43b347cd8a9e19923dbc1c504ae0792064c1650a9101ee1c4863f06be071c13c90db00f6184404e80a902ea453406447918a92059c3c847a183ba3f023c3c7871f811e5612b81208f231ce45c3478380f235f23b2c54f08da19923b0c1630a911cd631f80ab07751ad613c86b485430c54150472f815645a2389c08d22051bfe23a847d17711bce13391be8dbb184437e46db8e862f22369c2670d7b05f469d46a588ea199605a83790b9b097486245698222179a2a4c52517fa1ce45fd45258e861cf460144d78d4a39aa26ac1770b3d0cce29d83b284271e643cd83330fa2084a25cc1270d6512de25b89b90e8a277a25bc16713ba1d0c4ef44b58a86117e234841f104602fc32d8e2487471edc7e343a186560be2180c35d06010e7e2fc86b28237155c08d815e865b174c8e085fc82ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c0d18557003e0d9a2f8c2011d3a442c0cf84fd001e01a4404458f80f63e0c0d045778e861d1c4f3451383ba0242239c07b10fa11cc0df81610a2515d6021819288e721f403d855b073206fc8908575093a11cc44f900d113915d60fc8e6a8a27068415180ab0f550e967fb84ec837f01ec16141a1837e06843a389d1096a27220dfc747130106863a3899a82371f5c867820681c747042fd407b90fa046c0d080e3037e211c31f83db0b1e028c1c08277038e0d6403d80cb0692167c88d40e38c4621f408d83590702195c0d081c70a260e94193881310fa046c32b81a106b209dc1c08623038e144c2ad83a5066615d405783f90cc205d40bb888116f602343598465093213c44c384450a8a038c2af43a58cae0e0413b81c706b2436c1d2909102ea3b9c40f45758cae1dbc330838104ee071c1ac8513116e05dc19383db220d144e3e78611064d068643e811b0cae09dc0e383590342128615180ab110910460e38199114201ca0dfc657070209dc1ac876f018a177445081c70e1618b415141a190fa046c1c08277038e0d642ad849d082212843118769034206fc44d8ee71fe23d8c0338fd9118906fe08d81c710fa09dc1c0855b093a0d6432b84110c4606841d29091040a144c77341a190fa046c13b855b093a210c1ac8381082212843118769038e068444d8ee7000a1c0a0d0c87d023609dc1c08657037e0682289c00d1ec63f244624411838e462c20844a190fa046c1c08657018a1dbc2ee86c1239e210c2ad849d04ee0d640e382630dfe34646118d5f1a6a02dc385827302222cf2240c57518350686421855b09420682208c1c711062262131c7171cd614ec13141a18c0615dc3a185f10e49046e08d820b10f9046e24081a102361c1c289863f09261acc20880ab0175144e0d08481224221f41ac87b1114a144c12e85570706057c1cd810905fe1d0c46681390172468a383c1a102361204890870709260efa383c7b104ba344c05c867f8e86233208dc0790235144e3d886ff114a09746aa411b90fa0684240811b0c7e02741ac90fd05461cbc1a1833f073621ac42a86ab0af6216a08dc4810342448443e855b0f620974452849f1c1a22bc06c80b5072202a4051811b0dfd12060d0912110fa09f445286231175104e5a8874f169d0efe05580d883e70efc20d41ed97d6196c57741cb8e8e29420d0c1ed10fa072c31181a10592144c40b833311a506860d08455039607b4311851309021ac420c81a190fa072c31181ed0a260ccc222867f01a612041ac81a108ca07cc1bf839b0e0e104c8554707888a151446190a109e206cc37188931a42202c6918707115119fe05a80b70e862b620f9c465066623420d0c87d01a607b40e583590d621abc43f80d90bee38bc0f98177118e0c9c0d08817113d144e069855b093a210c4448e211c1a19fc12e874315dd12062ad862303da21f40e5835900f2126424080d301b221ec35886af03e622bc44883270402144c039487b8902222a40ac73d15e51f7e0bb809c8f63230445e47778e86233a392c73d18151c0e3018886855f21ec56c80b713f907b643e827d10860d641c9862311761c5c735853b1d5a07fc0f685b10c62052400e8725055e4172311c16110f90d9e1b384ec84c700743ef41cb90fa072c105c16101a507768db88c8839707742e88777117e21f41ac80d509c219b42be81cb040e082c30087ad074a21f419e835907220ccc09f84f104c50e9604e8359220e0e6a0eec62300f2105445f83a501aa188c43e835906fe0e6c4ed807905fe0ccc2708f8305921acc3e186390bb21b843c48703011a13c40ee847508fa20520eec987088a15140ee889310163b6455586c915591c0e222820506860bf440b854511860424381855e8c470e9406a887d0ab60d6445f833306fe0e6c2708f830c46119424c8697013a235c3d888ad07be01bc2ee82dd10b5235e04e820b118611141a1885b0bba176417e810911ab0df42f346238d66036431c8599002a1ec4456806e874b194406a83a500f221f40b0833309e2261c3118444874b138443e88bf01aa19441ac81610666235446b86b30c7200540f984451186231424083a491af119422288c30749188e40b83a58a8a157c0d988291e8a200c7e38623074a2ac246ac0d908ca234e22288d1918615140d9855f10523d147e391db1561233e39e8bd6919b1cf45f748cb9bda383c0d68dfe91933b0c0d68ef4918f0dfc3e748c5883613c486146238a8a188a461c5210a3e1d0c5eb46238c463f1c55746f98df20bf245dc8bb0dfd077631180b503b923063a7875915e122fe43e827d01a922e645c874f0eb22fda45dc5451176199445ecaf30ea62bba45dc5450eb21d3c3328af091732fe43a98bf489ab065c26a8348916f0e0413b83590ede031420b81970f610ec613b80c5032e0ec226ac2930332135245ac6cd148122ce139825d15dd22c628f851d1785205656488151459205e3a188168f57191c3d58c81041118162bf8604902b097440a48af9ade223c41a8d910bae18042d78091036a357a41ac1bb1abd038e41a80e2915b04943d8c6e5027e047608e87b091532aac0d98a04912f02d444b48a79686082a447cd6f111e357a2bbc55b0aee1cf45da48a588ea1214451c73d17d9228638c86330139227e8de8090913b024444e81b90356) (ReplayFast.packedGroup 6 0x20740b0836d005201d4437439f89260e7a281c257038a150405c847520061dd43e085030ffe0b020dfc65b037d1d9e0a88766903b058410ac87906c6085237ac6ed0dea26ba10ac21500511d5e1b1912121e61ec20e4c75715e5022e0e4808a842b43cc42f421380ea00a20a7c13d0222084c0a78217042a3a1a355ce911bd61aaa363c89f0d12351a1e0c0bb1f4e0f043634817866e408240ac17d13dd204e0358128900f27bc0be8a028fc71764013461b86fa1bb430d47778576064a3b7c09b1f1919c619b867080ab015481f44cd86420a2c88a85fd1a3e174c266475fa3823f623a7c349047a0bf200bc641002d1c0e83582fc8db70da404a46c1821a1314393464d8ba2038a31ac1731ee1167e3b78ee70b3d179e14582c68b3f1da444d458b86561e041944525838e0e14413409b8bb64064124404f822a044c5054029813600a431a804f013600ac36d87430b16167c0bf85e7161d013e04d804f00530584014404f8c9a1d0c04d859f009e1492326c02b032118d604d87768bcf044c251879b0f1e1f8a2cfc7431465163e189834b071d026e3a5809b10be058428f45438e862c8228fc09b0056064428f85430e863cfa2a1c1cb0a4b044c46a447d8e8e228a234c2610291117e5a0874f167d0ac608a81131411063e17a82910251026e234809b056205842a1845f1cd6185c28f855b205611f404b855f10561fec76d818e856311a4015809b1cd6185c0c885430a3e149423e855f10523d1425182b10b1d14963a1851f0c9a044c1be88590bcd026e3d585430a3e1af423e809a834709e41c38365038e068a234c46922ca156c0b0822288d345940158543088a1494234867e8a6f1d0c59144698a3e11a42af88291e8a1f2c35e422786be089a136c26d14e910d608a811312f510c60e68780849b0d7c0e38431230d068e0d187cf0c7205dc0ba918e834709e40e3838706ca1e5c04e809f03460d2412280cb0b3d054688686ed1665033634c8e6a80f71bb4509402b819a00a401580cd0e861d1c5e9402b805603343a1804e8057058421a8743019a1cf45eb835d055a272c2a1801f0a6e09ec5198ead1cd60df4314807b0b161d7c0158661049202bc225407b8e860334519837d00f615a459c407b8e86033439e8bd7086a39ac31a862914660df41ae82ad1396150c00f853704f60b24587807b02fa0244405844b0d2e2f0c057875f049103360a8824d0e960332126c6c1049a054438190288d83054400f845e849b05442a1851f0abe093400f86c10e0f1d2c39e8a7682a305840a846c1900e20ba0f1c26703c505460a8801f088a163c383864d8e86260a2c7c74313e505462ad815102d1117e3a5874314e9054622f843502a2007c326847d0a3e1d0c1be87470b1d19363d8870b0e2e39ac75686170b6219340e784bb08fa1d0c3a386c116411ec63a18747153d117e0a884350f621c1c22f42b1812e11f4158445f88fa007c28f874306fa117c73586290c6a3ab41ae82ad0e2e09ec1c0847d0a8a007c28f8321076a29841a181cd10162a34015875f0cc21bec404c2fd1ea209223d8c151003e1eac23e85450a3e026e04d90d68f571cf43a18aa282a3156c0b48577086a0544234874313a5054628f801f0d7a39ac75686c30f561d0c1be81510ad226ba0a8c6290c6a0d74156838104f61c5c2a282c9076a269c1a1835102fa157c17f882910563d143e38151054e03ec4ec47ab8e8626323c0c3851fcd054613d838106021d7c33086fb05fa092408481508ebf05fc1808199064d18c633086308e4b001c0d146e9862a1ba20e5c74303951c2e3a1873d0e8e302a21ac4350e161d0c567470b886a1a1c3a1801f133a2974383c47d0e07025c735861705630ac486b46c1812e099c86b915303c51a9e3a1874715dd1a1e3a188148b171d0c45845378e862a0222fc56914c910d600f845f0e8610d44e58a810b161d0c29b458b82c228ca29bc25702422efa22fc43502c2117c00f87430e8e15dc54f86a714a1117e21a81610e861cf422f8434896b0dec4d4445f88be0ccc29b84b513e6162c51c44b58d4e12d454345378a6e260a22fc54317de117c52a46138c260ea2318c5f70d61184e309834889430d94250462da152344a311c68b0d0d12ee1bf84ba8be321847de44b1803e06421ffc3ff0961178613b887483ab0da40ea44358e9610d4066c81d0199045e1b181170e55163e2b48b4e8aeb1cf45b0450f8eba1d7c577436786ce2af221ac74b0869141e39e8b7889ab1cf45c044358052063c21a84738e862af221ac5410a3e157c4148803060640721b6c74716050d9e3ac8aba8563147c3c087850ff620bc21a85070abd0a564e88655132906fe32a8b74831f1d0c5bb40cd936611a44da407b831e011c2ba403b807200ea00fc87d003e09dc1ac81c700f606fc06682c922561af2066c01f037e21f413b835907020e6c0e3807b052a0ac4066429590fa007c13b835907024462066c0cd0d7906fe03d85768347071c26a41a1852a0db200fc87d003e01ec19986bc833f267405f89d2803f21f41ac8473040206fc890801f094a14cc7b8872b0c6200ac2f0819f0b1e034c7cd908c833f11cc00f81bf10fa0d642998f710c621cac01585e100f644842ad8201033e13c40d080690a1d007e03d81bf2242156c24e8473040221f42f8858f0342)) (q (ReplayFast.packedGroup 6 0x1332341c06b00ba106a33fc41b09ea33ca332c7450e7e2eda290c73916bd147e29087390a3d192e31c82808c4305d42ce824a8c0f1c6438d80268bd7097c12d89bc8b8f034c689459f8b5e17f22bbc2510e1a07640ed8dae8443007c110451d8a3a28043648a068a3b1b2c45a426d8a3a09b45c8455f89260ea22aec01f12c229c22adc01f100d151600f91848a87007c5388267137515066b780dd1a2914fe34a88a68a6f007c4cc897f0f3e273a29ac7f714a9066e37086390335148e29d808f803e023a287c73f0a1d1486290873f0e762e42290cc0b0e922e5228fc7410e8a2e4a28ec27504d62a7a23ad10121c243ea1c6c53b1d5a39ac75b808308e9023e1c6808e8a1f1d145914507803e17aa281c01f21e900b600f802c8963007c4dd802d160111d635c81728063007c0184463803e1ce44f1444b8a463992222c01f011e2662160c01f011d084e00f9190837f06fc109424d838e0d7c12685c7040909de05586c50c8e05c20fdc34b04ee3b9c0cb81990022207c44081fa8503071c1c287cf02ea09de13c81c7070a1f3c1a581990e4a05dc10342139576194c55b4029930a00a44ff41cb912e181a0e4c4a70a3d06ce0e382770b3d00ae4318029817202d451d401f8ab6007c2af82130055007e00f81b30052150a0d9c5410057007c29b80298056217c01581b3005600a42bb874706fa0a04015870b22421ec42a28577089602dc82841b382c2072a015c213036600ac28e86bd01f6192c3c7882d058106ce43c81b303921ad401441c983661af413d853506b60e041cd8161088a19fc05b87ab06b60a5c331817d04ce37b43b983aa8367143c28181b322ca07220d9c5030eea140c258853f0a1e188423181b30a0e11d429044638a06143c01484b10c420a8c39a80f70a0e157405c865b08c61fb440245038a1e140c10981c88a07143c28182130e0d140e10986210a1e140c283450f8052143c0b08621237211142a286a50cfd198e8048df10291188601480750d79181e353899e8be30174094434b84f23d9a188c34b0622434a28fc98f0a3e25f2153c35102fa0c5415345e1866e46ca2d1c74514a913363a28b02876f0e141db435786ae13322b4c5330d810546267815084c70d94131439f8c6e0e7a2a4c0070a91157e42f91c286cf0d7415640a386ce2a9a045c0a3011506861a181a0876b0e141da45218a3a202a00ec7190039135618b817d04ce39d2239c24b0332167214ac2950cb6194c4cd41178a7639ac314811681d309bc074445f9eee44ca221c063210d099678484d31e3105e60bc81cd0db908967a986a8842b20d46c840e984ca263200fc21501d20a5c00f80290bc209dc29040e981d200a20d9c74b09a903a640e855b02d2110c0749171052e007c13d82c9044a06ca221c0e922e22074222436d870a065c42542c38332212a112c111044a1a0a074c029103a072c0748577058602dc1b6854504a2104e1be90c485871d1c82840e9903a0a5c00f855b01d21bfc2f8835707020e6c16482ff058604447a6868281d303a42ad817f09f90b0e20987590ea62d4a074c81d052e007c2ad816906ae0e041cd82c905fe110c0bf84f122060b0c55080c9011a2294239826701d1110e2ad881d02d2157c0f38297003e208440e82c9233e0d5c1c0839b0886168c37f82c3114a15a47288e0d022202dc22f45a3852e007c0f38093104209241ab838107360b24221872d1f0a00342bb836d0a25157e1ab8297003e0e041cd82c9088620742ad85a30abe13da2d1c2c3114a15a46af455f83ce14e414b801f07020d5c1cd872d1d5a005c3178e9b0aee0aec08b819307ba112420d8d1f06da0fca221c81d08ca110c37f82c3117215142b4851d0abe20a44178f450f0a1a0c20988fb08bd110e3968ead08861dda00bc57b0afa005a2b4c27304ce192454589f10cc60dd42b44575908a180a2aec74b0ae910de21b843d0d51141e3a5850688fb33cc23e4521838e1282242c03d1bc511f602482c68773124c3188127073e1d821b6c485050311d482841378b46181c1dc862080df402c037401f803e1a1c1ab836706da11f41bc811321821e6c3c7852105160c84164828100521c2c13e81e7026d0a062a0802922420a041644521803e0d9c1b6868708fa0de4860879b0f1e044c29090810365148600f84cf0ab6206a23ec029088a46e40e54473822a284c3ac8648803f064400f875c83671d0c39e8b5280571cf43a18bf8803f1a1c1b381b306ce00ac8dc84730d7a00ac8dc801f08fa15743d587130d5911ce015801f08e646e435e4473805646e423e85210a3a11cc2818a8e88fb15146828f45105246e4160c2c10cfd06ce00f81b305862a843ca847c836700ac3ab8577016a095c1bc85451a0a1e743df90030366157433241b38a8a34147a2882903660b0433e90508a070dec32d85028ebb1a1c1b6875d03951f060938f408ebb0db401591b9088915a628e85688d4f02fc05a89d48a3f02fc4da44738a4214745ed436786ce225428f836708e646e43e0451f88e60e2c1b3836d0a3e2a9209bc1371d4d1a1e1b690bc86cf0d9c35380290a1f46e434343678eba143c1b3475d805245c40e4c8710eba0722413c4a7131d1ffe0f881ef01751f063a38aa888e71d2c23945438e8e150a29bc73d0a6d1dd689080288a8346e4014436d8e96) (ReplayFast.packedGroup 6 0xb5469e415d90f220ac37781c5083a1d4a024c04906e20e942c787e10f0a1f743e38ead0d86057407b8193011a03821d2c74510e90e761c980eb028f148c1d14031872623e48b28030809300b42814031872603ac205816911f200b436d828d09620c9402480310e023a3c78e8d790076024c0d68ed0809323e475687170aae01240c9814709fa0e7426141478326155c01684f107190126756802d027e155c19284b1051a14ec0578717096a1bac2648c8b028e41d41d2840100921ccc8e784e509ba157c20d44018e2e12947fb810709da1f9c1fd84010c7602ea1d2c03b080e12941d2408981120d2225ac4c910323d246ea80db1af241cc78c44af8ea602e4386440b87460b3c01686db064639dc6ac88b700f2106420543a384de150a1c9c0eb11d620d21c8c8e7111503ae09e80eb02c21b22075c13d01d600b40b0884281d723e4199813d06ee03ac0b0885e86ef05843d840eb827a0a9447c88b52372095c07542a582c2216a12bc09702c22182075c13d02c20d4418288f9116a46e41ae87171cd63ab430b8629054a45bc6d88377112e03ac0e282570f6e0d243d98391072632846fb43779cd6185c8dc886106a20a241ae871707020d240e1837707461ecc3dd87d30fb2141473286fe874739ac30b81e2854b3ab43618e6b0c2e0d441828289032603dc15287c90f72078a09ec8f9095e21c429b8551027a228c1d1881a827b23f429b8551237204f432e8fc70f321bc43858807096a0ccc3b046f18de21bbc051879f0dc1197643d887f021e1e743b883030ead14de47e814b005a197429b48fd86ce0bfc47e802d1f32228a47ec32706cd23ee05a80b70e2521c686388708a07140c405428786ea04f43e981c3050d23e6160872491ef1ce43b048f58e721b72479c2791f0119ce6fe8b4e888b111433a86731df516de08981151419013e2db804f166914462bf85108d9b1b2c3668bf68b43181c2d048e9862a23a2478c31510b523be39c884491db201439c88068aef15dc7b048e9863e201a381c3850e05239e13788e90fc21e1447380e691d70e2c11148e984de00b440283710b1d239e236875c91cb419c6ac48e38e2e147a321c7250c861d244df48e18e722db2290c6650a422d82321c7410e4900763958f71003a190a1bdc37106f61c3246fc36522c122263988d8681030204011425b914e222412d88a08b2f19042cb422184421dda46ec02d1015236e18d831f1721236639f8bec91a323446ab48d79a3634440d68d0e91ab448428f44518c1e1142469cfd50b4d23460d68d4891271d245d943a190960e822f3c35f0bcd20fe163828b06511db62068602804b224c41f876d0049233e18d831f06162cca466cf071e2610b46e845b7809e044451745918b6e1642329c65315b1224e41f8d7f07e2362a383c57b222d12a62548b6902ce1c1a254c74517a5129625284a9020d1c964f387250e8a26f230ec52d0c391c960b38892888b3c0c3458f3482a715441be8f4d02a50c4e18980fb02690cc63b0817d100d07860f0827b05820cc21cbc16110890cc60f0874704f61d0444941e183c2185c73582a1912a1ce438541e182c21114392827d1132228401680a306a205f41cb8251112e233439e88cf0f321ed43e381e303c202341988539029203dc15048cf9142476c38948cd812e1e1c38944458cde111208fc57b023d23263a08746918b0c5440d451d8a3a14d2461c113022a2842460c4950d6522fe03280ce917b0d1400382be8da70e640b08167117a034c36948bd90861fdc129c8a104a622ee090874a8da7059c36d8161117622f444c86d3014522f612e8d3b1a2602d42ad48bb82ce22e601d802d0a760d6c160808f0e5646e4097819d0326132408348b78076024a45ac1611086228c40d8551074719741d147599ff21d64236870691631d5c18286e0896322c418e8319096122c64158313100e00b43a3831d111122be2d685b30d65188e311867b0d021a4479b48ad866e46a2411c73f111520567a288230f550b0e1c286fb0585007e00f881481e3007c0784589803e16222f7c01f0bdd197600f865c9153007c7f542cf803e0b3a453c01f2211113e00f844e914b007c74448a3803e26b2450c01f1331226600f8a58912f007c4fc4895803e2bb2244c01f0911224e00f89e09123007c604488b803e2f42444c01f1375221600f8bba9103007c5e7487f803e2ad243ec01f15ed21ee00f8b3690f3007c5974875803e2d2a438c01f169921be00f89d690d7007c51e4863803e28a2430c01f1461217e00f8a0e90b7007c5014859803e2882422c01f1499210e00f897e906b007c5c7482f803e2d9a416c01f16b520ae00f8b8c9053007c52f481d803e2c2a40dc01f1349202e00f8b00900f007c58e4805803e2c7a3fbc01f13151fb600f8a628f7f007c54e47b1803e27ba3d5c01f15051e5600f8a7e8eef007c5384775803e2a223b0c01f1535121e00f84868ebb007c5f44759803e2f923abc01f16751d4e00f8b728e97007c4e74747803e278a3a1c01f13c91cf600f8aca8e4b007c5744713803e2b52386c01f15711c2e00f8aea8e0f007c5e646ff803e28d2370c01f16211b7600f8be68d93007c52746c5803e2ec2360c01f17411af600f8b988d5b007c5d746a7803e270a352c01f15891a1e00f8a78899b007c5908b1b02ce))) (q (q (ReplayFast.packedGroup 6 0xfd400045eb84ba17aa309c7170445167e2eb859e8c1b0cec45e43738c3a08720a7c373029d17ee1c2874e83430cf40d0436b8c0e0daa2f7c73916ed171e3a2873f17ad072e3a2873f17dd00a60e580288b233b8477286851dc5150e5c883091f3108367b8820d0e4d150601284f309de0f12264c0631d5d0e362d79130857b071c1ac838106910756309851a83a715046ac412d804a36f435840e98e8a2efa02ac52d025a15841b484c900aa10142ea85fb022e0e34074416b9a4a349c06e8d0c81d310142ea91bb10323e3202ac4c905c23ab4735816302ce14b409685610aca1c5c07484f30832075402a40c380f634ba02ac45307de3f642fe80c300aa347c75b81d3057a0a5c321854305060fcc0b5858984de16220b5cd5b1aca352c69d8d5d02d6115c3d18c868a87150c432832902560d9e6b68d7909a634ba0eace6b0c5217dc34a811703aa0cac3748d790e6235d2074c4c905c239ac0b3852d025a15940de85910c0601e4858863d0d4603a46cc87311b2903a61b380e908f20ebe133826f14d103a607489b3136e0ebc4448d8281d31d1407445918d2a1932264cead1cd60da42b087170992130c04191ba874b06f4374832b00f20e920cfc2af033e260a2c4c27304ba2aea2afcc8b0751150e46788650dd114de32a86528a6b178c2eb80248a670e940de45238e922892290c42f1e09141e7388591079114163378252896345d40de43d187a206f2245c1b71b5d000624385ef101a000484d44698016058435a83a288c722bc1e6445593da29d430d8a6c88971bd425b41d78c6e075c093441b8c623df2075c16301d5076e3808d7904de1d9a075c66f01d507661c488251b81075e303918082df05bc0eb8db303b237620ebc1d703b63a8a204c875060a201a200cdd501be3c621f3c3e713d61d144e043e78e721cfc4df40eb82c203aa1d9c66f01d50eae03a8222874b35bc7598d6a8717037406f8da286cf35746af83f11ab50d760359084864323346e5842b1b990c5e10e86db00ea12c400588a90196025c1958daf02fa140a176c0751d5a131417042a78a36021c0af4025883600940de42538582002a10ec02d001508661d781bc801740ac00588c911f1002e10c800b08c6141c29d816110860c841d9836705921fdc4508251117508661d28746801740ac46488f90e8e22d41bf816110860d6c40d88c50e721d0c38b853b076639ac75684cb0fee16c431486c302fa086413d8367076a0d0c0e6800b043a21bc18086610332202210ec0fb0f260a9a005c00b05da0bac2e986fb1c72044c25b4219919223e43a387390e8614ec1d987f702c2094c42140ff86c211a2028c0ff00a107160e2805f00b6003c70b868d11f209f40c38626838b018402e805f00b6003c7858e191d9e086412881c502d2078410f821d1e360d74337827d0d3e3c4403c831708b20fbc05a88a486bb0b043a583e710850c5e0c3855b1d15086602d8e191dc6115478880dd08b21d2a0e2ce5d005a05a442182190222228a0dec1c502ce1a9c16081c5037a1a9c016858906b614e418b827b0d6a1a1c331817d04ce0d4603c8d3a862f0c5c0e286a70d4a09740b08863016a01e41cc85c6862f01e40e286a702c2218c35280b50b120e2c18b81df81a634520e2c409037a071453391210a41071620481bd038a2d7403a8520838b10244168b570a9a26c423b81630916285a0dec1df038a10240de8b5d06a2299c71b852086a310240ef8b57136207145aa852f012e0d4450b91db0f321fec8808b6106d23dc41d5861708962d621a8c1630389077e0b381c5838a1ce41c541c58d4e102441681c503c206f447c86bd0d8a14ec199838b0d0e025c1ae41c5881220b40b08863037a23e435e86a70b1202d4200825104fa1a1c0be809706a207140ef87b31e8a3f02200c6a7081220b40de88f90d7a100434380970a0a1b1429d835d071514161aa86c08803102441683330a6d06f620081670812058c50b89b116aa06f45ab44d58c7e2302204c74507150eae1d5816708110eae20483ab07161d143a0852114ce38dc5ae440987560e2c34385350d4e14cc04743ab884e15441c584d50f32141435387451a0a025c41681e10a6e14cc1aec35d0b120a5c35381d31ce6099c0be8317081239dc87590670755141626a87990a09135629184d50d4e1e743c290dd0d8113560b3838b0e72150c0bf87450f8e1ed457d89b1012e3ab436184d48a871b140b385208a6f0e2c29ac7390d89148e28286a723b61b02282c4a309de06421c5c50507162d7a282c1670d590e2e356838b02c628aa1c5c8930cca01d41c589c489fb06643068072896b066413f44a586360c54405438b973a1ab41c588930a4238dc53d809704d61e1c5d2441d9bce396472e844f1cb5102e33d86230d1a1a2477e44018cde0b0435343a58e721d04018439d8ab602dc370817d0f550e4e033908481e30c4429a816301e10576188815d0a690c461c9885d074a0e74367885d06de10047a287db062110068778bee874b1cfc5fc439d873a0e4c42e439d8e7e2c8a1c9c16701e105760b280f0827b13343668c0b0d9e2fd2075c0310e3a088a065c7770e8a1d82024c8fb112e02e437f403181d640ac1c980eb027a00c41ce853b011e012446e82970db621e418288590eee0da429d832502ba1c342ae8def0196) (ReplayFast.packedGroup 6 0x88a06fc0eb04b60e8c0e380df03b205a206fc0eb099204b412180df104a2232096c0eb059e0e8c12d8251025a20842648d00825b071c1678011001e1da424a814106ca0812075c1b1025a03ac833815081d70ca40d8805b025a114c46780ea825b13cc09641b1825a13cc19480df08a6233c0d840eb8e0203ac70f80dd1e3106c638080eb1e310546467832908a61c0420080eb84de054206fc0eb01be06c41d9875881bf04b427a80df01d7094423288cf1a01037e46780df08ca133c09681b109e6114c075806300ce34bc6b684d30e0235e20d8c0ab074503ae23284cf01d623540e040df919e04b40ed80df083206c41c58dcf00b6050424541b18832037412180391c32024c0d88e0083b704b40ed840d19e635c40db8d3c83b7119412881db004a41dc52b41db84a2119468084cf025a0e540ed825b074608740b48389038e1eb40a28f67040e1a543ac41db880a35b403f84f30ac2158c22988251a5e134c6bc85d3221e16341d4836a825b094403c88cf03b610ac267812d093e34046b783c71ad60fdc1f88d710ef635b224fc26f00f2076c21584cf093e0c8c0b1812d06c21a6c2c98d7d104a06f46988b27022228622c9c07903b610ac267849f02c604b442b8593104a34d40888a19043218f22c9c1bd08e22d8a096c12d093f127c264c21d0645127e21581db119e11a603c8d6f037a11c4442412d80f210ac26781db119e09441948d011ade120c0de84a909de11a46b5812d0b260fc46b64469915e466a215c5650932076e467807904a2076c12d83a3038e05a4234849f0855076e467807904a2076c0e08589038e159421544959a020934191442b894217120edc079092a133c0ed806704a2233c1948d0101d701fc07580ce83b701e424a852b119e094426486370c760ca40ed8d010aa6043421e904f03ae161c27786df027e10cc162842a89930ca403c8495099e233c1288d0100fe076c0758553014e13bc46091110a1a033c26485d30c0a18022e2c0ab1a0114e61c48555228d133e12884ce83b309441c481d902be46342aa821d059e0c8c0e944cf8652233c0e9448984ba099c44c445f843235f2219cd851b1e0fc46cb442d9b6a0092215c26f10b900f601c803d11590f6635f86fc826304c45b743d784e609741338a5a879f1cfc44a413d827a09d442e43518dda19ca0e0c26f04e6099c539416d808a0092098c21916c503b606c800a80bb058c10e403586a200d420a8d3a806b34ec2158e7f06a2101c73d85c5006a13cc001840f1cf2017404882431b5a10b473e87e50cd203b40028e6900b2016c03890ad0ed208440b29053032901761a8803509e602442158e7f1a76103c20380031cf239ec2148243000a36b41ec8e81085a02c201ac351006a39ec2038d3a806b10cc73c809108560f3c0128035000601741218dac80bb10ac73f842d00ba0014076c3d91d0202c622b800080bb10ac73f8e7d0fca19a42e28e6908520164856821d04220704193403586a213c4267843308560f3c0128e7f0b8a39e404883d71bda014c2d38fb90fe61fe46d690b90072024c734816d001601c40ce802d00ba041c4748e3b1c5239dc01a80ed064e04c416580b103290f5e1a884cf085639fc2e282431b5a39f47dc87e500b23f5473483d7000a115c740443386a2103c69d442ba01a34ea1ddc46d08d61c921bccfe109110d561729056861b144422f427d8cfa1a343448f3684f7211412bc7390d91078659881111445077e2388724838b22bc7b14149885a10cc6c9412f8856340a090c8d11b35025604a810f82ce002a05cc12b04363ffc18640b5800634f204ac167003f02e40f0809504fa09440b0853906b6043c0a4808d0242007c05a817d01c220543bf412184fa02e40b080950a720d6c1cc82970cc609ec18a8d3d23420712087c27d06b602e414b80950a72198c0b081e104f604843d7810e824303dc13e835b01720a5c04a85390cc605840f0812111d20e6409781df06f213c4525819083bf156c69e412f873202e414b809511d209f41ad85390cc6058413d91a1025e156c0e2c0491bdd04be0b0906902420e6405c8297012a23a424981e1016a0714351813f0775048603c827d06b602e414b80950a72198c0b081e104f6043e1cc83151a7a007c05a81de817308740f0827d04a220a415281210dc10256326827d04a205840b381e1043a02e42ad80b5012a043c3ce8785062a038404b8828812b059c10e827d02c202e42ad827b0c9a0d6c0f08399012a095c06980b51b4604bc68a425784fa025c3d540b984f609f4326816106b6059c0f08399012a1eac0b381e104fa058410e8399017202d4326827b012e095c804818704b237e467c42578c9a025c0b381e104fa058410e8399017202d413d825701a6368212bcff3025e343a05cc37704ae23c48cc8daf025e34f204ac21d0172034c3b2837711e2156c1aa8def012a1b22326c16104fa059c3ca886104a219340908167110919360b381e08c7b18f450e8745147d18f60b3886a8c4f1314012462380ea0f9a30ec6b70fc517ae2c485eb131d17d67698eed03523a521f7c3ef0be912261f78488890f0fbc7f443d787de0f5a23cc3ef090d06f623c81bc88e311c40de446f88de06f2233c4670379120e24181bc87ef0fdc0de43f587ea06f21f8c3f1037917ce2f981bc8003)) (q (ReplayFast.packedGroup 6 0x58c129816102c6129401e80b506660dec195800b02a2356411186130246155c1c380eb0a760bb4756802509b613c426f82a70abd03ae0b0832b02c60ccc1bd800b094a35bc236815d01d5088e0b1800b02c20b04146822286f7015c24e433382c6058400584a500f206f424c832b1add02d60b18333016a13ea199c1630197058445440b582c20cac0b1800b094a094c02b82230a0614ec1b4808f019639cc0be8097016a34f41218dae807b058c1bb866f00620584191800b094a00f4052838b06f60e3c075833308da1d4436e438f894a0c8c00580a50cde00c46b790ad1c2e1cfc257438b88d2002a1bdc16302c2002c19183770cde00c41bd873f01d50dee052800b0e3a05442528ee104f223ac1ba403d82c6002c1bb8161064612940c880a5007a0dec43c84af01d6045470b81571cb500f6337803102c2002c0a8837b007a09e41ba437b8cde1cfc018437782c6094a1bac7770aba1d4c23a882e86a70cac3748d5886a3112c775434f8bd609c4392433389e622a2190d023090d00ae39c802a862f00ac3a884a6862b1c9418a89ea827b04f42bc43158eb6270212cc25914d10c1641f832a860738fc42542d79ade35ac1fb8d7085a73ed484782f4859f1d0429140898112146a156c877058a301430042899d6e4052143c091006e35f212dc3510dcd09663a28a8084af2334290832084a31414018423b812a0b020fdc319081106ce39b856b1835066e2038405180d05c619a9064829f115c22c8e1a81d720bc2368752814b015c24c409d872220d202bc497043a002c02b8095013a11940b0835b01d60ccc0d98381014a071c0a788c70d2e066c0b883db055a023444183d11ace1b220d9c05701d60ccc0b084970016119415081b311de23d43e682a083671d743e686c881d7015c0b08497043a23a42498095013a002c23280eb0092034c70386d3054206cc3ae86c90eca222a0d9c23b03f503ae23284970926002c04e8057043a058404a838101d606cc0fd80e7006a0e7411dc551082507ee3d888610dfe156c23a41b3801608740b081b30d92156c36d803483670d6c0b082ad03421c5c45c86db1d5a39ac01a86a10b620e741da8d13047644d20d0c75d11161e443df40eb86b64462073ce911be609646b340a582c2053c34b80a480af125c249809d00ae002c232821d094a03ac0d981fb038e45940b4838903460c8c1b881a10fc21e140738d59015e46320fdc1b3092e087424984a5013a07ec195831721d623920fdc49709260274475805682f715140bd41b3892e124c04e805709ae23aa0bdc371071d03ae24b821d0926129404e805701d6135c1bd815d034205ec41141a18b1e0e3c1a7880482f7002c3ed880306060f3a0aec73f0eb903ae24b821d094a027420a832b1ab1015e0058465105e1d4c07584af0e1a039c02b877e81d7002c10e875301d605a4195803c81d7135c13c80ea807b0e24005880b062a328c6ac815d06ca068c0e3918d069200f4410415d90161ddc12c86f281d71ddc2ae8475106902760d080eb04a2027424b800b07460b24355837f0912124c232835b03b60e6c0ae87171d5a22e473585b10d420ed413387110f560ecc11d82eb0e6202dc691415d84ce23dc3df40eb813a068424b800b01d6096c199825d054103ae12881a301470e141b281c703f5027624b821d0cde00c40d0800b09261194075815d013a1d5c43d841f014621fc0a7861f0fd9028e24b825d001502760758161092e087433780310342002c249809d0dc2207442d87a50f321fec8808829029e0974051414f82c20b3a04ec497034219bc01880eb02c2057404e800b060a0a241a9821d04ae04443d283750f321e6c3e387d1224a06a4169409d8926125c18282890cde00c41a9815d01d6058410e8251110a1bfc0a787130a4e0e0414387c510da44943918e6d02f6185c3d5809d041105760758161092e087433780310342002c16b815d0dfe053c38983810366099c3d542d782c2125c0d0800b04ba099c43f82cf0fd90576075815d092e08740058493103a19bc018816110b6153c7e387990ff64404414879d0ee2068418182cf014505760758161092e19bc018871d0342057406483050512087416b82578016095c0ed82cf870206ca0aec4970cde00c436580eb0e3a05720edc26706ed057624b821d001613c40ae414f8eae1b84458828906a6053a0d0c6510926125c0058465059e06840ed825784ba225a0edc25d0e7a0e2c38941a1859e076c34b8651092e124c2328256814b05c404ec35b013a071c05282bd040e06340d0857f0bd1095e1288e6b00160e541db8171013a023412b821d070209441ad839b00160f4619383b1015e1e821dbc00b04ce1ec41d9c7ab07161e521d7c26710510e5642288810dba0e2e20f8212859f05840edc6510926125c005846503b620bc3a9841f02a22164109c54d016e38948ed41db84de002a075c49701d6002a0eccd6901ba36620d8c385038e462a0b9c26f04ce05cc39c8a7482e709bc0e083a30ffa037c12881b104ce29dc536852d02fe0cac2658ead1cd61b6436a817502e6066421485d3076d06c60a884ad03820e8c1338a7708aa114c279807900ea05541d78565037a117a0a8c15101be09bc0b183a30346084a0a8c163114d051e1e884711b1104b686d828081bf037c2b280eb828e) (ReplayFast.packedGroup 6 0x14d41e484f50799011e046805d014a0d9400e81c7008e0e140cc8f950dca027c13c82630a3d011e04680a506ca00740e390330b0e36fc7c9813f008d023602e8365068a0d0409f808c814b002c052881900ba0074036801b053a13d406740a580160074034805d032e0c8c02f82a30aca04cc2ca806d1ada003c05280ed07ea404c6b840ed8016029400e805f054601740cb816309ea0b8407d40a58016007402f82a300ba065c0b1856500da0e94012805501f5027e1b281c7014a040c2e1408d838e18941a48007103e147a01dc453013e028a00ec00b0aca002c046803b003a01740b18595064a03b407d810909de1b8c1f38d7710ba1d14078410980160a8c0b1812b02660f9c69781bd009d03ee00583250b2a13cc229812b1a5e045408982b114261d4450a40ed803a0174192859501da023401d813f1a020f9a023c205008e0292076c27900ba00ec28f408d8076017404682790a3d0236005807909ea1ebc01d805d09e6114c20c8415003a058c8cf83230852002c192859506ca46ec10186b3011a393c2c888c2811b1b8c09e8e5f1e2e3c7c34588c280770074046803b01d7002c27980788077002c01d805d064a16541b28e3702c6114c09587010146027c03c807109ea20643b191ba813f1c04095809f1cc23bac15882751185027e095876704b601ec13a8e4e811b017413b809f0016023427a82e100aa038e087800a811b002c04680cf8aca0e92051c6f5086a398204fc05d013e0074202832514ae017404f801d080a0c9473581f9180d027e005801d00ba0c942ca82771c6e023404f80e30145027e005808d064a165471b85d501450236005836505c2042c28340638aca002a00ec00b011a14941c281c70c4a0d9404f801d23761b94031876305dd00760058385038e023404f85251c6e0d9429780cf0ebe093c41e84ef0039033e04f808d00ba1ba419581c7070a033c00581a50aca0a7c27a82d6819f002c1b2852f0039027e005808d070a0d940e3852f013e237c081801c813f002c0468e3700ba0cac17c832d038e0e141b2852f013e20841f5824e813f002c1b2852f0aca3904131801d0bbe189a046c00b070a0d940e38163011a46ec04f80eb069609e4325853f048a081c12180cf018e019c08740eb80ba147a073c24707260912052c1c71c623d62046c05d038e0e141b287cf027e023428f40a389360b5a046c34b02ea18e43cb405d82ce002a024c05d006a01246ac405d860e0bea024c1ab1a9500c6214878914ad00b6827911f0d65007e17891348017002c075805d01d600c40168253003e012404687610662099c073408d8e7201260248031005a094c075801f011a1efc402826702fa06845c58034811b03b4024c05101d500c6018803d04a603ac00f808d01460124028802d0542097468980a500f20a8c39a87ae814b023412980eb003e00c401e805d0146012402882a104ba3834052846d11021ce444540a591ea1d72051c37f06b2028c0e383b10cc21f3c3ef408d81d600c401e837f06b200b4129801f108e034c3b4808d0146071c44d86610f9e20847f8817702ea019c5bd82070b760092018c2530cde00c4075802d064e00f4052871d0cae094c075801f0542034c024825d1c0d03b601e86c8814b07ec204830f10f9023e0338f90811b029424e405d80a20584129805d04f501460b08e6b011e059c016825304761b6c028805d00ae1a841cb855b03b617cc73f40519cd6023c0b3823b06b614ec39585b10e2e1c74128837f0736094c01686d3076a0d0c314822100a2049474c86f880a308840478167005a094c1ad871d04a239ac11d837f07361b4c29d872b0b621c5c1da81cd068623a4314861702c203b40288301011a13f437d82fd021204e40a9878d054a1ec43da81e281db023c0b3802d04a60d6c38e82511cd608ec1bf839b0da614ec39585b10e2e0ed40e688b90db6058406780ed027e05ac07d8035073a344a07dc267075e03ec3ba4221811e059c016825306b61c741288e6b04760dfc1cd86d30a761cac2d88717076a07348dc862902c2088427b835b1cd614ec39585b10e2e1c74128837f0736094c1da81cd0c5246e40b086d500a20c040ba80ad09fa1da412442218a761c5c8758193075215642608818811f14ec0b3808e843b0de4243407f810e01fc7bc41ed9ca21a3472941d58b8e23845b541c1838205ec1348724834714dc0f641878af20c4428e410f8aca0092026c9cb021e01320bdc17b021e26220bdc745131903a60748b6280bb017410e80a5237223b202ec0a52372002c232805d0eba224405b91db06321e843cd808d0f1e05ec09d405d80ba0d0c1be818680bb0254052805708ca43f41be805c830f025402b8465030e017610e8551001601e402e826711ed01760a590c500ba0e7401a4187868e02948dc85510016052c23282bd00921734150417b81ee0d6c89440e781ce00d20b4c317055d0576184831d167d0546296863481f3071c419824481d700f40b440e189be0092065c47d079902d629484f5098e12f42628f8a811302240ea40af9b8a3b8406d8e06813b309407c8736807b058401e816307560dda02ec2f11bd606240c3854b096100f602e8163019600f405a8f83015e058c0b0800b02a2129407590ad104200ec04e82c103460dd40bd87e10f0a038404b822081d7)))) (q (q (q (ReplayFast.packedGroup 6 0x8640c880a5022a0b840988d7d20c6375a10cc37d0dda044c25184d90f3214242808e2682ab055402e8b7682ab088c39f8bef13a60dc403a8bbf01d20d2c7a290c117c20454052815504322f621a5c73f17de4594543877f21ad08660318f4521822f8408a82190f050cee52a873f14490cde0b983e68667037c1f3433191e6092c7908339015a059212bc745033d00ae015874500a2129a104c20904ad0cb622c8de6864f0b3c51142578aee095a157c70f0d1a123c2b783ee809b188c0264057822a1ba40ce85f102721ebc2298407081e10640c987730dc6015c3378317030e0abc78b8dd301b60f9a192cf531f5e1bf2191c45b1c290c7622b845d1c2d013e6f38e17009e11b42db4319822a423a18bce571b52396c72c85731bcd061e70c8e1d0e1e061a0e4c19f00521d440e443119d2e0222179c27f0f85089633082248513112406c426b8606056212ac28922e201fa0f2c73f14a9070e23683e682ff342c6cc80db1a4504be217812e82bb1c042ec86fd0d7e0bca074c15d00ba03a44da874513a503a608a805d01d1057602e819102ba05fc01e8a1a82ff2ddc089861b16de072c0bf8afd0632054a0aec191040a0dc418891510f323d143da87db0e8a274c5df873f17de1c5c8b283691cd62a1c30b809704d60d34865825503ca163c0ae8ad903861e0458943118e8a088e01e8a38840b0c4418b872500a208143a28222862f088418b847f0e82274a18bc04d062201443a4820484430eec110804c86230c441dd831700ba2364102431786220eec23f89d50eaa017410243118952013423b873b17810c3e3848d40837b44d421f8d4107ea3512088c8c3168a044452240e9837a03a2184c4ab088d0c1e1c1812a85f71084211802707c6008a0a3c10d06561ba417b84e30601043605a8147139a429c086829d09ca055402e82fb06070f9c23881ca85f73644048815903720ba418042d1850a160c141410d828e02d40aa8147214e0434412805d04ed05f604a817c858f04240ab827787ce0ca44678e32821b02d40a389cd04ee19ac1e3843b027e0434735829d09ba0a661a2833b058e0c9c14c850f00ba0c9c467885d197d0afe19482bc853b02d427c41479f76474c0124105984a0fdc60f40b580ba0a74052813922ae018c09c80b5065605fc052814708a502d609c829d00c602d403c82d10a661ba4467828b0272180c03191031fea04141b09015057e17447aa904f0d5d0b4609c829d014a455a14ec063016a04e403c80a5004a099c0bf829d05ae233c14582d1066a440c0828f2f057e413c0fb86b30a3d0b46145883b09d600fa14ec13900c601e405a802520160b4409c806300f202d41338361020a440c194828b02fe0294012883b01de02741f28de11f1e16143908019053a0a8c1d484c3060a413c354851e853b09fc14e42d18272018c03c80b5014a10b20fec73b17dd043e04a86b0816b017403184c5027201e408780b505a205fc2b48e6b08061cac19586e903fa340432142d185a2029409c82fb018e0cac374807906050bee09c807905f60ca446783e7039611c46b742fb816a0b4426384c505160c1c163851f05e20bec0d24307814a114c09c8335028e029409c883b2016378442540b5898e131409c87d7016a0cac1b08304816b04e405a82d1014a01e437487d70607301c41d83019ade35b41fa8d7085a3029422984c7098a04e403c810f0c0616b430090b10b0a17442eb83010fae404c0228303016a1ba416883071cd61cac3518337066a340417a86f4860f07541f381bd113d0c0e1958329060a05fc71f8bf30bce205c327821b0d5e460c13f43018272180c82580a508a61314201814685f74714881414780f2072c0a383e6857b01e40e583e708e2227a05ec0d5017a1c0a12cc2bd1abd095e12b825885df0d04298828c85db0cac3748d6e85a316b48588d78858306d469f42bd9ab60fc46ae42b18dc61ba401e8d2f1aee0abe089851c854f0ef40b1416f841205bc0bd42a580ba0a940318e6b039611c46c942a59cd60a8602e83e68397072c2f78b78853f128c512429d8d62147a0aec15d16ee0c3c594428d8656212c194427b86560c0c1944277821e03c41e340f9a03203e2079c517097e03ca13ac74116ed099e374832b05ad098e33c86911ddd094e77686811e4909462388467009908ee305872484471c94254846d17d5087e2e5821f08b606544088478844311dc25441df88de077a103c0f11ead0816102804d095211dc5b14205840a1c9423589b4840b11fc2368b74840703641f341fb82b2235c06d8d0719f606b467e407f980a4052005c07f001505460a8800a83c73dcc00540b5816a002a0edc5390015015602a800a83573dd400541a589aa002a0d0c541001505f6460800a82ef19fc005416b8d36002a0b3c2d10015012e025800a82cb46ec0054163a00e002a0b0cf79001504f62a9800a827313d4005411589e6002a087c5290015042e2aa800a8213059400541038922002a07dc52f001503c6295800a81df158400540ed80161774295859908a2009a067d093211e0922052c4ef0015027e6ae8d4b010301642e78194808303bc1aa80410101023651280478e72289a00ec00b0a5e071c1b2805d003a029416a804723760a8c46f86e5011a0e1414883490a2e1de43748c1c811b002c819857b0aca) (ReplayFast.packedGroup 6 0xc1407b803182761e2c7a28031053e04d40f240318062011c0898152806304d43a885a2800709241c28472800300cc02e8079002a01dc8068115084e000c05d80390486419c0ed809304921a0c1dc80bd0652233c0058ee31dba3b7c7038ee10b221164000400b88a6037c21a841c800701e400a8077201a08440578031052e000c121805b001601040a0906907120934214851306520b2c01d833906c60ad412383b9084e3da40e0859b006a03d442687e50fd63dbc334884f108202040d68ec91c6a12cc157408181023bc201dc01500ee403403c80af0006016c0a0842906520b2c28982430356146400580310082093483480b50422109c182858b0b6215b436f80850b7e45c40e08173006a055442687e50fd219a44078479007606b40ca80591de100ee76084571d8d000e00a900d00ee01e40578031022a109c0b8824900760ca41c2828b048a071c7c28513000604140389067090a16c40ba81c101ea232c321884d01b61f946e388d31b91041603b8079002a403408a80af00760ca41c28245038e3e14001851305fe092430481710062114c07884270d060db42ec81cb07d6049c2ff83050382010c07b80f5119621343f28fd5020a036c6e385a71b910416392885103da0534525403b815e09240b8807900ee403408a84291f0a413c0a081b10c7e105c34188cf0e020e2401d4031865600c2057c077016a03c402f9067020a043c19586e902c205ec19c824b0cb20b6c31b86450c82070477480af0af105ee078805f05a9058619a82d4821f079c04941058126004401e88be8103020476240f582fa17d203bc10300f101060058f46805309241c28247068607347a88720802b00541fd8015008201dc07a802902c2146408785e3080e066c082832906563d2c388410f802a01040b1807701ea00a408186330632101c0cd8105021d05ce14285f502f61c940b9803502fb06b475f417b84c6094a07ac5d507fa40fc0b14077802a101400a83fb002a03d4020802901e205840b18423024e44e41f0840704fa301a020c4ff015601740be827f002a05ec03b8029020602d41fd8115211e301c04e832906560e141459171030216f40ba86a902060fec08a8385051645c40c085bd02ea423c078843d024e177c1f087211912010428d8bf3021622ac1274181a11e1b7c60285111efa1a0c17e417d802a05ec02e8077015600a40db832b22e204548478337226905ee00a8029015601dc02e8407050a04548478710821f0a140f19134820b0e6438840f58206043c04a85db07721f0a062c27304d205ea04cc0f1004e1f042fe4077880a0052021c13f028a0c12014c029002a07e408282f10f4e0a8a014c01503f20414014857b07ba0f84021904f02c2108c42a85e30bbe176c08180f1080e01dc07f8b8a80ef413c0b084230a2a040c06e80990c8e01dc1958329030242441728fc5004501de1fc80c901a242ac08480d90476067c14a86ed09cd010e42a810302c642fc2868043084606340c58023055217b407a82e5060e0ca2014c015020605f40fc8105000e009c2da816300ee04547be90930052423c0c187ff018a162a0c1c1030d0604545c5805d065214441b64029802a040c0fc810502fa009c2da8163022a424c20385b900ee1ca4100818300ba00f413f90ab073e00a20c1c1030b6a05f406e81830656069408490ab0cce102c11d417d81e205f20fcc10301e217541fe85af004e05f62108f41209e06aa082c05d002a040c20383fb022a423c52b8453020a058c173803d0af614447be868305f2233c061c0c31af1041600a810307f6101c08a908f14ae03745c581e7208103760fc81f702c5026e031810e802b017404d8219002a40646ee80dd2016474c17c88cf00c60b5a06ec29d027a026c003832906560374274820703ce21a206ec09b0432005419582b705720ca46ee80a52032402c146827b070e018c06981052156067c2f98d7f1aa6367469488871ac2085c25980dd132d041637b827e8137086480c900b23a6026c03c87d506520cac146827b070e034c46b819f0be6351421f91350506018c8b8826a8137042400a8219053a406407880790faa018c0ac810509be023c46b8399226a10fc04d819f0be6351204dc3810532026c093817c8533406404d8249048a3d8c2ce427d81fe0caa13dc385051908662ea86010b5e018c00a8f97001e006c8ab88532032086441c90bf01760bec30185ab23820254805813f04f60af210cc5d5059a40641f983e90c06025c8e084710541005682583ff20320d3c10c85db002a018c13e8c07073240640ac8e6b060509f62dd89cd05ce0f0210cc063069e0d341ff82192032056435481df04fa301c5f5874507322dd210cd01901e210e42d9907b016a04346d2900b04320d1438b83410ae20bf414c434f87fe4064388834d816a273200ac5b30029078e0b981e30e490d2e2c4834e843302d426f84f883c7056489a843f0d2235120dcc1e30a3d06de0db91b5006a06e46b041b79a7a35c40db8d588223044410c42d99f621a4c3478d90844701740ea41ed83da1a4c3478e6284331c0412d8d36839716c430e415582aa19f43468efe82ab3bd433b8ef8826315fc16c402980521cec11d40e983461bb429e409780ba05543a281cb136a018c01e8a1b02aa459403a8e6b14d603a45b18617012e)) (q (ReplayFast.packedGroup 6 0x21941488146802702d44e680030002005404b8013012a00bc01d80490d52012e04a863f096a049a024c30f02b2115c1fa8d9a8077233c1948300805f004c04a80b5139a00ec2ee802e8077025c0018001180e0564195847122e20f9a017c23310ce19b4007857d0795004e00180b5139a000400a86b1001a177425c400d837a0fca001c05d000600cc05a825500c60034000801500261a742e884030c0241242be8259005e0cac33690db066d004e0018033016a018c0068013222241242eb80490d4639ac01d82bc8093000c01980132092174c2eb80b522220044817916b053a04f412a809700c600340008015036601241f9832906560c142388bf31c7e205c1238c890246035c197862d08b205ba009c00300660a7409e809700c600340008015002609640258535024e1434017832905d61fbc276404b84b20fcc0258d410352353a025c45707e2360a017c533058206d404883f11a81004e0018033002a02d412a800100c610cc337800d084e1a8c15280bb1cd61c7c1818d95050e35f409b813f0966349a001c0c10c060174002832b0eda008c000851f002e347c001834b1aca068c3a281be801b00042d780590eda180c2fe8fd9020604542e9800d1eaa037401185750312062c898811f009604241ab821b1e721da4099801302fe38cc12d830b063e11dc59f40138e4a12dc22584350cfa399a006c053005e16bc02c86031fb2167c3b68053209e004c32381030002003402d80030695016e1fc820b01b21c9412f899d0e9a267a009c5af00b2180c08a859f00a600040c4818b001a070406283570212004c088405980a616bc05a8001002a018c01982a5053a2734858904f0c7e18ec351813d04b206ac0c4818b0a2a13b419b810905924042029c0b50c2e014c7aa857500c600cc89f40538c2e16bc00080770eda180c2fe859f1fb2016c0b18103022a174c02c911f088a014c1fc80e91ac901de2d78063041e00ce031840d0065016e2d780010eda180c2fe859f1fb2058c08181150ba6014c3d6911f06ae0fe412d820b0e4a076469140598b5e19bc33a868b0c063f640818d94805f16bc0038001054a040c08a840d006602ec2cf906d1eaa1eb488f802f03de003402d827300b2112a02dc11504b6016625d8052801b02d40008d63001a2734178840d03e2128452b400d802a000402c800d00c600cc12c4059804a040c258400d9ac6003481f8d650ba640da006c00d1ac5014e00281b90655000e0818023000200141958329070a06cc1458837002a009400180bb223e08441658427038200d46ad884d0fca19a404f4003800a0cac19483850002008c1458103002a00942d4800d207e000c83682fd02ae00a2011c00506520cac145810300020a0c1428385004642940238519035607fc85f404785060e1414590a50eda0272011c385020608cc1188199032e1dac0458633004e0a9c1de80a9217e008c28c81ea806f009436881b6800b011c0008015020600dc37488db00a6016408a805b000a3ff47ec82d8800b00dc374810300020054023805300b2045402d8077000a16941c2823d05160d2404dc3630a3d016e1458283046608dc71182f480b3236c374805905060a1402d88651842115c614405b9846219202cc05900b6223c10a8d5f0b3e0e9a02dc4570d02357202ccd65036a06ec0d78d491b36167c6ab405386360c7c5bb4037808e0b2c00080150206109c6b78d6d006e35d402d84571ab21a045ba826f0e4900de6b68d6f00b2356403b800503a6345422c8053089e35c4006840d0b3e35cc6b58d3d0d1600dc2b3407794ae36dc0244059850608e4119821100b234546a684590b9e0c840ca40478206000400a8427119e011c141828500ee08e41198d6d1ade016468a8d4d08b2173c10e84871c661fd40fb81ff101e1b1c23c4077919e000400a8d6d008e233c000805b8506040c2138d6f1aea115c2e48059090e1fd4407867d08f1016602c80531a9a08c468a4047919e011c0e080df0e4a09c44df872522421d3418a40479ab2000601e80eb008e00040ce807900b602d420780ef0956017403b809913b642b407880751e5219b42bd809b034a1df43fe81c91195026e13f86990156058a04cc09b228a1fc202dc077028600ca023d00d00f2000403b8015084e103c856805b013202bc392823b07ae383c06a8046815f031406a81548133016c000900d00ee026406a815500ba0d2a04cc00101d6403405a8079081e016c89080c9215a01dc00a87250476109c06a8099008e383a04cc8b304ba27ec30d8adc80b7000402e8282808f38447048e0d0162382a019c5f70bf20262000c079022a00f43b9805d000201e420c819d0be200cc03b8015008e00e4833809300830104229809700b61aa411b815d05f2233c0408085065a396a042c4d304ca116470f40819cb201ec787405b824e1a642f285811c8a1c02023c00100f2103c05a803300ee02ec023828500ae049c34c863b03ce0d8404985810e0d011e00082790c8e147a020c0ab050900ce000839906520004020819900650106195832905160e1403c8115081e01dc0208285024e1bf438a80ba808320dc31991ca8067000403c840f0af600ec01980dd0ef900ee0f3832a80670ca42bd80ef06560a2c1c28079022a114c05a82ff104241f4390815f0bb20b4403a83610dbe) (ReplayFast.packedGroup 6 0x42fc28c858b001a101401980130c221ba2017c0fb00c61aa421b901f0a6a00940eb83ec802b012c0318145014e02d4026807500561ad401e8097005e01e420780711a86403416f811508a6005434c822d046e42fc28c858b0692057417c80410d760a3c46780811716061c22c889c802b0b7c806804b014e018c07d813f016a013403a86a9086e18dc82087bd002900be025806301f6051401e813f009a01d40158427012e08443378053022a114c02b83e7005a0004165838505261c641a4822d005e301c21b86b9060900be202840d00b600bc42687e50cd201940378d171a9e3634059821e80df06141ea83d30329019668c8d8908ba3652017c02f1af9016e439809080a7012c026805300af0b9c2bf800080a70a7409f80a70056200403a806300a6028408e82be80a7018c15e829d00560ca4195886900de0db2025c02b009a200403a86b5007a012c1b0804702ce03dc02982ff06520adc155819700ae0db4018811509c62122018c03d0062114a02cc3e700c607ea02bc02b0652065c8138063024a425482c829d07ce00040fd8425081a1a8c8ae4053816a00ac02988cf070a065c2a38fa505160494186405380c6014c71983e680a7018c03c840f00c2058c34c80128097018c19586e907ce012c719404380560bfc72288ce802b018c02182c500290136029802b046200f481c876900ea1ad403180b5009a015c246911104aa02ec02182bc80af018c354404d80a600f481c80630d5200f408a91e508a6018c07d804d207200ac11580530c2a08c411a87730ed21ad404b840d091a17dc01985f902c6181c0a283490b1618443e786190dd202046ba8457113d014e0158231046a00f43b486a3208203bc01e877300ea018c029811504d5014e03186370c5600f43b980fb053a4794026802508720004603858706d60a32026c08f00ce0fec7f8844c8097015c03c4049865602d4158404781f603fa01bcd5f1aba115c6b2402f9b06115c6bd402b807a00ac017805d008e00dc069809700c60004270809900921ff413f8e111a26115c1668e0a809302ac31f82a3205e058a015c05d0056025a023c03700ba034c04b802f007600ac8b283690ffa09fc0118d13116e1064465403b83860752017c05d006e018c08a845301a6025c015802f22ca34640ce85f11bd2044c0468745067500be3fe827f1c1900ae0cf802b0e8a00bc4be403780ba034c04b806300f200dc01d82511a32365432d8257104d00ee000803700ba018c2bf85870c02450c179403789c2000414e807900ba3eac03180370cda1c6c2be860f0c02018c05283c501c100de2bd85d10bb60682017c0bf104d00b619488cf0e0204ac0614027a20a04bc68481491b01008e031802d02ca0e348f39130803f0cac02b401782ca059c1958670802b1ba4009c09700263c2418e8f148027053c1918f0c801b00042bf86008017002c3ad827480171d145ba40098906077c5f54007859e29443a28326800b142c0c940038006000438c8587036e0cac194828f000a0ba417587c30d620d842fd4005a26a000c0db832b22e21cbc19b4003800204c4003800d000a004c00482f1018e002c001864280170454000835f0e32161c00a803710ca01a403288cf0e02074c0058350802b1044194401386320092002c00d000204c400281b6801b001c0008283050a08bc114801d06be1842003c007050a000438c8131050600340fa857f05ce071c08a84530026031c147858b0f0215244678701025608d471980a2801b071c0068c068027071c0008719004a03740cd800d86ca162a003c0010262295c002c32b0a3e1b5c1b9400381a60efa000c001002a000c071806300ba003400180010026008c00b80050e220a8c17840058002004c0068023000a0ca41de80070a3e0cac171801f01a602d4078820d0512190a00fc28b0332026c2d04017801a004c002832b077a417c159807d0a3d004e003800d077a000c0008015012e004c00b8c07013a0c3c0ac832906560d8422c88d701a605d43c0822b0d61005e00180170d62005c0068003004d005e00683bd000605d42cc80ed0d6602ac13f4013800e00341de82f10026005c05580ec802f000c8a24013800645148b28003000205d40698013039242aa009c17501a602d48b286df0c7e000421382e7054621540268e3302d2347418d831f1729001e006811508a60ef40018001002a004c00b801f000e0bc406382e703d245948a282271c46233c19482c706cd007e001800d0026005c08583bd022a02d400f802f0466219c076829b00360c22017c00d022a004c00f8003002e009e00080990d5208c431d8449009609da00fc0970006000400a8c07061e0564194845708b20e1c46b8157051a388c0904017877a00041dc86b1034a1acc3fe8599003d004e085800d0002000c00a81f3022a03c4002802306520cac1c3801302be005c01388d505e1009e240871100ca034428f8363034d005e08580b50042021c25584810a35004e08580b50002322417481190366081a006c001000602d44e68027036e00540098481001a017408680b500760cac85182dd0a3e005c1b191210e5a0f2c03985970c5e004439081d0804f004c05a89cd0006000400a8027180e0e6419480470655009e02e829d11c600ec1418285070a06640cb823304621dac01383c308f6))) (q (q (ReplayFast.packedGroup 6 0x457c00a403381de130a018c461002900be8778014805b02dc00a402b80062d3a014c0030c91009e0018b7c804b000c5fa402380062942010c0031721007e00184cc803b000c54f401b88ee005200cc0030951005e432801c802b000c02e86428027025c830400b812e002a008c09717d5001e0018006801f000c28f400d840a000e02e802b00c603ec01e8003001a01e4008800f04f2071c00e90db02360a7400a80f909ca004c19e834100860f8c2c5860105ad00560158003001a01e4008800f04f2071c08d801d21b6459404b8251007a018c0128d5f0c0242c433085d700520cca009c13d01f2136c3b78341003100461b0809700060034128807900c60bb2007c09700060034128807900c6003c8758165016a268440c8011053a01e401580632016139403383e306da045c13b400f801a01e4001803d0056018c05a829d02d6003c7f88013203209047cb900b09ca16047af803306520b5a009c00d000602d40b5809704a201e403182ed004a447c09f805500fe0c14156400f801a000c05a816b012e094403c806302ca003c008c02500aa0cdc00f86a31abd003e006829d00f2000c01580631f1a3e5c272822504ce3ab4161810101fa4094017400d802e003400a832b06c2004c0158329070a0a2c6e1801104f2000c007806b07c20f7c875836d2206144483c83cd1d5a193c00f4017802a0ca4195828b06c200ac0088279001a000c01e80fb022a3df47bf8721004e204a009c0fb00250056006803d002a045400b40199f22146a00bc02b070a423c00b91e506ba16041694017a11e00ac1c283a12002177c1ec4015801a00f416f8115005a114a009c06105a90046006802b0022004c006802b00d60f8403683df019e00d41c2815d0741004e00680030056018c194832b070a004c03383e100c201b41ef80e7038e43ac08b820280270034015801180c6045420d400d800600f407d802b022a005400680190026005c195836105aa00447f88023004204b2008c36100c618c407d80ff2206004421880370036181a011c01706560d8400980230056045400a80190516370c07d800d05aa018c3188003007a3fc40108261075202b41828045004a03bc2fc86b90c41008603186311e4210c430381c5003717e401240178056018c0098631022a006400a800d007a005c010801b0dd200c41b485e123ca086c03881d307cd00c60158015003200f4010801b003a114c00180fb05aa00c417b829302a2012200dc03d06c220c47ff80b90c1a369a00bc02b00c6004c31881150032144483c83d90c0e005c1b088652265005e015811500c6004c31890791d5a0f6437e8511003200540068003003a1ba40c483250d5e1acc00b9001047a1f3c0a2840d0411005e01e80fb005647940948fff02b605c43d44013822a006400a800d007a00ac0318279002e006c19586e900261a7411980210a2205740c4821b088100860c783a0803700ac13c8019002a000c01e80fb00c60d8416a801b004200c609480279ffe1ea2010c28b06c2000c04b802b00c60e843908f93022e00ec611401b86c2144400d8261008e17040568fcb02d9006e008802102f1005e08a8019002a0034001803d0056018c3b48fad0ee608ac11891e51fe20e8400b851100360cac15590570566440c15d80cb05de009200dc03f016a041a00cc453000600f404b80630652233c09587010146020400c877300590066042804f08b2396a00ac02b00c60cd419f8341070a162c4678035046a08dc009400d816a0064001802b001a09e4875811508a600f404b80630cde006c3b98015004e0ca44678701010202142078316804f017c00190eb002e03dc3d7828b008600c200ac05f007a1dcc001802b04f243ac7568193019a416c2c08e450029006e0018019022a018c00d805505c2009200dc00301f6006c0778453007a025c0158063007601240168c2306c20a2c188836c8033000c015800d04f243ac00d8115007a018c8f285f100d2006434e80cd02ee016200cc00321d603ec00d800f016a03bc034803d0be2479400c802b049e160419c8347039e02241d48c8901e615fc75683cd1f5e007e0318027044500360158115006a065c0018019003e197c1d480630c6202d401c800d074100e6001800f006e00ac08a8035032e006c00c803d00c647942f8868302e217e434a82811cd643ac101403780c6118a01ac453007a0ca4467812b0e02028c06f8eeb00f6393a00fc02b00c618c40078019022a114c001803d0d5e432400f8eb1006a0ca446787010146449c00a8d01038e1c1201ac197048e0d0c0e782fd001b03bc006401fa3ca086c2218fff0661003607d851106d5000e001802b0d6a003403a8063000215fc2c3801f006a04543008303229100d60758002803f2e2c0f3818a8007003401e809700c600dc020829d0096000c3b982df006a024c01c81e7003d00d601a81dd1196116476081ad1de1000e006804b007a018c001404b80561ad40318b8b06c2008a020c02b0d6a01d419b403780561ad403a83370056003414e83b9080a4034229802b001a00f404b806306a600b41b083850f9e35746af8037047e1164689403380560bfc80088ce801b03bc006402f919e0b5a00ac0630652233c009400d8096029c05a802b009a20040318145002a08cc049822f045200bc35185d72062) (ReplayFast.packedGroup 3 0x2400d8003005a00dc01c40098022002402781fc80070174007804f08a600f40014009802a004a001c7170012004401080230a9e00b41b7800d2242045401d8003009900360108011006a1e743b88785005a153c00c8031008a00ac01f80170076010c00e400980120034003801506fa00b401780378f3a1e1401b4009a2420454001803b000e0df400480158e9209d2004d1770029000e00180090029014e001822080a3000c0ef404f80a20052026d0c50029012e00181c08093000c0f0404784260052022c0030a85010e07280148083000c0df403f8006068a01dc015000609b201cc7cb002900de2688014806b)) (q (ReplayFast.packedGroup 2 0x44ea001c005005a153c007837d0016000c028804b0099000e08a813900060642005c717000a448400b80530032010420f804680131d1400040058002017400540038002186c0134001807a0174003800900ba003400787171d5a39ac0008025000a020c01940018006008418983ad003e006436b8000801b) (ReplayFast.packedGroup 1 0x2e8001007a001a000c05d00061d04000400380020c7c002814b0012000c01480491e9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28739 : (runProg 6 (evenMask 217) (s28739,get4 s28739 0) p28739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h103 h108 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z5240,Z1138,Z1138⟩,⟨(R u108 Z1849 108),Z5858,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7096,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4002 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5478 u124 124),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2048,Z6352,Z2048,Z2048⟩,⟨Z2850,Z7508,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z502 78),Z4506,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R Z6720 u4 4),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7680,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z926,(R Z4780 u72 72),Z926,Z926⟩,⟨(R u93 Z1581 93),Z5736,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R Z6843 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1169,Z5263,Z1169,Z1169⟩,⟨(R u109 Z1905 109),(R Z5996 u4 4),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2755,Z7148,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z282 78),Z4202,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1328,Z5504,Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z6449,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2878,Z7533,Z2878,Z2878⟩⟩,⟨⟨Z556,Z4584,Z556,Z556⟩,⟨Z1440,(R Z5647 u124 124),Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R Z6745 u4 4),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3176,Z7725,Z3176,Z3176⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4830 u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5763 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6887,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,Z5296,Z1192,Z1192⟩,⟨Z1963,Z6084,Z1963,Z1963⟩,⟨Z2777,Z7312,Z2777,Z2777⟩⟩,⟨⟨Z321,Z4322,Z321,Z321⟩,⟨Z1355,(R Z5543 u103 103),Z1355,Z1355⟩,⟨Z2172,Z6528,Z2172,Z2172⟩,⟨Z2942,Z7569,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4644 u103 103),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1492 93),(R Z5685 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),(R Z6797 u4 4),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4857 u72 72),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1755,(R Z5794 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6959,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3852,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1209,(R Z5440 u124 124),Z1209,Z1209⟩,⟨Z2001,Z6164,Z2001,Z2001⟩,⟨Z2820,Z7351,Z2820,Z2820⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4422,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨(R u108 Z2222 108),Z6616,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z2994 u124 124),Z7635,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4697 u124 124),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5715,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6823 u4 4),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3317⟩,⟨⟨Z1117,(R Z4894 u72 72),Z1117,Z1117⟩,⟨Z1801,(R (R Z5825 u103 103) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2616 113),Z7054,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1144,Z5247,Z1144,Z1144⟩,⟨Z1854,(R Z5866 u124 124),Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z7108,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4018 u72 72) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5489,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2052,Z6372,Z2052,Z2052⟩,⟨(R u64 Z2854 64),Z7514,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z512,Z4535,Z512,Z512⟩,⟨(R u12 Z1419 12),Z5612,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2306 45),(R Z6726 u4 4),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3054,Z7697,Z3054,Z3054⟩⟩,⟨⟨(R Z931 u84 84),(R Z4802 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),Z5741,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z6848 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1175,Z5272,Z1175,Z1175⟩,⟨Z1930,(R Z6016 u4 4),Z1930,Z1930⟩,⟨Z2762,Z7203,Z2762,Z2762⟩⟩,⟨⟨Z292,Z4228,Z292,Z292⟩,⟨Z1335,Z5517,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6464,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u128 128),Z7537,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4599,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5655 u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R Z6758 u4 4),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),Z7789,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u20 Z990 20),(R Z4836 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5774,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6921,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z5301,Z1197,Z1197⟩,⟨Z1969,Z6108,Z1969,Z1969⟩,⟨Z2781,Z7320,Z2781,Z2781⟩⟩,⟨⟨Z340,Z4352,Z340,Z340⟩,⟨Z1359,(R Z5551 u103 103),Z1359,Z1359⟩,⟨(R u108 Z2178 108),Z6552,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2958,Z7575,Z2958,Z2958⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4656,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5698,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6802 u4 4),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u93 Z1076 93),(R Z4872 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,(R Z5804 u124 124),Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6976,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1214 20),Z5455,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2032,Z6200,Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u127 127),Z7489,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4452,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1394,Z5577,Z1394,Z1394⟩,⟨Z2230,Z6660,Z2230,Z2230⟩,⟨(R Z2998 u124 124),Z7640,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4702,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5721,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2491 49),(R Z6827 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩,⟨⟨Z1122,(R Z4899 u72 72),Z1122,Z1122⟩,⟨(R Z1814 u103 103),(R Z5830 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u20 Z2635 20),Z7060,(R u20 Z2635 20),(R u20 Z2635 20)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,Z5254,Z1148,Z1148⟩,⟨Z1860,(R Z5960 u4 4),Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7114,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z251,(R Z4034 u72 72),Z251,Z251⟩,⟨(R u93 Z1292 93),Z5494,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6408,Z2067,Z2067⟩,⟨Z2859,Z7522,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z518 12),(R Z4542 u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u20 Z1424 20),(R Z5627 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2316 109),(R Z6735 u4 4),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3065 64),Z7706,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z936,(R Z4816 u72 72),Z936,Z936⟩,⟨(R u80 Z1638 80),(R Z5747 u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2517 113),(R Z6857 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,Z5280,Z1180,Z1180⟩,⟨Z1941,Z6036,Z1941,Z1941⟩,⟨Z2769,Z7207,Z2769,Z2769⟩⟩,⟨⟨Z303,Z4238,Z303,Z303⟩,⟨Z1344,(R Z5524 u103 103),Z1344,Z1344⟩,⟨Z2154,Z6484,Z2154,Z2154⟩,⟨(R Z2891 u128 128),Z7543,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z564,Z4616,Z564,Z564⟩,⟨(R u29 Z1477 29),Z5659,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z6769 u4 4),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7808,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u20 Z996 20),(R Z4849 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1733,Z5781,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6949,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R Z5307 u124 124),Z1201,Z1201⟩,⟨Z1974,Z6128,Z1974,Z1974⟩,⟨Z2787,Z7335,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4374,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1380,(R Z5559 u103 103),Z1380,Z1380⟩,⟨Z2206,Z6572,Z2206,Z2206⟩,⟨Z2967,Z7586,Z2967,Z2967⟩⟩,⟨⟨(R Z746 u16 16),Z4675,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5703,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6810 u4 4),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R u64 Z3277 64)⟩,⟨⟨Z1091,(R (R Z4879 u72 72) u103 103),Z1091,Z1091⟩,⟨Z1770,Z5809,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6987,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3575⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3877,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1219 20),Z5459,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2037,Z6220,Z2037,Z2037⟩,⟨Z2841,Z7493,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5582,Z1406,Z1406⟩,⟨(R u108 Z2270 108),Z6680,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3009,Z7654,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4711 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5726 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2499 49),(R Z6833 u4 4),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3335⟩,⟨⟨Z1128,Z5218,Z1128,Z1128⟩,⟨Z1819,(R Z5844 u124 124),Z1819,Z1819⟩,⟨(R u20 Z2647 20),Z7085,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z5259,Z1155,Z1155⟩,⟨(R u108 Z1864 108),(R Z5980 u4 4),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2742,Z7122,Z2742,Z2742⟩⟩,⟨⟨(R Z269 u14 14),(R Z4042 u72 72),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1321,Z5499,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z6428,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2870,Z7527,Z2870,Z2870⟩⟩,⟨⟨Z550,Z4548,Z550,Z550⟩,⟨(R u12 Z1429 12),(R Z5640 u124 124),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2325 109),(R Z6740 u4 4),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7710,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,(R Z4821 u72 72),Z980,Z980⟩,⟨(R u80 Z1649 80),Z5756,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2521 113),(R Z6861 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R (R Z5289 u103 103) u124 124),Z1184,Z1184⟩,⟨Z1956,Z6064,Z1956,Z1956⟩,⟨Z2773,Z7307,Z2773,Z2773⟩⟩,⟨⟨Z310,Z4246,Z310,Z310⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨(R Z2160 u44 44),Z6512,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2927 113),Z7555,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R Z4639 u103 103) u124 124),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5677 u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6793 u4 4),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7835,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4853 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1737,(R Z5790 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6954,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1205,Z5426,Z1205,Z1205⟩,⟨Z1984,Z6148,Z1984,Z1984⟩,⟨(R u63 Z2801 63),Z7344,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z356,Z4404,Z356,Z356⟩,⟨Z1384,(R (R Z5563 u103 103) u124 124),Z1384,Z1384⟩,⟨(R Z2212 u44 44),Z6592,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2989,Z7609,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z756 80),(R Z4684 u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z5710,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6818 u4 4),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,(R u64 Z3281 64)⟩,⟨⟨Z1108,(R (R Z4886 u72 72) u124 124),Z1108,Z1108⟩,⟨Z1788,(R (R Z5820 u103 103) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z7004,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z3982 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1231,Z5468,Z1231,Z1231⟩,⟨Z2043,Z6256,Z2043,Z2043⟩,⟨Z2846,Z7502,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z463 12),Z4494,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1410,(R Z5595 u124 124),Z1410,Z1410⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R Z6713 u4 4),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3041,Z7663,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5730 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z6837 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3375⟩,⟨⟨Z1134,Z5230,Z1134,Z1134⟩,⟨Z1845,(R Z5850 u124 124),Z1845,Z1845⟩,⟨Z2666,Z7090,Z2666,Z2666⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1140,Z5242,Z1140,Z1140⟩,⟨Z1851,(R Z5860 u124 124),Z1851,Z1851⟩,⟨(R (R Z2679 u84 84) u124 124),Z7099,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4006 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5483 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2049,Z6360,Z2049,Z2049⟩,⟨(R u64 Z2851 64),Z7510,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4515,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u20 Z1415 20),Z5604,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2299 45),(R Z6721 u4 4),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),Z7683,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z927,(R (R Z4781 u72 72) u124 124),Z927,Z927⟩,⟨(R u93 Z1582 93),Z5738,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R Z6844 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,Z5264,Z1170,Z1170⟩,⟨(R u109 Z1906 109),(R Z6000 u4 4),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z7165,Z2756,Z2756⟩⟩,⟨⟨Z283,Z4206,Z283,Z283⟩,⟨Z1329,(R Z5506 u124 124),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6452,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2879,Z7534,Z2879,Z2879⟩⟩,⟨⟨Z557,(R Z4592 u103 103),Z557,Z557⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5650 u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),(R Z6746 u4 4),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3183 u61 61),Z7754,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4831 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5764 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6890,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5298,Z1193,Z1193⟩,⟨Z1966,Z6088,Z1966,Z1966⟩,⟨Z2778,Z7314,Z2778,Z2778⟩⟩,⟨⟨Z322,Z4326,Z322,Z322⟩,⟨Z1356,Z5544,Z1356,Z1356⟩,⟨(R u108 Z2174 108),Z6536,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2946,Z7570,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4651,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6798 u4 4),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z1042,(R Z4863 u72 72),Z1042,Z1042⟩,⟨Z1757,(R Z5799 u124 124),Z1757,Z1757⟩,⟨(R u49 Z2577 49),Z6966,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1211,Z5449,Z1211,Z1211⟩,⟨Z2002,Z6180,Z2002,Z2002⟩,⟨(R (R Z2834 u103 103) u127 127),Z7371,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z4442,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1391,Z5573,Z1391,Z1391⟩,⟨(R u108 Z2223 108),Z6620,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2995 u124 124),Z7637,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4698 u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1533 93),(R Z5717 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6824 u4 4),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3318⟩,⟨⟨Z1118,(R (R Z4895 u72 72) u124 124),Z1118,Z1118⟩,⟨Z1811,(R Z5826 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2617 113),Z7055,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1145,Z5249,Z1145,Z1145⟩,⟨(R u108 Z1855 108),(R Z5869 u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2713 113),Z7109,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4030 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),Z5490,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2053,Z6384,Z2053,Z2053⟩,⟨Z2856,Z7516,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z513 12),Z4536,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5620,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6729 u4 4),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 Z3057 64),Z7699,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4808 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,Z5743,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R Z6850 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(R Z5274 u124 124),Z1177,Z1177⟩,⟨Z1936,(R Z6020 u4 4),Z1936,Z1936⟩,⟨Z2763,Z7204,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z293 78),Z4234,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1336,(R Z5518 u124 124),Z1336,Z1336⟩,⟨Z2133,Z6472,Z2133,Z2133⟩,⟨(R Z2888 u128 128),Z7540,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4608,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5656,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2357 109),(R Z6761 u4 4),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3207 u128 128),Z7803,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4841 u72 72) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5777,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6946,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,Z5303,Z1198,Z1198⟩,⟨Z1971,Z6116,Z1971,Z1971⟩,⟨Z2782,Z7321,Z2782,Z2782⟩⟩,⟨⟨Z343,(R Z4358 u124 124),Z343,Z343⟩,⟨Z1360,Z5554,Z1360,Z1360⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨Z2959,Z7576,Z2959,Z2959⟩⟩,⟨⟨Z724,(R Z4662 u124 124),Z724,Z724⟩,⟨(R u29 Z1501 29),(R Z5699 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R Z6806 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u93 Z1077 93),(R (R Z4873 u72 72) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5805,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6982,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,(R Z5456 u103 103),Z1215,Z1215⟩,⟨Z2033,Z6204,Z2033,Z2033⟩,⟨(R (R Z2838 u103 103) u127 127),Z7490,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨Z1395,(R Z5578 u124 124),Z1395,Z1395⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨Z2999,Z7641,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4703,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5722 u124 124),Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R Z6829 u4 4),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3326⟩,⟨⟨Z1124,(R (R Z4901 u72 72) u124 124),Z1124,Z1124⟩,⟨Z1815,(R (R Z5832 u103 103) u124 124),Z1815,Z1815⟩,⟨(R u20 Z2643 20),Z7082,(R u20 Z2643 20),(R u20 Z2643 20)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1149,(R Z5255 u124 124),Z1149,Z1149⟩,⟨(R u108 Z1861 108),(R Z5964 u4 4),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2726 113),Z7116,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z257,(R (R Z4038 u72 72) u124 124),Z257,Z257⟩,⟨(R u93 Z1293 93),Z5495,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z6412,Z2068,Z2068⟩,⟨(R u64 Z2860 64),Z7523,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4543 u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),(R (R Z5629 u103 103) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2320 109),(R Z6736 u4 4),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7707,Z3067,Z3067⟩⟩,⟨⟨(R u20 Z941 20),(R Z4817 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u80 Z1640 80),Z5748,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2518 113),(R Z6858 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,(R Z5282 u124 124),Z1181,Z1181⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨Z2770,Z7209,Z2770,Z2770⟩⟩,⟨⟨Z307,(R Z4242 u124 124),Z307,Z307⟩,⟨Z1345,Z5526,Z1345,Z1345⟩,⟨Z2156,Z6496,Z2156,Z2156⟩,⟨(R Z2892 u128 128),Z7544,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4624 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5660 u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2361 109),(R Z6770 u4 4),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 Z3228 63),Z7810,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u20 Z998 20),(R Z4850 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1734,(R Z5783 u124 124),Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1202 20),Z5308,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1975,Z6132,Z1975,Z1975⟩,⟨(R u63 Z2795 63),Z7337,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4390 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1381,(R Z5560 u103 103),Z1381,Z1381⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨Z2970,Z7591,Z2970,Z2970⟩⟩,⟨⟨(R Z747 u16 16),Z4679,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5705 u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R Z6812 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z1095,(R (R (R Z4880 u72 72) u103 103) u124 124),Z1095,Z1095⟩,⟨Z1782,(R Z5811 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z6989,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u20 Z1220 20),Z5460,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2038,Z6224,Z2038,Z2038⟩,⟨Z2843,Z7495,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4478,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5584 u124 124),Z1407,Z1407⟩,⟨(R u108 Z2273 108),Z6684,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3011 63),Z7655,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4712 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5727 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2500 49),(R Z6834 u4 4),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3337⟩,⟨⟨Z1131,(R Z5219 u124 124),Z1131,Z1131⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨(R u20 Z2648 20),Z7086,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R Z5260 u103 103),Z1158,Z1158⟩,⟨Z1867,(R Z5984 u4 4),Z1867,Z1867⟩,⟨Z2743,Z7124,Z2743,Z2743⟩⟩,⟨⟨Z270,(R Z4043 u72 72),Z270,Z270⟩,⟨Z1322,(R Z5500 u124 124),Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),Z6432,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2872,Z7528,Z2872,Z2872⟩⟩,⟨⟨Z551,(R Z4560 u103 103),Z551,Z551⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5643,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6742 u4 4),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7719,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,(R Z4822 u72 72),Z981,Z981⟩,⟨(R Z1654 u128 128),Z5757,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2522,(R Z6870 u4 4),Z2522,Z2522⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,(R Z5290 u103 103),Z1186,Z1186⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨Z2774,Z7308,Z2774,Z2774⟩⟩,⟨⟨Z314,Z4247,Z314,Z314⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨(R Z2162 u44 44),Z6516,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2928 113),Z7559,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R Z4640 u103 103) u124 124),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5682 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6794 u4 4),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7838,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4854 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1749,(R Z5791 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z6955,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1206 20),Z5427,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1987,Z6152,Z1987,Z1987⟩,⟨(R u63 Z2807 63),Z7345,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z357,Z4406,Z357,Z357⟩,⟨Z1385,(R Z5564 u103 103),Z1385,Z1385⟩,⟨(R u108 Z2217 108),Z6596,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2990,Z7625,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z757 80),Z4686,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5712,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2435,(R Z6819 u4 4),Z2435,Z2435⟩,(R u64 Z3282 64)⟩,⟨⟨Z1111,(R Z4887 u72 72),Z1111,Z1111⟩,⟨Z1789,(R Z5821 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z7022,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z3990 u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1236,(R Z5470 u124 124),Z1236,Z1236⟩,⟨Z2044,Z6264,Z2044,Z2044⟩,⟨Z2847,Z7503,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z475 12),Z4496,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1411,Z5598,Z1411,Z1411⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z6717 u4 4),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3045,Z7665,Z3045,Z3045⟩⟩,⟨⟨Z883,(R Z4772 u72 72),Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5733,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6839 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨Z1135,Z5231,Z1135,Z1135⟩,⟨(R u108 Z1846 108),(R Z5854 u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2675 u124 124),Z7091,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1142,(R Z5244 u124 124),Z1142,Z1142⟩,⟨(R u108 Z1852 108),(R Z5863 u124 124),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7103,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4007 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5484 u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2050,Z6364,Z2050,Z2050⟩,⟨Z2852,Z7512,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z504 78),(R Z4523 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u12 Z1416 12),(R Z5605 u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2301 45),(R Z6723 u4 4),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7689,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z928,(R Z4782 u72 72),Z928,Z928⟩,⟨(R u93 Z1590 93),Z5739,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z6845 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,(R Z5265 u124 124),Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z6008 u4 4),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z7174,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z290 78),Z4211,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1330,Z5512,Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6456,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,Z7535,Z2882,Z2882⟩⟩,⟨⟨Z558,Z4593,Z558,Z558⟩,⟨(R (R Z1462 u76 76) u124 124),Z5653,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R Z6752 u4 4),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z7755,Z3202,Z3202⟩⟩,⟨⟨(R Z986 u84 84),(R Z4833 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5765 u103 103) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6903,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z5299,Z1195,Z1195⟩,⟨Z1967,Z6092,Z1967,Z1967⟩,⟨Z2779,Z7315,Z2779,Z2779⟩⟩,⟨⟨Z323,Z4344,Z323,Z323⟩,⟨Z1357,Z5546,Z1357,Z1357⟩,⟨(R u108 Z2176 108),Z6540,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2947,Z7572,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4654,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1495 93),Z5694,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6800 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4865 u72 72) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z6971,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1212 20),(R Z5451 u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨(R Z2835 u127 127),Z7390,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z377 u16 16),Z4450,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1392,(R Z5574 u124 124),Z1392,Z1392⟩,⟨(R u108 Z2224 108),Z6624,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2996 u124 124),Z7638,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4699 u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5719,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6825 u4 4),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3319⟩,⟨⟨Z1119,(R Z4896 u72 72),Z1119,Z1119⟩,⟨(R Z1812 u103 103),(R Z5828 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,Z7056,Z2626,Z2626⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R Z5250 u103 103),Z1146,Z1146⟩,⟨(R u108 Z1858 108),Z5922,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2714 113),Z7110,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,(R Z4031 u72 72),Z247,Z247⟩,⟨(R u93 Z1286 93),(R Z5491 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2055,Z6392,Z2055,Z2055⟩,⟨(R u64 Z2857 64),Z7517,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z516 12),Z4538,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u20 Z1422 20),Z5621,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2314 109),(R Z6731 u4 4),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3061,Z7701,Z3061,Z3061⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4810 u72 72) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5744 u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2515 113),(R Z6852 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z1178,(R Z5277 u103 103),Z1178,Z1178⟩,⟨Z1937,(R Z6024 u4 4),Z1937,Z1937⟩,⟨Z2764,Z7205,Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),Z4235,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,Z5519,Z1337,Z1337⟩,⟨Z2136,Z6476,Z2136,Z2136⟩,⟨Z2889,Z7541,Z2889,Z2889⟩⟩,⟨⟨(R Z562 u76 76),(R Z4611 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),Z5657,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),(R Z6766 u4 4),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),Z7804,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z993 20),(R Z4844 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6947,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3508⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨Z1199,(R Z5304 u124 124),Z1199,Z1199⟩,⟨Z1972,Z6120,Z1972,Z1972⟩,⟨Z2783,Z7330,Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),Z4362,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,Z5555,Z1368,Z1368⟩,⟨Z2187,Z6560,Z2187,Z2187⟩,⟨Z2962,Z7580,Z2962,Z2962⟩⟩,⟨⟨Z741,Z4666,Z741,Z741⟩,⟨(R u29 Z1502 29),Z5700,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6807 u4 4),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u93 Z1082 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5807,Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6984,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1217,Z5457,Z1217,Z1217⟩,⟨Z2034,Z6212,Z2034,Z2034⟩,⟨(R (R Z2839 u103 103) u127 127),Z7491,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4458 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z5579,Z1396,Z1396⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨(R u63 Z3005 63),Z7646,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R Z6830 u4 4),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3327⟩,⟨⟨Z1125,Z5211,Z1125,Z1125⟩,⟨(R Z1817 u103 103),(R Z5833 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u20 Z2644 20),Z7083,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,Z5256,Z1151,Z1151⟩,⟨(R u108 Z1862 108),(R Z5968 u4 4),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,Z7119,Z2731,Z2731⟩⟩,⟨⟨Z259,(R (R Z4039 u72 72) u124 124),Z259,Z259⟩,⟨Z1304,(R Z5496 u124 124),Z1304,Z1304⟩,⟨Z2070,Z6416,Z2070,Z2070⟩,⟨Z2867,Z7525,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),(R Z4544 u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5633,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2322 109),(R Z6737 u4 4),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3070 64),Z7708,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z962,(R (R Z4818 u72 72) u103 103),Z962,Z962⟩,⟨(R u80 Z1644 80),(R Z5750 u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2519 113),(R Z6859 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z5287 u103 103),Z1182,Z1182⟩,⟨Z1948,Z6056,Z1948,Z1948⟩,⟨Z2771,Z7215,Z2771,Z2771⟩⟩,⟨⟨Z308,(R Z4243 u124 124),Z308,Z308⟩,⟨Z1346,Z5527,Z1346,Z1346⟩,⟨(R Z2157 u44 44),Z6500,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2895 49),Z7552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4627 u103 103),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1484 93),Z5674,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6771 u4 4),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u63 Z3229 63),Z7813,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4851 u72 72) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1735,Z5784,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6951,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,(R Z5310 u124 124),Z1203,Z1203⟩,⟨Z1976,Z6136,Z1976,Z1976⟩,⟨(R u63 Z2796 63),Z7341,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4392 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1382,(R Z5561 u103 103),Z1382,Z1382⟩,⟨(R Z2210 u44 44),Z6584,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2978,Z7606,Z2978,Z2978⟩⟩,⟨⟨(R Z748 u16 16),(R Z4682 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5708,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R Z6813 u4 4),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z1096,(R (R Z4881 u72 72) u103 103),Z1096,Z1096⟩,⟨Z1783,Z5812,Z1783,Z1783⟩,⟨(R u113 Z2604 113),Z6990,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3884,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1221,(R Z5461 u124 124),Z1221,Z1221⟩,⟨Z2039,Z6244,Z2039,Z2039⟩,⟨Z2844,Z7499,Z2844,Z2844⟩⟩,⟨⟨(R Z455 u77 77),Z4486,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1408,Z5587,Z1408,Z1408⟩,⟨(R u108 Z2279 108),Z6692,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u63 Z3018 63),Z7661,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4714,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5728 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),(R Z6835 u4 4),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3339⟩,⟨⟨Z1132,Z5224,Z1132,Z1132⟩,⟨Z1824,(R Z5847 u124 124),Z1824,Z1824⟩,⟨Z2649,Z7087,Z2649,Z2649⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z5261,Z1160,Z1160⟩,⟨Z1871,(R Z5988 u4 4),Z1871,Z1871⟩,⟨Z2749,Z7125,Z2749,Z2749⟩⟩,⟨⟨(R Z272 u14 14),Z4194,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1323,Z5501,Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z6436,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2873,Z7529,Z2873,Z2873⟩⟩,⟨⟨Z554,Z4571,Z554,Z554⟩,⟨(R u12 Z1432 12),(R Z5644 u124 124),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2330 45),(R Z6743 u4 4),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,Z7721,Z3158,Z3158⟩⟩,⟨⟨Z982,(R (R Z4823 u72 72) u124 124),Z982,Z982⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5758 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6871 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z5293,Z1187,Z1187⟩,⟨Z1960,Z6072,Z1960,Z1960⟩,⟨Z2775,Z7310,Z2775,Z2775⟩⟩,⟨⟨Z316,Z4314,Z316,Z316⟩,⟨Z1353,(R Z5539 u124 124),Z1353,Z1353⟩,⟨(R u108 Z2164 108),Z6520,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2933 113),Z7567,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4642 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5683 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R Z6795 u4 4),Z2382,Z2382⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7844,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R Z4855 u72 72),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1750,(R Z5792 u103 103),Z1750,Z1750⟩,⟨Z2574,Z6956,Z2574,Z2574⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1207 20),(R Z5428 u124 124),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z2810,Z7347,Z2810,Z2810⟩⟩,⟨⟨Z363,(R Z4410 u124 124),Z363,Z363⟩,⟨Z1388,Z5568,Z1388,Z1388⟩,⟨(R u108 Z2219 108),Z6608,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2991,Z7633,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4687,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1530 93),Z5713,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2449 64),(R Z6820 u4 4),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(R u64 Z3283 64)⟩,⟨⟨Z1114,(R Z4889 u72 72),Z1114,Z1114⟩,⟨Z1799,(R Z5823 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7029,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3994 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1242,Z5474,Z1242,Z1242⟩,⟨Z2045,Z6272,Z2045,Z2045⟩,⟨(R u64 Z2848 64),Z7504,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4498,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1412,(R Z5600 u103 103),Z1412,Z1412⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6718 u4 4),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7673,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4773 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5734,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),(R Z6840 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨Z1136,(R Z5232 u124 124),Z1136,Z1136⟩,⟨Z1847,Z5855,Z1847,Z1847⟩,⟨(R (R Z2676 u84 84) u124 124),Z7093,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1143,Z5245,Z1143,Z1143⟩,⟨(R u108 Z1853 108),Z5864,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2682 49),Z7107,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4017 u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5485 u103 103) u124 124),Z1254,Z1254⟩,⟨Z2051,Z6369,Z2051,Z2051⟩,⟨Z2853,Z7513,Z2853,Z2853⟩⟩,⟨⟨(R Z509 u76 76),Z4531,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1417,Z5606,Z1417,Z1417⟩,⟨(R u45 Z2303 45),(R Z6725 u4 4),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3053 64),Z7692,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4799 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),(R Z5740 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R Z6846 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1173,Z5266,Z1173,Z1173⟩,⟨Z1924,(R Z6012 u4 4),Z1924,Z1924⟩,⟨Z2760,Z7202,Z2760,Z2760⟩⟩,⟨⟨(R u78 Z291 78),(R Z4222 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1333,Z5516,Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z6460,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2885,Z7536,Z2885,Z2885⟩⟩,⟨⟨(R Z559 u76 76),Z4596,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5654,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R Z6756 u4 4),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u128 128),Z7761,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z988,(R (R Z4835 u72 72) u124 124),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5766 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6918,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,(R Z5300 u124 124),Z1196,Z1196⟩,⟨Z1968,Z6096,Z1968,Z1968⟩,⟨Z2780,Z7318,Z2780,Z2780⟩⟩,⟨⟨Z325,Z4350,Z325,Z325⟩,⟨Z1358,Z5547,Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z6548,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2952,Z7574,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4655,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u93 Z1497 93),Z5696,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),(R Z6801 u4 4),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u93 Z1070 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5802,Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z6973,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1213 20),Z5454,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2031,Z6192,Z2031,Z2031⟩,⟨(R Z2836 u103 103),Z7393,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4451,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1393,Z5575,Z1393,Z1393⟩,⟨(R u108 Z2225 108),Z6656,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2997,Z7639,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4700 u124 124),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1535 93),Z5720,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z6826 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3320⟩,⟨⟨Z1121,(R (R Z4898 u72 72) u124 124),Z1121,Z1121⟩,⟨(R Z1813 u103 103),(R (R Z5829 u103 103) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,Z7057,Z2628,Z2628⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,Z5253,Z1147,Z1147⟩,⟨(R u108 Z1859 108),(R Z5956 u4 4),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2719 113),Z7112,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z250,(R Z4032 u72 72),Z250,Z250⟩,⟨(R u93 Z1287 93),Z5492,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,Z6404,Z2056,Z2056⟩,⟨(R u64 Z2858 64),Z7520,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z517 12),Z4540,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u12 Z1423 12),(R Z5622 u124 124),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2315 109),(R Z6734 u4 4),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3063 64),Z7703,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z934,(R Z4815 u72 72),Z934,Z934⟩,⟨(R Z1627 u16 16),Z5745,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2516 113),(R Z6853 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1179,Z5279,Z1179,Z1179⟩,⟨Z1940,Z6032,Z1940,Z1940⟩,⟨Z2768,Z7206,Z2768,Z2768⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1343,Z5523,Z1343,Z1343⟩,⟨Z2145,Z6480,Z2145,Z2145⟩,⟨(R Z2890 u128 128),Z7542,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4612 u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),Z5658,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6768 u4 4),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3209,Z7805,Z3209,Z3209⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4846 u72 72) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1723,(R Z5780 u124 124),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6948,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z5305,Z1200,Z1200⟩,⟨Z1973,Z6124,Z1973,Z1973⟩,⟨Z2785,Z7332,Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4370,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1370,(R Z5556 u124 124),Z1370,Z1370⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨Z2965,Z7582,Z2965,Z2965⟩⟩,⟨⟨(R Z745 u16 16),Z4668,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5702 u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),(R Z6809 u4 4),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u93 Z1083 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,(R Z5808 u124 124),Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6986,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u20 Z1218 20),Z5458,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2036,Z6216,Z2036,Z2036⟩,⟨Z2840,Z7492,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),Z4462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R Z5581 u124 124),Z1400,Z1400⟩,⟨(R u108 Z2269 108),Z6676,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3006 63),Z7648,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4710 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5725 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),(R Z6831 u4 4),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3333⟩,⟨⟨Z1127,Z5217,Z1127,Z1127⟩,⟨Z1818,(R (R Z5835 u103 103) u124 124),Z1818,Z1818⟩,⟨(R u20 Z2646 20),Z7084,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,Z5258,Z1154,Z1154⟩,⟨Z1863,(R Z5976 u4 4),Z1863,Z1863⟩,⟨Z2734,Z7120,Z2734,Z2734⟩⟩,⟨⟨Z263,(R (R Z4040 u72 72) u124 124),Z263,Z263⟩,⟨Z1307,Z5497,Z1307,Z1307⟩,⟨Z2073,Z6420,Z2073,Z2073⟩,⟨Z2869,Z7526,Z2869,Z2869⟩⟩,⟨⟨Z531,Z4546,Z531,Z531⟩,⟨(R u20 Z1428 20),Z5638,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2323 109),(R Z6739 u4 4),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7709,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,(R Z4819 u72 72),Z979,Z979⟩,⟨(R u80 Z1646 80),(R Z5753 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2520 113),(R Z6860 u4 4),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,(R Z5288 u103 103),Z1183,Z1183⟩,⟨Z1954,Z6060,Z1954,Z1954⟩,⟨Z2772,Z7285,Z2772,Z2772⟩⟩,⟨⟨Z309,(R Z4244 u124 124),Z309,Z309⟩,⟨Z1347,(R Z5534 u103 103),Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6504,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),Z7553,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R Z4631 u103 103),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5675,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R Z6777 u4 4),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7833,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4852 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1736,(R Z5786 u124 124),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6953,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1204,Z5420,Z1204,Z1204⟩,⟨Z1983,Z6140,Z1983,Z1983⟩,⟨Z2797,Z7343,Z2797,Z2797⟩⟩,⟨⟨(R Z352 u103 103),Z4396,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1383,(R Z5562 u103 103),Z1383,Z1383⟩,⟨(R Z2211 u44 44),Z6588,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2979,Z7608,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z755 80),(R Z4683 u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),(R Z5709 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z6814 u4 4),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z1107,(R Z4884 u72 72),Z1107,Z1107⟩,⟨Z1786,(R Z5814 u124 124),Z1786,Z1786⟩,⟨(R u113 Z2605 113),Z6993,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3885,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1229,Z5462,Z1229,Z1229⟩,⟨Z2040,Z6252,Z2040,Z2040⟩,⟨(R u64 Z2845 64),Z7501,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨Z1409,Z5593,Z1409,Z1409⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6696,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3023,Z7662,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4722 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5729 u103 103) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2503 49),(R Z6836 u4 4),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3373⟩,⟨⟨Z1133,Z5225,Z1133,Z1133⟩,⟨Z1830,Z5848,Z1830,Z1830⟩,⟨Z2660,Z7089,Z2660,Z2660⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R Z5992 u4 4),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z7126,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z281 78),Z4198,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1327,(R Z5503 u124 124),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z6440,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2876,Z7531,Z2876,Z2876⟩⟩,⟨⟨Z555,(R Z4579 u124 124),Z555,Z555⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5645,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2331 45),(R Z6744 u4 4),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3169 64),Z7724,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4824 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5759,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6876 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1190,(R Z5295 u124 124),Z1190,Z1190⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨Z2776,Z7311,Z2776,Z2776⟩⟩,⟨⟨Z320,Z4318,Z320,Z320⟩,⟨Z1354,Z5540,Z1354,Z1354⟩,⟨(R u108 Z2165 108),Z6524,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2934 113),Z7568,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4643 u103 103),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5684 u103 103) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z6796 u4 4),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R (R Z4856 u72 72) u124 124),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1751,(R (R Z5793 u103 103) u124 124),Z1751,Z1751⟩,⟨Z2575,Z6957,Z2575,Z2575⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1208 20),Z5438,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1999,Z6160,Z1999,Z1999⟩,⟨Z2817,Z7350,Z2817,Z2817⟩⟩,⟨⟨Z369,Z4414,Z369,Z369⟩,⟨Z1389,Z5570,Z1389,Z1389⟩,⟨(R u108 Z2220 108),Z6612,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2993 u124 124),Z7634,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z776 u77 77),Z4696,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),(R Z5714 u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6821 u4 4),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u64 Z3284 64)⟩,⟨⟨Z1116,(R (R Z4891 u72 72) u124 124),Z1116,Z1116⟩,⟨Z1800,(R Z5824 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7039,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3998 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5476,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2046,Z6280,Z2046,Z2046⟩,⟨(R u64 Z2849 64),Z7506,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4502 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1413,Z5601,Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R Z6719 u4 4),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7674,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z908,(R Z4779 u72 72),Z908,Z908⟩,⟨(R u93 Z1580 93),(R Z5735 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R Z6842 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3392⟩,⟨⟨Z1137,Z5233,Z1137,Z1137⟩,⟨Z1848,(R Z5857 u124 124),Z1848,Z1848⟩,⟨(R Z2677 u84 84),Z7095,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28739 ok28739)
