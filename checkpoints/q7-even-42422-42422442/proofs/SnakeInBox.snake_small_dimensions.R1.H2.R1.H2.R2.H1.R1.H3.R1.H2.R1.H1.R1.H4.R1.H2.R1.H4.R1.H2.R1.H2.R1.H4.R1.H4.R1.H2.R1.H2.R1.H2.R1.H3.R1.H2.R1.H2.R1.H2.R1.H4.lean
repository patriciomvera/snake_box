import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s31270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 7822284264148849655836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 16845930564) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 135255903092846) (lf 1876069) (lf 1876069))) (node (node (lf 13490004103) (lf 3195253) (lf 13490004103) (lf 13490004103)) (node (lf 97318390243469) (lf 8264961094718503436332) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1130531062973005892) (lf 57729259986953) (lf 57729259986953)) (lf 62129722466349)) (node (node (lf 29139004465157) (lf 810743601377476654) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 112162400469046) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 127552744914956) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 10268893333) (lf 7084252369413516525592) (lf 10268893333) (lf 10268893333)) (node (lf 12416639129) (lf 10403020812) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 6125057705276382412822) (lf 1810587) (lf 1810587)) (lf 17248821441))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 15637733541) (lf 8855446047466539712540) (lf 15637733541) (lf 15637733541)) (node (lf 869299194305118384) (lf 17180917787) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 9445525689442251440164) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167751181) (lf 3539327) (lf 5167751181) (lf 5167751181)) (node (lf 91276186993368266130636814) (lf 131952938975276) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 1130537662727225452) (lf 1663051) (lf 1663051)) (lf 1080994217999302828)) (node (node (lf 117110136283269) (lf 878307492667850806) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 117660629778496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 6493929531958414721038) (lf 16443482325) (lf 16443482325)) (lf 1103514964915290292)) (node (node (lf 10478164998020038606868) (lf 7084333434206809341976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 738675560569667598) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 8560172038198548529174) (lf 6241820701) (lf 6241820701)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 15637880969) (lf 8264952079822667284510) (lf 15637880969) (lf 15637880969)) (node (lf 97926681079912863791333380) (lf 1130500274633703462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 9445525690541763067942) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080497671) (lf 10201096216) (lf 2080497671) (lf 2080497671)) (node (lf 8781442908838841073806) (lf 116559910174766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 8707538817509052563464) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946281)) (node (node (lf 87421443301523) (lf 13087801408) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508531) (lf 131955086458956) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134423) (lf 7231862345302922264590) (lf 14430134423) (lf 14430134423)) (lf 2023669)) (node (node (lf 855771350710796430) (lf 7822338305145354944536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056371) (lf 1130504671472320532) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 135251071254566) (lf 15101321375) (lf 15101321375)) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 1044931880975925296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145189) (lf 7305793459875714990136) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288440841) (lf 864780749256523806) (lf 3288440841) (lf 3288440841)) (node (lf 106114751783085) (lf 109963242962996) (lf 106114751783085) (lf 106114751783085)) (node (lf 130855441318030) (lf 7231952413996934955016) (lf 130855441318030) (lf 130855441318030)) (lf 141303419363561)) (node (node (lf 7895918115861830975622) (lf 14228414548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1130493675550572552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295834777) (lf 6125057704176870785044) (lf 14295834777) (lf 14295834777)) (lf 2056435)) (node (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 1130534358420930582) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 135252279214136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7527172387765978988572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 15570108443) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 140753998184566) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 8855301941074556616748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028745) (lf 1153059506470518852) (lf 7047028745) (lf 7047028745)) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 11677319203) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 8855446061760190873654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 135249326424076) (lf 16309182611) (lf 16309182611)) (lf 64329148440629)) (node (node (lf 828746454143238280) (lf 85772107743256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 1130500272888872972) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 7305649325995941199894) (lf 1826971) (lf 1826971)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 6641602572536254922782) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231119024) (lf 1130494776941264932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 8707691955289546227748) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 810731500307120152) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 8264961095818015064110) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 1153059509825962102) (lf 13758980235) (lf 13758980235)) (lf 7449960495)) (node (node (lf 7822230218758660702340) (lf 12215148598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 8855355999663247949896) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416725) (lf 101164599672846) (lf 16443416725) (lf 16443416725)) (lf 7986798679)) (node (node (lf 121506572181645) (lf 7084360455804573614104) (lf 121506572181645) (lf 121506572181645)) (node (lf 11584834534455200006170) (lf 882790748645785614) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832804045) (lf 107763145932836) (lf 14832804045) (lf 14832804045)) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279761125512) (lf 8264961087021922041886) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125907840344261) (lf 1130512369261789222) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 8707691961886615994416) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 900805692213452828) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 123156980039726) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 96766150443016) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129856913457)) (node (node (lf 118208171548823) (lf 963880284506996808) (lf 118208171548823) (lf 118208171548823)) (node (lf 30239992635415) (lf 123159530176596) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 9002749776382260445198) (lf 16577650839) (lf 16577650839)) (lf 2023657)) (node (node (lf 8191210140077751713934) (lf 8265105198911463276568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 1130534358286712852) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 127555160834096) (lf 1843297) (lf 1843297)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 123155906297886) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430052551) (lf 1130537658700693552) (lf 14430052551) (lf 14430052551)) (node (lf 1974505) (lf 9445777902016500924472) (lf 1974505) (lf 1974505))) (node (node (lf 1225005487863463944) (lf 1080950779504255006) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 132504104607919) (lf 8265096207105371308084) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583932489) (lf 8560172030501967134728) (lf 7583932489) (lf 7583932489)) (lf 132507057856689)) (node (node (lf 1253401) (lf 14362001443) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 1130504670667014152) (lf 31339772813337) (lf 31339772813337)) (node (lf 1646745) (lf 9002803822876323872788) (lf 1646745) (lf 1646745)) (lf 1720445434319454302)) (node (node (lf 10773348923200854310916) (lf 7822203199355556839452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 11007123492) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 135253084520516) (lf 1876163) (lf 1876163)) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 8265060165114212745244) (lf 12282290311) (lf 12282290311)) (node (lf 11806492703664705601592) (lf 16846258284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 1130534361642156102) (lf 15638012103) (lf 15638012103)) (lf 132507057823949)) (node (node (lf 86321931657349) (lf 819754099167117364) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864371) (lf 7822320312737077985344) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879364) (lf 7231862344203410636812) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1675403390463148084)) (node (node (lf 221195) (lf 6420241640352802766872) (lf 221195) (lf 221195)) (node (lf 12416622745) (lf 1130512367516958732) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 9002749780780306956310) (lf 2056395) (lf 2056395)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 7822194193255813709854) (lf 11879620745) (lf 11879620745)) (node (lf 614467) (lf 882795697320525860) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 9076680879959936892964) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 900803493190197272) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 8855301942174068244526) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 918839888039215168) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 117661166649416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 129751902421006) (lf 1761367) (lf 1761367)) (lf 16577880279)) (node (node (lf 990895282651873420) (lf 98966247473176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 1130533258372415502) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 130852890460196) (lf 1826911) (lf 1826911)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 8855301933377975222302) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311429) (lf 1130534359494672422) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282160193960349040712) (lf 9445561724836340236336) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 1080949679992627228) (lf 11745222791) (lf 11745222791)) (node (lf 4362477615) (lf 100067638165556) (lf 4362477615) (lf 4362477615)) (node (lf 16040681671) (lf 127552476479496) (lf 16040681671) (lf 16040681671)) (lf 7584194609)) (node (node (lf 100615985488019) (lf 954875276826345539) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761493) (lf 101165002326036) (lf 1761493) (lf 1761493)) (lf 17248985273)) (node (node (lf 352291) (lf 131951596797976) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 16845553686) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 135251742343216) (lf 140752589668572) (lf 140752589668572)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 8264925065921484406828) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 1130512370469748792) (lf 14430036103) (lf 14430036103)) (node (lf 7449960523) (lf 9076843028238220197958) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 8855446060660679245876) (lf 16174817457) (lf 16174817457)) (node (lf 925773) (lf 9076842994153359736840) (lf 925773) (lf 925773)) (lf 9445818464107210014896)) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937314840) (lf 1130533257969762312) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761883) (lf 91269531746326) (lf 761883) (lf 761883)) (lf 1720439936224313406)) (node (node (lf 15369347237) (lf 7527082315773431414812) (lf 15369347237) (lf 15369347237)) (node (lf 4228309023) (lf 11811553307) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 140750776959046) (lf 1892547) (lf 1892547)) (lf 3408175)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 8855392004271011168284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 16846323828) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 8560081973902582349860) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 8265105209906579554348) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 1130533264412213352) (lf 13490495625) (lf 13490495625)) (lf 1080994218402152652)) (node (node (lf 117110136316053) (lf 12080930868) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 7822338327135587500096) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416787) (lf 9445795892225754628108) (lf 16443416787) (lf 16443416787)) (lf 16443662517)) (node (node (lf 1269899) (lf 7822194189957278826520) (lf 1269899) (lf 1269899)) (node (lf 1515673) (lf 1130537656284774412) (lf 1515673) (lf 1515673)) (node (lf 6510321749) (lf 6789194535126662774806) (lf 6510321749) (lf 6510321749)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 7084333437505344225310) (lf 15637717129) (lf 15637717129)) (node (lf 1663171) (lf 1130531060825522212) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 8781695104366632828964) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707914) (lf 1008889885857701912) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384938639) (lf 109962840309806) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 6789077433839769534472) (lf 59928551661581) (lf 59928551661581)) (lf 16040943791)) (node (node (lf 47830836371475) (lf 1080969474624847936) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 8855392030659290234956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 140747018862606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577650871)) (node (node (lf 10551960965571011592206) (lf 8855301930079440338968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 10403086356) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 96768163708966) (lf 778327) (lf 778327)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1130504673351368752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621357445551800392) (lf 9003074054247129382960) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 122893) (lf 774708756708950046) (lf 122893) (lf 122893)) (node (lf 62126769446957) (lf 8265006135112823734324) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040648847) (lf 140746616209416) (lf 16040648847) (lf 16040648847)) (lf 8657969201)) (node (node (lf 118208171532423) (lf 13691543628) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 1130485978969063432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761481) (lf 129752305074196) (lf 1761481) (lf 1761481)) (lf 17248886969)) (node (node (lf 1400995) (lf 6420241642551826022428) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 1130511268676403222) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 127555697705016) (lf 876647) (lf 876647)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 8264952087519248678956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 1130537659237564472) (lf 57729259987013) (lf 57729259987013)) (lf 16040943787)) (node (node (lf 29139004465171) (lf 1080958479508570156) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 105565330604086) (lf 3557187603) (lf 3557187603)) (node (lf 925793) (lf 90169349013516) (lf 925793) (lf 925793)) (lf 1153054011597586608)) (node (node (lf 1261038683667218440) (lf 16107462768) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416639157) (lf 1130538755527983112) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 108861718052886) (lf 1827037) (lf 1827037)) (lf 8657838145)) (node (node (lf 125906229502117) (lf 7084369465202851627036) (lf 125906229502117) (lf 125906229502117)) (node (lf 516127) (lf 12349300792) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 140753058660456) (lf 1925283) (lf 1925283)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 7896071240443822080028) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292319) (lf 13288128539) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 140753461313646) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3277173) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577765) (lf 100067101294636) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 1130533261996294212) (lf 7047028805) (lf 7047028805)) (lf 59930162339885)) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 129751768203276) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 10268893321) (lf 7379400274593406222360) (lf 10268893321) (lf 10268893321)) (node (lf 1515703) (lf 16845471756) (lf 1515703) (lf 1515703)) (node (lf 1827027) (lf 6493992586751244533782) (lf 1827027) (lf 1827027)) (lf 141303419248833))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 123155772080156) (lf 12416589991) (lf 12416589991)) (node (lf 9445602264933595545776) (lf 17181139072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369543845) (lf 7231952429390097743908) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 702645109250031640) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 8264952088618760306734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12175328511995280900106) (lf 1130537662861443182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 900827140072210486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 8855446067257749012544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832803989) (lf 90169483231246) (lf 14832803989) (lf 14832803989)) (lf 2023543)) (node (node (lf 10478164998020038606860) (lf 8855220865286147522584) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 1130494775464869902) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 91270471270436) (lf 6241755165) (lf 6241755165)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 98966650126366) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115941660810297348) (lf 1130504672680280102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 9445561719338782097446) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239495) (lf 13087473688) (lf 3154239495) (lf 3154239495)) (node (lf 8781505959783715651726) (lf 8855401021365870575662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 9076473698983914684424) (lf 130306960629901) (lf 130306960629901)) (lf 7584211053)) (node (node (lf 100615582834835) (lf 918844280247222339) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 8265105231896812109908) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 7305649321597894688782) (lf 14967038151) (lf 14967038151)) (lf 17249001705)) (node (node (lf 999886538786652302) (lf 7896125281440327368728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 1130511268542185492) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 140748629475366) (lf 1827031) (lf 1827031)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 8265105202209998159902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 1130531061630828592) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175145189) (lf 8560172056890246201400) (lf 16175145189) (lf 16175145189))) (node (node (lf 106505) (lf 900806791725080606) (lf 106505) (lf 106505)) (node (lf 132503030849709) (lf 7822338320538517733428) (lf 132503030849709) (lf 132503030849709)) (node (lf 130856783528078) (lf 7305739390291907379208) (lf 130856783528078) (lf 130856783528078)) (lf 132507192074417)) (node (node (lf 7896026205551489900690) (lf 14227767363) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 1130494775062216712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745049) (lf 6493992585651732906004) (lf 1745049) (lf 1745049)) (lf 2056427)) (node (node (lf 55528357404677) (lf 8264916049926136627228) (lf 55528357404677) (lf 55528357404677)) (node (lf 12684992669) (lf 1130537656955863062) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 140749837434936) (lf 1892581) (lf 1892581)) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 7822320292945868685340) (lf 12282355879) (lf 12282355879)) (node (lf 70922862534705) (lf 15570526312) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852630117) (lf 6494001601647080685604) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3342711) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 105564659515436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 1044943975603830854) (lf 13490512069) (lf 13490512069)) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 11678277678) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 140746884644876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 64328208916533)) (node (node (lf 237595) (lf 6641539518842936737816) (lf 237595) (lf 237595)) (node (lf 12953526453) (lf 828739301008433164) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 8560027923010472411158) (lf 1728715) (lf 1728715)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 15637880999) (lf 7084324430306089467934) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620096901296) (lf 792723704772952100) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986815079) (lf 9445561718239270469668) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 819744752580083736) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510375) (lf 100067235512366) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925323) (lf 76974940848136) (lf 1925323) (lf 1925323)) (lf 7449927727)) (node (node (lf 7822230220957885309060) (lf 12214362166) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 112163608428616) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 107761669537806) (lf 121510330671253) (lf 121510330671253)) (lf 7986798647)) (node (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 1130511268139532302) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432230536) (lf 100066161770526) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713432342661) (lf 1044926383417786406) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 8781478938181588418608) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 918823944650850332) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622125) (lf 131953073193006) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 101164197019656) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 70926084186217)) (node (node (lf 100615582834823) (lf 13423108168) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633258007) (lf 131955623329876) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 9076536752677232869390) (lf 135804116066455) (lf 135804116066455)) (lf 2023609)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 1130537656821645332) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 129754184122416) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 131951999451166) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 1130538758212337712) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 9445804923614265196600) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 116560312827956) (lf 12953460909) (lf 12953460909)) (node (lf 630857) (lf 9076680864566774104072) (lf 630857) (lf 630857)) (lf 141303419347121)) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 1130511267736879112) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008923978503880856) (lf 9445525680646158417940) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1720445434319454270)) (node (node (lf 10773348927598900822020) (lf 8855220867485170778140) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 16845668388) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 140750642741316) (lf 1876131) (lf 1876131)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 112160655638556) (lf 15503646887) (lf 15503646887)) (node (lf 11806492703664705601584) (lf 15973179502) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6778560549) (lf 6789194542823244169252) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 1130537660177088582) (lf 13490512009) (lf 13490512009)) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 864790095440904244) (lf 99516339658901) (lf 99516339658901)) (node (lf 29140480991253) (lf 7896107289032050409536) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 7305649320498383061004) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13724904574675183108148)) (node (node (lf 1286299) (lf 6641602569237720039448) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 1130531059214909452) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 9076536757075279380502) (lf 1663131) (lf 1663131)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 8855211861385427648542) (lf 15637815461) (lf 15637815461)) (node (lf 680003) (lf 891802896575283236) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 8560181053094384680996) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907278172292) (lf 918823944382414872) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 105564793733166) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315497029) (lf 8559955857719852957704) (lf 7315497029) (lf 7315497029)) (lf 16175194343)) (node (node (lf 47830433718279) (lf 954868685058244672) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857885867424759956) (lf 123158724870216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 130851414065166) (lf 65426781003799) (lf 65426781003799)) (lf 16577880247)) (node (node (lf 8117414155484147122316) (lf 8264961083723387158552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 1130534357884059662) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 134151425392676) (lf 6510338135) (lf 6510338135)) (lf 3424537))) (node (node (node (lf 1543577607) (lf 3539291) (lf 1543577607) (lf 1543577607)) (node (lf 3020251147) (lf 105563719991326) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172896167502018) (lf 1130537658029604902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621357445551800420) (lf 9445615768031868780592) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745353871) (lf 10940022812) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446959) (lf 7379562419573154644020) (lf 62126769446959) (lf 62126769446959)) (node (lf 13624729743) (lf 129751499767816) (lf 13624729743) (lf 13624729743)) (lf 8657969257)) (node (node (lf 118208171532435) (lf 963882476215304259) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1130480481410842632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430150809) (lf 107762072190996) (lf 14430150809) (lf 14430150809)) (lf 2007273)) (node (node (lf 417827) (lf 7084261378811794538524) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 1130494776001740822) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 140749300564016) (lf 843877) (lf 843877)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 8855220876281263800364) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466154191170060422) (lf 1130531062167699512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960235)) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880044) (lf 123157382692916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096329) (lf 78074720927756) (lf 7584096329) (lf 7584096329)) (lf 1085498367919587504)) (node (node (lf 10330428896601853558792) (lf 15033720928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 1130534357481406472) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 96767089967126) (lf 778267) (lf 778267)) (lf 2105473)) (node (node (lf 12148056197) (lf 7822230220953321111580) (lf 12148056197) (lf 12148056197)) (node (lf 516151) (lf 11812429872) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 130857453863016) (lf 1892515) (lf 1892515)) (lf 3457327)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 116558702215196) (lf 11879637157) (lf 11879637157)) (node (lf 141300197744817) (lf 16509747227) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 8707655926492527198244) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005381) (lf 3441023) (lf 3020005381) (lf 3020005381)) (node (lf 61026184060943) (lf 117659287601196) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 1130534363923857512) (lf 128106595131529) (lf 128106595131529)) (lf 1080994218402152620)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916693) (lf 6051198666989325418510) (lf 14295916693) (lf 14295916693)) (lf 16443547861)) (node (node (lf 1286173) (lf 8264916047727113371672) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 1130538755796418572) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 9076590800270807924758) (lf 6510321741) (lf 6510321741)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 8264925058224903012382) (lf 12416589961) (lf 12416589961)) (node (lf 1728707) (lf 1130533259848810532) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 9076843009546522525732) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707908) (lf 1080953530968047640) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131404458745999) (lf 8265060175009817395246) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (lf 16040911023)) (node (node (lf 47832447049751) (lf 12885426211) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 6125057700878335901710) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1112522164304265398)) (node (node (lf 10551960982613777399830) (lf 105563317338136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 16845537300) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 101166210285606) (lf 6376054815) (lf 6376054815)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 7822338308443889827870) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 882802294390292528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621357445551784008) (lf 9445804919216218685488) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3288457225) (lf 783715955963707422) (lf 3288457225) (lf 3288457225)) (node (lf 7583703085) (lf 105565196386356) (lf 7583703085) (lf 7583703085)) (node (lf 16040845455) (lf 7305658325498614562824) (lf 16040845455) (lf 16040845455)) (lf 132507192107241)) (node (node (lf 118209782210711) (lf 13690830915) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 10402988040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761433) (lf 134150351650836) (lf 1761433) (lf 1761433)) (lf 2105529)) (node (node (lf 1466531) (lf 6641602571436743295004) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1130512368188047382) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 129754720993336) (lf 942183) (lf 942183)) (lf 3162407))) (node (node (node (lf 4899151881) (lf 3285391) (lf 4899151881) (lf 4899151881)) (node (lf 90673421184014633310388236) (lf 98967589650476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 1130538758749208632) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610)) (node (node (lf 29139004497941) (lf 11544059948) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717969971) (lf 8265042165009354391606) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 91268860657676) (lf 1728595) (lf 1728595)) (lf 7986913395)) (node (node (lf 1261038683667202056) (lf 16107044931) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526455) (lf 1153006725885853704) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 127553416003606) (lf 1810643) (lf 1810643)) (lf 70926084087873)) (node (node (lf 125906229436549) (lf 7822239228152575868956) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 16845832248) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 130857722298476) (lf 1990851) (lf 1990851)) (lf 3359031))))) (node (node (node (node (node (lf 548871) (lf 3211577) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 8265006121918684200988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819226783) (lf 13288824902) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 135256305746036) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 3309941) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577741) (lf 7822284272944942678060) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899512329) (lf 1130537660042870852) (lf 4899512329) (lf 4899512329)) (lf 13429734148749317144652)) (node (node (lf 83418980840614172431630340) (lf 963865988708352046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 8265105215404137693238) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 130851279847436) (lf 16309215443) (lf 16309215443)) (lf 9224480056519836713138)) (node (node (lf 10268876937) (lf 7526974227183351070744) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 1130493675819008012) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 6789140491931134230550) (lf 1827019) (lf 1827019)) (lf 141303352131776))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 131951865233436) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231151800) (lf 17181925504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 7305739405685070168100) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 774708756306296856) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957880799342247591950) (lf 98967723868206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679563) (lf 1130538762373087342) (lf 1679563) (lf 1679563)) (lf 7584211051)) (node (node (lf 7822122132367603810436) (lf 954863182198366262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416773) (lf 91268994875406) (lf 16443416773) (lf 16443416773)) (lf 7986896983)) (node (node (lf 85837127663780156267462668) (lf 95667712540696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516123) (lf 1130500273023090702) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 96768029491236) (lf 15101305037) (lf 15101305037)) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230564) (lf 7084369466302363254814) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681115943859833552900) (lf 882796796832153638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 7305739412282139934768) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 711654507528044572) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 117659421818926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097464516) (lf 9445408580458776805384) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 70926084202601)) (node (node (lf 87421443301511) (lf 918844288233209928) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 117661971955796) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 8560027918612425900046) (lf 16577650887) (lf 16577650887)) (lf 2105591)) (node (node (lf 999903581552459926) (lf 112160387203096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056363) (lf 1130512368053829652) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 101166881374256) (lf 14967038111) (lf 14967038111)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 1130533260654116912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908965) (lf 8560181064089500958776) (lf 1908965) (lf 1908965))) (node (node (lf 401421) (lf 954849988058832926) (lf 401421) (lf 401421)) (node (lf 12953460911) (lf 8265060178308352278580) (lf 12953460911) (lf 12953460911)) (node (lf 130856783495310) (lf 8560117987306438590472) (lf 130856783495310) (lf 130856783495310)) (lf 141303419363505)) (node (node (lf 7896026202252887867526) (lf 14228676692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 792718755695558664) (lf 1515577) (lf 1515577)) (node (lf 1843401) (lf 6789140490831622602772) (lf 1843401) (lf 1843401)) (lf 8658018415)) (node (node (lf 10773132750418740527108) (lf 94568469331996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 1130538756467507222) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 108864805060676) (lf 1925349) (lf 1925349)) (lf 3375405)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 109961632350236) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 16846225512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 7231871364596804927524) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 8707655931444491223180) (lf 7527172396562072010796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 1130531063107223622) (lf 128106595147973) (lf 128106595147973)) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 11677491246) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 6125057699778824273932) (lf 1744981) (lf 1744981)) (lf 1675403390463279188)) (node (node (lf 253979) (lf 8264852997332330070040) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 1130504670935449612) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 8707601875600417259542) (lf 2056403) (lf 2056403)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 15637733513) (lf 7379472335485979164702) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 1130500274499485732) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7305793448880598712356) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 819738699561877528) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221927) (lf 7896071250339426730030) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663115) (lf 78074452492296) (lf 1663115) (lf 1663115)) (lf 13503521126143666995246)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8855392028460266979400) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 108861181181966) (lf 134704470204565) (lf 134704470204565)) (lf 7986667575)) (node (node (lf 990878240020267148) (lf 7896017195049270280216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 1044920335231418382) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 127554355527716) (lf 14832738461) (lf 14832738461)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432214152) (lf 7896071241543333707806) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125908377247941) (lf 1130531060959739942) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 9002839867066505691184) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 918820090991370268) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719405) (lf 8264961099116549947444) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 107761266884616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194665)) (node (node (lf 118207768879239) (lf 13422362691) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633159703) (lf 123159664394326) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 90169885884436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248985321)) (node (node (lf 303139) (lf 8855446045267516456984) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 1130538756333289492) (lf 4362575925) (lf 4362575925)) (node (lf 17248821471) (lf 130853695766576) (lf 17248821471) (lf 17248821471)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 7084333445201925619756) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 1153059505128341552) (lf 13490512007) (lf 13490512007)) (node (lf 1908937) (lf 8560181070686570725444) (lf 1908937) (lf 1908937))) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 8265105214304626065460) (lf 16174686381) (lf 16174686381)) (node (lf 7584096333) (lf 8560181037701221892104) (lf 7584096333) (lf 7584096333)) (lf 141303419314353)) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 1130512367248523272) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 8560181044298291658772) (lf 778333) (lf 778333)) (lf 1720445434319323198)) (node (node (lf 12148121765) (lf 95667980976156) (lf 12148121765) (lf 12148121765)) (node (lf 532543) (lf 11141341222) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 127556637229126) (lf 1925351) (lf 1925351)) (lf 3506477)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 7896161312436369653788) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705568816) (lf 16846274670) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241477) (lf 7231916400593078714404) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 1130538759688732742) (lf 128106595147913) (lf 128106595147913)) (lf 132507057627309)) (node (node (lf 117108525703317) (lf 918833290969448500) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987412517) (lf 8855337980866691924032) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 8560027917512914272268) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1675403389523623988)) (node (node (lf 1302683) (lf 7084324427007554584600) (lf 1302683) (lf 1302683)) (node (lf 1581241) (lf 1130533258238197772) (lf 1581241) (lf 1581241)) (node (lf 9224371956932425629850) (lf 6494001593950499291158) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 94568603549726) (lf 12416491657) (lf 12416491657)) (node (lf 1614019) (lf 1130512369127571492) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 8781541981979301953572) (lf 7449927719) (lf 7449927719))) (node (node (lf 918820095354028164) (lf 918817891968114712) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 7527172397661583638574) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167947789) (lf 82472499068936) (lf 5167947789) (lf 5167947789)) (lf 132507192058031)) (node (node (lf 47832447000599) (lf 963875884313002048) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 131954818023496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 134149948997646) (lf 65426780905495) (lf 65426780905495)) (lf 16577781975)) (node (node (lf 1302559) (lf 8855256894083166552088) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 1130538755930636302) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 135250937036836) (lf 794719) (lf 794719)) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 7181017131) (lf 7527172388865490616350) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 1130538757541249062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040712) (lf 9445624775231123537968) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583703087) (lf 7527136372163099492404) (lf 7583703087) (lf 7583703087)) (node (lf 16040681615) (lf 134149546344456) (lf 16040681615) (lf 16040681615)) (lf 70926084153393)) (node (node (lf 118209782145171) (lf 1080976068271767619) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 1130481580922486792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843415) (lf 108861583835156) (lf 1843415) (lf 1843415)) (lf 2007225)) (node (node (lf 1351843) (lf 8264852999531353325596) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 1130500273559961622) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 107764488110136) (lf 942181) (lf 942181)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1130533261190987832) (lf 1646665) (lf 1646665)) (lf 15906726091)) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 794697) (lf 6051207673089068548108) (lf 794697) (lf 794697)) (lf 1153054011731837104)) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416639157) (lf 1098963530357309448) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 101165136543766) (lf 679963) (lf 679963)) (lf 8657969249)) (node (node (lf 15369412773) (lf 8264952078723155656732) (lf 15369412773) (lf 15369412773)) (node (lf 4228243487) (lf 16845766704) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 134155988795496) (lf 1990891) (lf 1990891)) (lf 3506479)))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 8855401011470265925660) (lf 12416508069) (lf 12416508069)) (node (lf 141300197728433) (lf 16510050422) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676901) (lf 8781442902787499622436) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 3473791) (lf 3020136461) (lf 3020136461)) (node (lf 61026049810471) (lf 8855446056262632734764) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012041) (lf 1130538761970434152) (lf 15638012041) (lf 15638012041)) (lf 1080994218401956012)) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 8855392024062220468288) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 82472901722126) (lf 117112149942421) (lf 117112149942421)) (lf 16443547829)) (node (node (lf 10478020865789331144716) (lf 8855211858086892765208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499755) (lf 1130485979371716622) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 9445525681745670045718) (lf 6510321693) (lf 6510321693)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 15637881009) (lf 95668115193886) (lf 15637881009) (lf 15637881009)) (node (lf 46734412161093) (lf 1130534359360454692) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 6789194543922755797030) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 1080947480969371672) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 112161863598126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 7305586267904576503816) (lf 130305886871693) (lf 130305886871693)) (lf 1080995317913796782)) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 117661435084876) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 6493992582353198022670) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249001717)) (node (node (lf 10551960982613777399822) (lf 7822320290746845429784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 1130493676355878932) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 130853024677926) (lf 778271) (lf 778271)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 8265060166213724373022) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1130511270421233712) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 9445831940813982957616) (lf 16175145191) (lf 16175145191))) (node (node (lf 122889) (lf 878297595452440606) (lf 122889) (lf 122889)) (node (lf 7583834161) (lf 7822320306140008218676) (lf 7583834161) (lf 7583834161)) (node (lf 130856783528134) (lf 8707655911099364409352) (lf 130856783528134) (lf 130856783528134)) (lf 141303419363565)) (node (node (lf 118209782145159) (lf 13691805772) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 16845438984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 135249863294996) (lf 1843413) (lf 1843413)) (lf 1908921)) (node (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 1130531059885998102) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 130854232637496) (lf 843843) (lf 843843)) (lf 3211559))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 7084369473998944649260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 891820488761327684) (lf 7047028807) (lf 7047028807)) (lf 1941613)) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 96766418878476) (lf 5839167571) (lf 5839167571)) (lf 16443662547)) (node (node (lf 84122774184073) (lf 16107724912) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 1153059502443986952) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 135249997512726) (lf 1810635) (lf 1810635)) (lf 17248952545)) (node (node (lf 8412526040113556504708) (lf 8264961085922410414108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 13153894427) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 135255768875116) (lf 1990819) (lf 1990819)) (lf 3408183))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 864796144030826654) (lf 16845946950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 140753863966836) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 3342709) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1130538759554515012) (lf 57729259970569) (lf 57729259970569)) (lf 13429734148749317144620)) (node (node (lf 86321931657363) (lf 1080959579020197934) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 117659958689846) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 134149814779916) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 12416393353) (lf 8264843990133075312664) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 1130494775330652172) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 7231862349700968775702) (lf 2056415) (lf 2056415)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 6420241643651337650206) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151792) (lf 747687708499165220) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 8560118002699601379364) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 810737553325326360) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 7379517380278345973806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1130538762775740532) (lf 15772262603) (lf 15772262603)) (lf 7584210991)) (node (node (lf 7822230220957885309074) (lf 963877534855512118) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 131954281152576) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 96766553096206) (lf 14295802005) (lf 14295802005)) (lf 7986896951)) (node (node (lf 103914386137229) (lf 6715425574329711493144) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 1130504671069667342) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 101166076067876) (lf 15101304989) (lf 15101304989)) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881714614408) (lf 7527091324072197799966) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111747322053) (lf 1130511269750145062) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 8560118009296671146032) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 864780749122306076) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8855446057362144362542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 90169080578056) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584211049)) (node (node (lf 100615985504407) (lf 954873077803057219) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 8855446078252865290324) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430036119) (lf 8781388847497343172622) (lf 14430036119) (lf 14430036119)) (lf 17249001657)) (node (node (lf 999903581552459918) (lf 116558433779736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056347) (lf 1130533258775068692) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 107763951239216) (lf 1826975) (lf 1826975)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131685) (lf 8855446048566051340318) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 1130534360165761072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145161) (lf 9445624779629170049080) (lf 16175145161) (lf 16175145161))) (node (node (lf 401417) (lf 1008913529518686238) (lf 401417) (lf 401417)) (node (lf 16174686383) (lf 112162266251316) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770662473870) (lf 9445561702846107680776) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 141303419347177)) (node (node (lf 7896026205551489900678) (lf 1080981565829988419) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 828747552714588168) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843353) (lf 8707655917696434176020) (lf 1843353) (lf 1843353)) (lf 8657952863)) (node (node (lf 10773348927599370608674) (lf 7084333436405832597532) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 1153059503383511062) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 7822338307344378200092) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 15838961772) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 7305658340891777351716) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 1130533262130511942) (lf 110514274869385) (lf 110514274869385)) (lf 130307900154029)) (node (node (lf 117110136283283) (lf 13087653934) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579221) (lf 7527172407557188288576) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 6493992581253686394892) (lf 64327135043605) (lf 64327135043605)) (lf 1675403390463279156)) (node (node (lf 221203) (lf 86871619387416) (lf 221203) (lf 221203)) (node (lf 1515701) (lf 1130511268005314572) (lf 1515701) (lf 1515701)) (node (lf 1728667) (lf 8781388851895389683734) (lf 1728667) (lf 1728667)) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 7527046288075924013086) (lf 12416589989) (lf 12416589989)) (node (lf 581699) (lf 1130504672546062372) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9002893903664964468772) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458762415) (lf 8265006131814288850990) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 81372987424776) (lf 15772246155) (lf 15772246155)) (lf 16175194347)) (node (node (lf 30238650343447) (lf 900825489529700416) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 116561655005256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 127552879132686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798700558169410289718)) (node (node (lf 990895282651873428) (lf 8264952076524132401176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 1130531059349127182) (lf 1548459) (lf 1548459)) (node (lf 1008927826794610844) (lf 129753378816036) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8265006123018195828766) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1130533259983028262) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 9076626843361478115376) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 963856087936163868) (lf 10671480967) (lf 10671480967)) (node (lf 62125695688749) (lf 8855256909476329340980) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 108860778528776) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129722695729)) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 131955757547606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150857) (lf 96766955749396) (lf 14430150857) (lf 14430150857)) (lf 2105589)) (node (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 10403102742) (lf 4362575917) (lf 4362575917)) (node (lf 17248821469) (lf 134152230699056) (lf 17248821469) (lf 17248821469)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3260777) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 7822203208151649861676) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 1130511270958104632) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 9076843027138708570180) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (node (lf 794701) (lf 9076689871766028861448) (lf 794701) (lf 794701)) (lf 1153054011731837160)) (node (node (lf 31337759301641) (lf 14362894422) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405154423445291032) (lf 1130531058946473992) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761939) (lf 90170020102166) (lf 761939) (lf 761939)) (lf 1720445433782452286)) (node (node (lf 11611185285) (lf 7379508363183486566428) (lf 11611185285) (lf 11611185285)) (node (lf 4228309039) (lf 16845684774) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 135253218738246) (lf 1990887) (lf 1990887)) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664571351088) (lf 16375832692) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638241445) (lf 7305703376888051138596) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 116559775957036) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 1153059506604736582) (lf 15638012101) (lf 15638012101)) (lf 130307497500845)) (node (node (lf 99516071190661) (lf 954862087988478004) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 109964048269376) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 6789194529629104635916) (lf 14295916741) (lf 14295916741)) (lf 16443662549)) (node (node (lf 1269907) (lf 7527046284777389129752) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 1130534357749841932) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 7305658333195195957270) (lf 1810525) (lf 1810525)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 6715398556030482104350) (lf 15637880997) (lf 15637880997)) (node (lf 1630403) (lf 1044925283906158628) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 9076689887159191650340) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891447050372) (lf 963853888912908312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 8265042160611307880494) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315496973) (lf 6124994647185017716744) (lf 7315496973) (lf 7315496973)) (lf 16175194287)) (node (node (lf 30238650327059) (lf 1008911876090257472) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 8265096220299510841420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 135249460641806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577781943)) (node (node (lf 10551816850382935736334) (lf 100065759117336) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 9932333076) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 140748495257636) (lf 6510338079) (lf 6510338079)) (lf 3522841))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 8265042151815214858270) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 1153059504457252902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353597059760200) (lf 9445777897618454413360) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739465) (lf 13087506460) (lf 1006739465) (lf 1006739465)) (node (lf 4362477613) (lf 7822284277342989189172) (lf 4362477613) (lf 4362477613)) (node (lf 14966907023) (lf 135249057988616) (lf 14966907023) (lf 14966907023)) (lf 7584161841)) (node (node (lf 100615985488007) (lf 1080976073842098252) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 1130484879457419272) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255833) (lf 127553281785876) (lf 15101255833) (lf 15101255833)) (lf 2105577)) (node (node (lf 1368227) (lf 86871887822876) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 1130504671606538262) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 108863999754296) (lf 827459) (lf 827459)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 7379508371979579588652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899528773) (lf 1130534360702631992) (lf 4899528773) (lf 4899528773)) (lf 16040943819)) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 925769) (lf 6493929530858903093260) (lf 925769) (lf 925769)) (lf 1153054011731804336)) (node (node (lf 1261038683667218452) (lf 15033983072) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101717107974297) (lf 1130537656016338952) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765570287955020955674) (lf 107762206408726) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 8657969217)) (node (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 12348489755) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 135255500439656) (lf 1925315) (lf 1925315)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 117658213859356) (lf 11208532105) (lf 11208532105)) (node (lf 141300197695665) (lf 16846340214) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547845) (lf 9076590807967389319204) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167620109) (lf 3506559) (lf 5167620109) (lf 5167620109)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 1130534364192292972) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1067481769849749676)) (node (node (lf 117110136348821) (lf 864791194952532022) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 116561118134336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832804037) (lf 6051207674188580175886) (lf 14832804037) (lf 14832804037)) (lf 16443416757)) (node (node (lf 10478164980977407000588) (lf 94568200896536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499739) (lf 16845488142) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 7305739397988488773654) (lf 6241820749) (lf 6241820749)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 15637815433) (lf 7822230222052832739358) (lf 15637815433) (lf 15637815433)) (node (lf 46734143692805) (lf 1130537657895387172) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257863) (lf 9076590809066900946982) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080497675) (lf 10939990040) (lf 2080497675) (lf 2080497675)) (node (lf 8781505959783715651750) (lf 8855392014166615818286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793800333) (lf 8559964864919107715080) (lf 121509793800333) (lf 121509793800333)) (lf 1974385)) (node (node (lf 84023517546408279848181766) (lf 12885450816) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772796951) (lf 123158993305676) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134471) (lf 6789140487533087719438) (lf 14430134471) (lf 14430134471)) (lf 16577896681)) (node (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 1130494775867523092) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 134151559610406) (lf 1843423) (lf 1843423)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 112160789856286) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 1130512369932877872) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908967) (lf 9445840948013237714992) (lf 1908967) (lf 1908967))) (node (node (lf 401423) (lf 810737553727979550) (lf 401423) (lf 401423)) (node (lf 11879702701) (lf 8855337974269622157364) (lf 11879702701) (lf 11879702701)) (node (lf 122059348295822) (lf 9445525674049088651272) (lf 122059348295822) (lf 122059348295822)) (lf 132507192107185)) (node (node (lf 6715326495144419672198) (lf 1080980466318344259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 738675560167014408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 140747421515796) (lf 1745097) (lf 1745097)) (lf 1153056760913526968)) (node (node (lf 29140078338053) (lf 7084324429206577840156) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 1130533258909286422) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 134152767569976) (lf 942147) (lf 942147)) (lf 3260711))) (node (node (node (lf 10268778631) (lf 3482023) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307602444) (lf 7822239236948668891180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528713) (lf 1130512371275055172) (lf 4899528713) (lf 4899528713)) (lf 59930564993069)) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 101164465455116) (lf 14430150867) (lf 14430150867)) (lf 16443662515)) (node (node (lf 101715094462613) (lf 6420169582758764707864) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 1130484879725854732) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 140747555733526) (lf 2056413) (lf 2056413)) (lf 17248952513)) (node (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 13154607172) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 140753327095916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p31270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10bc1a68fad1fb23f0c4184fe58982115a7f1c4bf09761652445c63308c9219640a888a9053224443285e08f231e444144fe1905a3d1a7efc1cf00aa3d3631c8f4c9df710b4017844282ff05fc77d4fd7886a3f5a7eec7a90f8d3f6e13083c89faf01347eb4fd9839e18ec1034fd7892e11627eac5271e3d3f4e14b82049fa320c47e182049f9f1e8c7e6c81510663d1a7e5c8710cad21ce43987e29f930d0c18d87db1f353f1e00480190c3e149422c4fc58a4e04927e1c8550fc13ede4188fb70ca13f062c284c48f0f1e1c4124fbf8bea1af27dec285098202da7ddc6030cad3ee67da86569f6f21544384fb59e4e21aa7d9c29904093cbe21b848f1e5d3ec630f85251e613a6621a8e988007014c09e800300f93ebe1a68f9a90e720544398652905f0ce44174fad8c6e14d42334fab9f12015c7d4c8711f4f01f43d0c8550f410d86323806b08e50d7e1af83b506c13e9601e8f66900707344014f9b839e3e6a7d1c165001a02227d0c1cf068a081c79c86589f3f17ec2f78f069f3b00240b04f3f839e081479f807c9f3718bc02f820690f7073c076816d0686081c3d7c13d0fbe0ce643d87ae866b0ce41d683349f3316fc2e84f9795b6059e1e683cf14f5058e0b3801502c5381e7038db7063a357a7caccaf19aa0c746634f9387d63e462db8f169f1f129426f4f8d81de048a350c01b014e3a7a34ec6a10bca1a723f5c87f0fd53e2e27284dd012a03527c4c62d0cad3e1e12882a69f0b188c0fe451d8a3a16527c1c6450ce61af27c0c08f01653dfe06480248433100c20282189efb10041ac4f7b81de05827bcc5e30bca1af27bbc61b09821a8274bce97054d3dd631780631ee7195c7b8c78710d507a60e6803304ea07a27b7c0ef02513db608f83329ed7023c06a4f698b8616527b3c08f016d3ac60ca8eb10b293d9632482189ec715e42be84dc9ec30bac7afc395085107162e381c4902722841d488231025226e1a8889b0fff22343ff4edd880a3b720d8c19303613d761ca84209eb70ff435e4f5989821a627abc08f01693d560cc819301693d4e28087049ea322444404f4f83b2096c0124f4d868a081a7a5c3fd084120ae3cd87878f0e20ac2324f49802e17fa7a3c63b08cb10bc23242af855e1af27a2c7d7110721ec4414f4385fa0f227a0c1d70c8a17fa79fc8210f35150607985410a151f4e3e988910f393cf632a8f3b840a3ce6410886a9e6f122423e8b6c9e6b096415e4bcb98f20c5c5e54f3380ca137a41ec88d10793cc621a84991e5f010c22c4f2d8bfe1d8438085949e5721642e54441885a1102794c42f08c13c9e447882a9e4b07340f446fd8ec21bf2791c42d0c0e120c22046fd8dfa1652401c3170c1200dc0f547db86de1f6c44788029e43039406f8cf29e3f03bc09240bb829217140e440b98172002c05d4e9b88063a6a78bcf170b953c762d48447098d3c6e0c683f1025e06ea78cc6670df13c5e2098f1590ba217c40f4f13832a0712215c53b0f2a1f220e3c5810af2071a095cb250eee2d42093c127001a04aa214c42b075610a23c5c04d08a91e26003878b0f113c463b78f0f912a215a760c2e11d811ece44687b29e1b18542294f0b8d9218a432c4f098c1207a2783c54708e51b1631486c50cb10ace04982b301a93c1618283c89e0716a42654f0185fa0d6a77ecefd01a93bfe0268128900b3bbc4024efd80360582775c1931dd53bee0778164900f21ec4034ef9886a075402780249def13fc2ca4ef58b521652442cef30cad1e463c888849de73bbc4364ef18c46013c22b4eef91221f4a776c0ef00960cb409440978332025a775c595076606ca774c5a51dcf129426347c58eea2a8208ec11d0f893b9635182c29dc7075c10c4ee184b20b7c1614edf81a60b0a08ec89710ad043608e810d004906be2d581ae9dbb171c0ca80d3038d3b4e0c98ed29db7075c32582189db31a542644ed183263b423d5c87b0f5521de44488769daf2d4434a8a9e9dab22444134841912e2102423c7a910b11f9e44987e6908b217c42347958f2a2112400c84710be2002769c5ad1da30f740d84ecf905221543ec4ecd87b63ada73dc5ad1cf53b2e3fc888d0f79001600280010c0e110432b8ec9904e22444364ec78ce61a6a762c2e51d7d3b0e12c82be9d830f6c2104ebf8726108275ec363077a0b1a75dc0ad03613ae60ec81db07913ade12c828e9d3b0f9c74e47bb90321ea644987ba8f2f1e5c3d44eb583da0f7c1444eb3879e2a3a758c0f303893abe40c87f791261fda756c43908761652755c4fd0a753aa616e84129d4f0bf4752c25907be0f22751c3e11d43044c20a4e9f836206b41f081289d3b0bdc1a84e9b832a051c0e24e998c3e1162410c88f0fb5103e450840f0f331e6441048638f0e218c2f04e978ede22743f9c87f0fe51fbe44b87ee9d2b03bc0124e93832a071a748c1f304913a3e0c682dd07d6104c0de8e8d902e3a2e44b87c49d13227c3e6c85f0f99225644b88949d0f10841d6835a870f0e1c742c3d908413a0e1ef828a9d031784435888f10c539fe2098e7d912a225c40b4e7b832602c41f181b09cf30fa41e8818b0596104c04e881f03461e963cb87c0882f1eec44987a4835f064c08a81ae882b064c0d7439b882e0e6c20a4e77831616741e881a09ceb06342db83eb037539ce1b583e70829) (ReplayFast.packedGroup 6 0x115a104c209047e419a67ac62f0c7638ca104cd630f2608240358361209a1d6c6d88db50eca36da104c06b1d3e09140358e9f20b201ac1b08e9f209a11cc31382090bc63ec47988527208a41740b68d4c8413361467a8d8b1b02363c6c98fb100b61b1c14f82091b2220843029048a0d31d246a5506781be36926b7cdab1ade369c82f8da2a0cb0f7420a506387fe07026c1cd8100b636247e88d82a0c3100c0e0505f86861cba79fcf3f1b4d410e17f80f490cf410c02c8dad1b4636c44338da4a087362c6c08d8f2086360a82ecda71b5a368c6a68fc91b65416e2d681aca0b336a42418dac99eb362c2418d868f0f33d46c58d891b0e18b402e80350f0e40fa32dc86b0cb3196c2e986588a5b14b474c505780d63a7a254c4a9012d30ce6198c350b293af62008ebca0ab0ef41b150538b8e070a0c3c1870489364e1a183451b2540a63c787e09ac300340338f3c9a1f350c23b8d408f27019c817800d01063cf20bfcec9209d03ae79c904e8117413c303803910da3b5422140319c1600c43978d61067605fa018d029085e34f47058d0f039e3d1c397808b006220cc19d879301d605927e9c05b1fa541463178204a09f181c32a504d8c8611ca825cd4508fa350a824c86b0ca5411e6a284831a81411611d8da6a087016c4335041847e08b481e503f896a3c8a81ecd231b56368c6d2903b80ba3f427d6cfad1e8d40e66918dad1b56369481bc05d1f5718b436b8faa9e7f36b46d18db51e7e36c281ac6650e921d4c38285fea067160c2c584dea06310041ad502f80ce40b60c18088a0573aec6b15013895a00926b1cdad08fa36aa6b0d0291ac6346c7e88d609ff31e0c2144ff58b823a4a7f9c5a703593f467a3863b052e3eb641987e304093eae2328f2710d619627d1c77f08513e862df8f8e9e7f016c36388969e7b05840b28f0b88063c262e38e929d77192c2394e9f8c7e11ca74ec06d1f45225e3178fa09127015479f488d89023eaa444c1931d3d21fe3178f3c90d3180c7fc48678c5e3c2a42fc62f202518ce3198fd08fb701543ed47af80c61eba31cc3450c71217602a8ff490ab018c7d6485380c63fca428c1cd1e1106860c581a0836f06340db41bd831a06f2427c5ad1d75079e0e681e683cb07340f241eb839a07aa0d1c18b034506960c581a4833b062c0ce419f8316067a222c42d0889208e1b38e9c837f06340df41bb831a06ea0dcc18d037108260e782088403073c1004467885e119a102c1cf0409080e0e782028f9f208c3e747c390461f0a3dbc8230f6d20d642f8834902b217c42e47b590be1ed23c9c8150f251e8e40a87a2901f2154407478f90aa1e3a418c85510611e9e43f87a68ff322343fc4811912620423c6c8930f1920de44b88368ff7225c3fd44a39112128a2f0c8690bc1213643385e08aef214c2bb484b909e15da41bc84b0aed20d64288576902321342bb44a3906a128a407c83709450ea640883a8901b20341d4480b901e0ea23c6c80b0751001e3c680068f1f1e3c00347938f26001a7f0c5f50d353f660c98fe0911701744454f9f80ea3e7a7c2c0631fb10d8621b83608433075c10c4f5383aa3e122a0c7611ea507a630681e8887710ec2a04f4780c63d1a05dc19501751e2e21a878a9d830ff47604f0d886a3c32159c06f056503d60cb80f48e0b1d84382426383b2098a0d5c193035506b60c981ac8367064c0d941fd83aa07f222ac43508a9116e21a845a8cf71d8c33d4473886e11ca184c1db0611142e21d850a838706540e141c9832a07220e0c1950381115e21a845688a710d422948918c8e224276dc0771db53bc621a8ef0a05301740318d3a9f730ef41db835a88c318b42178fb908c10a4e0a08024840f18bc0e79011040d0a3614683af0525409e2be84e2a04b1adc37950238246006c05950218c5640447d7501f892610dc2a28360a03b15e42be84de9fcb186c7f24ea788023a9a3e0c7c10752217c408501b861604a23f1c8150fc53cee25484ca9e17073c78582991e75406625284ca9e7b073c14c86c91e79405e79c865486e310241b850158c5a3dc2809cf4d20233ce432b500f8c0e18b47b9500d8b161532805c5c72013129426e46a18b5a1a82803c511200b216441dc8931075400e0eb82489eef1eec206452b850a3dda28ec52b0a39110e2168442a003073c1034feb839e18bc7f54fd1839e222c14f8fd0905718b44154f6580e6075c1ab8f649fff18b42324ffd819600927d9c1cf1f653f4e3178fd29ff7181c31486c90ca93fe636786549e0f01d4783451b8a3616527fbc4d70b29224621b80750a9611ca440c89111021c3243dc05f10f518e602a86389feb05c418d87da90eb224443a44e5894a1652270c4e10b0a1392389c60f0a1e1c4a3edc3450fb63d323d7c34d0a6a1ebc7ec4fd78c2a3f5a443c7e30e2620544434fd78a4e3f5a404c89710120ea27e9c1cf1fa5118e21784629fe70d0c7ec4ff1830a3f3601f808890cb19b4044472f80c63f347ec46398c723d3437d872f10ca1f8a7f7c73906bd3fb60318f4d1f9b3f343f14459886a11627f0c5ab0359209e413889100c63f82447c3fb06b20eb421047ad911e1eb27f5c343040d3f9621a80491fc93f3e02b8fcf00f93fa625284e29e9b073c7a641c5838a3daa783c63f086e12447834fe78be23f0e2f980249f5b)) (q (ReplayFast.packedGroup 6 0x10a284fc1ed065d4276353876ea1370bf419950998b0a132a84bc61b08b14256391812d06bd424e1088358a12320041a8508f8ffe1f22846c5a70829422e35b82be907f1f0c41f508982260cca843c1ed066141761ed82e120b9421623785fea1070bbc840c77f20ff0e5c214507d80fe093283bc5a720ed41ee3bf8426a0f30e2c21450778f063e6283ac5c11d35204e39682f7102541ce1fd837f084941c61fc876d20df3a240de506d81f60682835c33720d30ef41455067823e1052409c8130ee141761fe84268a3314642ca50598b4e419282bc72d0ed9412e17b8808908b211444f47b18f521ec2742c3fb06e63a12824c12d0e460d72823c20b05793b462d38ed0a08b169c0d8504187f60df42124d978f4e1f2a66dcd9719b6018c0308cb699b7365c66d805f1979365e029805500ae365a81fc6131c3940f624a90569d2b01b474a50398c76081281bc6790791352e0378d4a901718bc02a905120020bdc1f782a70fe6202a816c62f0c121b5c32a482789e2209a687c50f1a1d40ae017888ca0431e84438901b8c5e195a7fbc8090fca09f27f5c8170825079618b81e4904f209c2204e3b8c4638ea6c0c6131b011bfe2e28e9286131bfc1844fd1908614da7e5c04908a91e4e24587929f6f00ac0b8888c9f67182470e4fab8c46013c22d4f9b84c60f2233cc67904c53dce017807c9ed303c42854f598c1218a43648e0b1c393cfe2a3848b1d7538ee02784588a87150c29f8594820b04140f54e398f423f2a71bc16b00f920b6314882c9c6b184c2208f25096209947b3452d809a14b2719c6111c3938c62698ff69c5f18d47d94e29863238a2716c613088138a630881ea9c4f129c33d480585fa0d723d5c1eb100a0dba082c7ab0209389636b847d0ca9388e67a84409c3f01948164e1d806609b47924e1980720c5c0f54e1780be0d0c8004e1580c618bc30384791ee5384641e884a9b5b00ec23c8dad03d5383e6c7886c9c1b0bf4200835c9c173bbc6894dad9dde21b47c444618c1211826d5c4ff1ed1364e2d490189b2314ac3e84885900618244424d8f9dde07aa6c6c5c71e251eae3d587d69a8f0d0c6a34d8b822636261f08d878b5a10526c2c03b0c1219544368ed51dde110479284b104ca3e926c1c62f1a29360601d844303d6143480d40818c5e0202267c7fd06a11326264857d099d35be31d806305323eb26b2c6950de5358e77384a50af213726a5c2b91a9319147714d45804a054406a417f82fe00d2291c40306b9146e291851a806300c46914d4387f6108a6a0c7eb101534fe2e5881110b134f60778efe9a770bf4197426184c217fa2c1c5830b16138a689c86d0ca108262c4859309bd00c60188209045a36b2104cd1300ba082423a862d08ca3c9c4358031044a196436b8da49a27352c6d54d118122098a686c2850dd61a7267acec90ca130e61ff8426986f16b483247af89663c8a32dc7a91ced18ce02f8fea81d70a1434e40858c0e4082018c2090cda0824042803108ea35147088e192076124c7194031810a0914104803108ea124c319805901d6382c7d58e0e81d7196c70b88551e8e03ac793886b0e8e1ebc32c4031810a00c410440eb80b638dc7e88e1e81033f4c36b80ea80630914040808708ea124c01886339a7634f46a186d70cee1962018cd830062382c81b8e0e8063016c317865b1c2e3d1c31980311e4e387443586590cae3eec35f86010c0e386c70a86731eb1196e7e986d71042196a042c0851b591e1e33986df0d790216042823b041211d43c38d3b1a7e017c1a182070c0a181c6a48fb11a811e1e04282090f0e368a416c4650d8e3eda3c3c4990f0e08ec71186070c5e11d432b886b1e4e3d1c2498e248f0f016423a8feb06861f844188f470926351c7164085810a348a33bc86b0a573c9c7a34085841211d40428d8b1b0218bc2498d891e8e3c9c43586770a5634546c3452b88ea19647dd86bf0a56363233bc47509321e1a042c23b04120204043808508ea34346a58d130cee30e461b8e331c22389c02e8f470c6633d439788331c720cec1a287e302ca058c71d8205003603cc3208d108cef19dc7078e0d00ba403a33bccf50cee38947118f470c0e1cbc4168f2706763b544358165209e006c07786cd1aca38a401c82851add19de02d867702ca0cec6b190008cef016c00d819701e6358c80082051e9a0cec33b81629adf110425880b68cef0a7c33b8f471e4e21ac32b86050c0e38bc3a08e308cef0a5461a8e371c6a190433b4d638fc22084418886b1e8e38b468ac6070cad344e24c82089a230a5433bd01d0b8e3e3c2ca80b70cee0bb435e4d0d841211d46a58d15093203646898d0d1a223d1c3038f2710d63e2268ac0d91a29352e24982089a8f181c1034361894a3c72104c361045a08241b080691d76089481c4d1f8c0a195a01ac035207d346e36b86589a1f183c221436186c2082482b904086c30d84691486790d6208480047938a4e11621b0c361041240f41b082090f2608ec6b747af8da638821b0c793041201ac82683611e7e08ec433420984121ebc69d80691d7608b482547af8f26082468f8d4720ae343c7eb8d1b01da350c1208d3f02da1ebc8344d47a0963514823806b06c241343178fb11a96351c6a4834d0d8e18144398f9a84130824116820900d240aa6a6c0430c2a) (ReplayFast.packedGroup 6 0xdc0f24fbd80923ef2251c4310945203e218880e9f9305b47e4518187ae446a8b9c5bd22e5415e1f99056a2ff16fc7f4517d8b4a4062716c03b1c592d9e0238b66a073018c81c513380ea44ca687c0391a1d419e2d590668f2701343c94f3f80ea3cfa8bdc3ff1fe9213e0c9884ea2f30f740d750698b8e41a2618c61d18613aee03b8eba9ea7013c7a9517787fe440288dc5a3223545d62d18f77223544fe20a81b1011e043208fc2fd023e44fa8b9c3f90ed945be1058f7ca0af16e482b516b8e661cdc88b5169879e0b5c206515190da44c28a1c5a121ed44ee2de8e8b112a06ec1a3876c98c3168c6305069880a034c0e450618ef241462da85caa08f09641f18289051602ac0528025041a091412186db00ca0b0280bcfe70bfe1d841808ea49fcf083c35a8ec29f5b16cc2ce85ca9f4f056c830442b885606ea799c5bb026206ea787c5cb1e1e1db2767c401208d38660a3840306b136ae0f6828a9a9b0f7c6a64d8187be0e3c0f68d4da0d2421a645c3b707560bb434a828e98b7316c2714c7d809a147484b4c61813e068a62dcf6b00e21372625c6690de131161f382cb04a210341d48c33867a0a82618c047050e07f2615c619226d309e10c8f12981700b4304888c980b01548284bff9daa3bbc6c044e5a07a170c24a86151e5e35342d484ff09c9110e01d861308852fce2d484a51b552fb603380ef02fa05925d6c197033245a25d4c31d03d52e86031882c96f708bc1994b75a02e08125afc6d30cb118f61a182068b1f184c5af4209841245cc5ba806b09263f9c115c4730ab602220c3c187011108268a18b5b045618f46078b750412452c7f28bf322a2452c6078b670b1d08ae1158c0a8c7b08ac2c9858908ea45cc24c8b750c7a31846458b7b1896137c2c9858922d613725bdcb7b03320654031903b175a3e9c06a4b7b80d20194625903b17592dd601e914a8c7b2dd431e4b67832606645b34b75981e064c0cc914b16cf0a1c059463da29611d42c985890c7a3ccc2c7c193033202d425880b304ca164c2c485810b1e06545b3860716be30cc3168e2510d62e847b5852b184e13725b3c5930b12065463e8c310c5a1b5c304865510d62ea42958f6b188a0ae426e4b6580c638625afc03b1d9d18f66158c5b00763eb2115c66d22860ec41dc83bf0c7a08843a9822d04561d5c1988b6516ea2d7c5bd8b6708460c642058ada8c7b45bc607913b0ce618f48a58fe50d7a0a545ff8c0500c62fb25ffcbff180a2fb423b8e189753037c5d44ba181be2e828b9d14316b545c601d86131e4945be60786db227545b634a80b4a2d706640ca82b900de03527a4c0191e913eb66078193033202d405984b104ca0a1c61586131d9f11047678f249f4f0a5470c47ad8f5a05c47d387d89c3318ec7d647ad8c26386209ec7d10f5a04f28b4c1d5008e00927e2c60708811e460268fc48e271e443895155832e06648aa420980ca08228b3c5ed0d350416308831d02091f4e3e98802a2cb0f0c1d88193033202d405c80470515458e2c981930b02066405c80b3009213128b0c6350d8e05fe241817ea293065c0cc9148a2bf1adc161515d8b7a06f28adc6030ca945667468410a2af206420651538fd620727e2c19703263f1281fc03b0c26454c81f51558bd217ac01251539d9e1102705cfb30c12382a8a8c47d090631f28a7c43709b940b633b902ca29b17e434f514b97e603945c0514983aa0104012514785121a728a2c73906b9450e0738bf2a2830ec41dc8420a27f0de4199510d8096443289ec66d129d24861a2840b1241309e15c8c2686ab0d54126513b8b26162426e5139832e064c0258124a26f19cc7a0513583aa075c1225133832e06542a38160a26318ac32b512f86320d144884fe7832e06647f3512d8bda1a7a895c6c10ca512e625c8487088144a62db827ea24f015471751259daa1eba891c43709cd44860cc819501a9447e1f58410a23b04c40dc511b8146068a88cc20b0702092a88bc68b0d2217fa88ac7ff1035444e2ce906ca223054c0ac8024a21f16d40c5859d1021443619682c4a217097c1615109886a10e42625107880617140ad8f12a20b167487b51038806051c0e051018b8a052478950fb894a43ec26250ff8b3a43dc87ec8470b9543ee30f852d08b243e605681b284ff06f408ec11d0b9509ee13f839d04f543d617390f4a01b170c80684e6a1ef0f5c04e81a2a1eb082c16050f384220d7a878c69f0de53a067408654a1df13f428a50ed82260cd2874c3cf059643a2162c62103f90b0616283b7058143361f090cca1d701c423950e984a209f2873c20b06bd439610590e39f720afa870c5a71d45437e1788ff8a1bb0e4c86c50db8a0e03d286cc2f11f453b161fe8ec4a1af11c47c750bb872e42ea864c5bd07f21cb486450d587b20e2421250d391223aec1ad50d187f216f43b750cf895a025a866c11303553efe2f78fbe8e031c0428550cb84ce0c7a864c13b0ee23a240df4ee5817a3b92863c7f5054d43161fe90c3871610923fac7cd0fe943061ee9072a17f1dfc83950bd8b4e3e6285dc3dd084942e61788428a16f0b9421350b587fa0ba421350b384a20b3c13e50a98b4e42a2858c4a5098942be096853aa15b1a4c34685fea1570fb43b650a98efa3e62853c77f20f14296422853aa1470dec21050a185de))) (q (q (ReplayFast.packedGroup 6 0x2ee5118dab153e027416b839107a20fb4564825101760bf419f87b90fca2a548a18277248e2d2219fce8b0fde2cdc90c8a6881770fb45118dab159249240958a9f05ae0f440c58b0b0cd20cfc05d8a6924662cdc06291fe867f2a7c1288a23013a0b5c1c883d107da41ac7aa9203247d02ee1f68a2324922a7c12882d707220f441d5920501762d2419ec71f02320cd205dca9f04a2288c16b83d103160fb48a187b90f521e943f788411012206462289e3017a0cf419f834101760a8c5a687671d55481604e81dd04ee1fb42b187a5232f450c5a44f5587da288c9248773153e094416b839107a2062c7aa89e320d648fc3dc87ef10120cf4151909f8d461bba835c09d031641ac13b81dd065e0cd417a871f10122d243dc9142a0d7062c3f287ed10121e9417a914306661c7c5a44f55813a062c40b881910121ea43f382f5152a481413b4dab872241ac6d58f550f0a04ac90d4f55841648226d5d06b0722288c1e883ed16163d546d58b5102560b742098817112a415c5a6814914d244ec6f14daba0d60b8c1c8897712e636ac33e868d04124824107909e9b5709641ef8daa9eab41ac12c83df072225dc4b9878505c648c40f692090cd2093475a84b10516083c0418f550d1a427e34990ad0e32465a835c3df0722288c1e8897712e60fb4564906b05fa484490a8a69166e1f1c3d4923f213d495639192438d461dc2835cac905a2288c1e883ed24aa41ac5348b370f8e3a2c3d4881718c2104c59f812b0d2a496c921525587220f4491f87a91032104c09581ed05da19a40c2824ca0d72b2416883df0722288c1e8897712e60fb48358413025607b41768669065e093483e83b5077a0bfc041802503063ad404781c0a0d72c2c5118817112a41ac0959254a0d70f4440c87a918c22cfc34a925b034616845a4871f20d5496e04c9258a3370f7c8cd832ea4b307b4176828ca4af104c40b889524ab415c91e5253a2864912928c099014206cc927c5ad167d49360a08f7ea40719f490151dfa3be47fe8ff87caa4971c740fa8334a4932a7c128809d05a20f441c884131cf220642d087a90fce2d2454a8277248f1c7c91052458ac62d22921c3d10f8e1ea463081a3167e168434a8b490e3e3602920c695051948fe07b8119034216845a4523d8ab62d3291dc32f079207741278276a473454c87450af8e4642ba91bc1f3066948d60ee8330952b03dc08c81a1033a168404e8a94a467473c5858a2315922a7c53483d104a2477a918c3df167e1a546d551df818a477a4f1c40d22d20f444f1522f87a23182916c0bd1fd146d68da88a0838f071c04181f321da1d4c12641c787c210146c590cd1d423d9c0e3522b8d6e1bda914d173244f3a240dd5049a2e641240dd521d8b8e1adc90e5225810647a2911c7a905ae487a910c1dd0669487e40c8412a43b034c7f451e183b64782772d0d11dca45720a4c14920d1486e6118c251d4d42662bc9098a433100c70c814703fe0a8405e81c0a42f165c7515215832a100c0a3835d2332484e3b1825d079148461ef81f90e3a0cc28efc18d1d161fbc8ef8808a41f170c7f44b378b7a2cda906c1c30527051414951db8162476a905c6690ddd3dfe0678f7ea41319a417681ed04890a761d3829d069d481e1fa81bc9ffb03447fe4ea5832e0bfc75251e9819a47a287cc11b21f148160ee832ea36703141fa91b2a40743a4900c7eb0f7d47fe3e687f3102e31128fecf6b00123d9a148c2910dd60a228fdc10b023600928fcc7bb082547de0a39068a37316a48dc51f59d1a104a7b6c3e11ed947ce74681bc94770fa41f58a3aa3e344447894ac785a20b74563513986660cc489c83c8a3df16b480c51ed877a0ebc1e18260931b272409d898ca3d70ef41d78330a3d3031c01251238872448a8f3cf131d620592582c9b3160a04c452451e586021c12389c7131a1d1ed63da881e94430b7451051e3895619ea8f0c2ff0049477e1508349036d477605e80e8a3b716b40d951d9821600928b1c5810b26458c26542619d7209841e451d785a20b5c53851d5808e3e028e7c3e9239d474e1f091d1836210540228f669e433c8467e80d91a4d473e1f38aa8a39b038c67e51cb86020f2259bc0c50379285e50b8c61166d47268cd8336a38f0f2475c825d0bfd453e21c914ea38b456478d51c390d63c9c44551c19d1a10328dfc04908b546f600d8164a377038c66c51b9888e1312131c09304c50c961928290a27f16ac89f51b784ba389a8dac799082146ce2dd81bca3630f8c058828ea35f100c1e451ad888e42c2833c3e120cd46ae09d85bb037541ae1ef81ed05da41aa8d4c58b0989469e0fa824ca34b02cc7c0825f1d9d36061768d80a347460c15f51a185ce460c378519f889218928cec5ff2332085c1ad519b877a0a428ccc7330e6e17fa8cbc2e3210e0ed480b519581ee0bd41995193854e1fbc40b51918d5e1acc2ff518f85fa148a8c6c3e10829462e043918983da09328c3c5c309c546161ef82e303f2096414551838d621ad42ff482789ee209a5d0c47d1741456e317915a905b11f44164dad8c2636b2712c62d1c4902062418080a01f11e480746a180161a8208fc71f023d42761fb909c9fcf0b8c7f351318c0a44c25d4c611175144762dd911ca0e316f4838508987c24222836c3d520d9421e1ef908683cb) (ReplayFast.packedGroup 6 0x4c465a52339efe414a918c46b09c148b634a86f4a44f1414398871923c9486685691e30bfd4856252907ca40b1dcc21452038e5a04d466151ff87f216f491390d09c570fe471551ef85fa0d628efc43d199947762e39184a34304d46be516da2da0a228c2cf1300da3a4a8afc3df023602ac0d551019b72349c14f8dcca18f3dfc0e05093894a139a83ec46920d7170c26e5047807a022280bc00b01a93d5628585949dbf16ec1fc90570276489a721c3f51c853ad619383c89d43171c789924d1d253a261ef81f702360cba673c06f00e634720e3c1c7164a0e2c6734e85807a0a22715c259057a3b0c05e86a31c564572733c0bd22bd39367218b509c8f00340b24ce799ce1dcc7234ce7838e2c941758e8519ce29a40e38b2516160fc4723877f16a2390c5648e4b87fa0bac1c34e47838e2c946a4c2eb0851339e0e38b2505d60ffc1c3468788ea195a230c0691a91071e1c784090d0e04ac2048e4715920fa43438b5112ee25cc05d89cf038e064c1ef846106d62c2c17e908724221c64673840314d2390e3538b371c573a248684ce7a42617fc8cc821306b512be0ab909288c310243438b5105ba0e6c40b87ef1c8e2b241f481ed12ee25cc05d89cf038e0f7c23082fd210e484419787190236042c673807900f62ccc336824903fe08441098f4f004a17fc05284af012e02f435382a888c310243438b5105ba0e6c40b88951c8e07b405d89cf1616339c03c807b166619b41248edb0f0a415c7158e6908c2399a673c4090d0e2d4416e81ed04ca0c2c7258e5119ce38ac11f82251cd2390c304862f03ce3bbc43684f70cad392e20486870f09391e204868716a20b7405d89cf038e064c16f8dc512ee25cc1b585931615209e309803b104d384e12b88629b5716e484e4687838e064c1ef868704b20b8c4b98977110607b4145868d202e0ed41c7904702160cba615c2e304b20d02441c69323090d0620283408faf02ac14446878d7e071c1ef826501760c2c4e7897312ee2b2416881ed05da0e3c3349209049a01a4343836b1b562c2a343ce131c8e18240f387d50fae3bbc43b888310da194c2ec85db0c4e18ac31486870e1e3b8c7278e4b1c9239343998c2a9d031ce40ad835c9b570bf41099087065e1c6408d810b215a3d3c1454c098162496254ac5bd1e35278e393872b1d011dae05891ee838f071c16e8b51038e0b244f18a950ed5164e17e92111d4e1d842c94a95880209641ef81ed06ea082c1458ec30db609124f1c1c705920f7c05d89e304b2273c4b9897714462c2c91883d107ce07b4630828b0f7219f4349868d1d16082480b840515292ede1f3836b0821278e0e3876b85a22b220e3c3df07da1dac09589e305fa07b41ba8331065e03dc51183d108261c7c40c8b490f52071a54aca690b7a04bc0dd49e381761dac0958785139e2c2c1b5838f1bc5223659b8a688ed70e3c1ef876b05fa25cc4bb921103da0bb4843920904261c6485685ff04ba0a2a3b5c0bb139e2c2c1b582ed1b891d9e0b282ff01de0cba2b9c39b08260f444c3836b13f914ee35390c686831adc76f433f876a0bfc7bf8e92853b1a8c91642619eee06720e3c5a1034106de14e876a81770fb44b989770176064c1f08113036e2a7c1e782d724a20e440e382fd21120cbc38e871903ba0cfc5648401233a1d8c2f68260867f094419f87e504ed071e05d81b7153e0b5c1f0811324a20e441e7897712e60fb4585924b0ece1dcc09586690a760b9c0e38a690ae61f941a045738b7a3a2c0dd813b2479071e1c881c68a772c2c54f82d7079e0fb456482510a7629a40c68b37018a477a29dca9f15920944585839107c2044c92882d7079e0fb46c590cd1d42419c2bc857d169215cc8b4855b169a14ec3f2827703ba0cbc1da8e931f4a15d61248edb1a96137229dc841112a2a7c12883ed0b721cb427e87710d4614ec05e81c309ce04b422e853c8a7721043f782a1068614ea2b9c25105ae0f3c1f68169102e206440e88410fce1e9c87482770c1a077419782f5076a1e348808e931e2615cc2ba8c09176e2d3405e812d006e1cb4074888d0a791d9e1f692568b270bf475384010ec646720dbc0bb02260f848ed8b3f036e0cae2788b50836f25dc4b9839102260f840f682ed0cd20cbc126907d077a0bfc0418025014a3ad205dc3ed14460f441c88dab153e0b5c05d832b036e04ac209881723ee3a2c44a8a690b7a45cc0dd8723025a439a0dbc32b05fa02ec1c881b7041645bc173866902fa092a0dbc0bb0656100417e8dab153e0b5c1c88a2307a20fb43b387b90f7e3a2c3f58593075e082c8b782e71c320af40968a69017a06da2c9c40105fa02744bb897320d60ccc197824f0e3a1c640ee9183233a09ec3b1867d2476164c33d4767a4a62a7a195c0bb1b562a7c16b8a2307a20fb4585832b0256495a195ca23153e027416b839107a225dc4b983ed13c61d9c173866924960eac1d792530f721efc3d488950f4e1fac40c84130ee62a5438c832b23060934161807923b92a561c883350ebe07742ad872304f62d3433e85b924861bc24f1ca9f05ae0e4408c82e70cd215a40c28dc91666093466484871c76371a3b3ca9f013a0b5c1c883d112ee25cc17386692496494c3df87a90fd62064209877306830d0438c91830ded0d0619a833303ba0c0413d867d2341)) (q (ReplayFast.packedGroup 6 0x3a3454a529f8d6e3fa294ec25f014e12a294dc3e708190b0604c82c0a477034c91d4a63826a04bc53142c181ee06ca0fdc6a3017a0b0208dc11b03f60cd28dad1b50edd442e0ec81d7057d3ff67fe910aa0df43441fc85bd20dd4a6630e869aa52f083c16052958e5a1dc2949c2fd0e3a1c648ce4fdb8ec63f6a35cc6b90d7617fa948d28b1f014a3e44a928f0d464342947c3f1031a3a2c44a915d069602f4404824f05854a360ab81510049442e160910b042a00921a5c3f30b7a45cc1a581baa3971d848e5528b808a011c19a4ef78b523bda33cc0930cf1035e1c780d69fef0bd47fb5289a472476287cc5ad07c243e2943c5070b294a0e73e91d8a5030d1c0ba51d9879e104a849c5430b86424a7cdc1ff06b131163e4859f8f6605da17dd06707c2064c2d68d8b109e1a848ec40d795920bec06b8773188a167c3c283ff07c210841648f9b04a2171c7898e93017a03244b9897716a20fdc35382a70fe622742788dab167e2d344279110a3b347648c649e383aa076c198459f988a035c17d83e10326071c564897312ee2a7c8eb825107ee171c3bf8b250176273c8338b490b3e2cfc2d6884f0d424634940810b1efe009403a8f8e8b3f1dcc0e38a9f079e104c40c883b0fce25d44b880a10b3e09dc0ee89e316160bf48838331065e2d3491ac70701ee43ba4f1c3cf0ee6104c40c87e7014209f433f82770c1a1afc1b58bf71b8a48d4376873d1bb2378427589e2a10b138c27084ab21093a062018e809edb1c7c7b6528182163dfc0e14c4581ae1dcc622924f959239361fb8e4d14d1311606b8773038e3114543924f14762a7c1e78413102e3a2c4468ac8a4d302f4351920ea49f311459250498b7a0fe482451d7a4d22a7a824ce8b112a4122622c77f01ad1fb6197862106651e5e201835a81af4a1c8eb8ac90f2e071c5438c45249e02ec17d90e907ee0f844b98977153e0cfc12883cf0fda0cc4199840d1b8a2fdc0858819246a3dfc1188d2901ae332a927d28716490cfe2e3833ea1d30f8408d8335008e06aa3f6c9cf12ee25cc2e383e106d62c2c33482fd0ebe0cc419987370e66012c0fa810b0bfe46447bf84ab09c51fa603a81648f2f071c9438a87188a2b2417d9067038e4a1c8eb8a9f25060f844b98977139e2d24927871d164a25dc4b983f70e0e071c5438b3f0142167c2e39279241619f434f90e909561fa43f687e709c620f43cb8819017a45a4074836b02e22c2c87791071699493e2d6884f082a042c94044af880612ba8d7c2fd235d475e0e39287150e29a48eb8c44a46b1f9c91a878ca3af071c9438ac907ee0bec54f80c507c22cdc8eb80990142493c0d851d784a22a1c3e387cb0fce1fcc15386a32512482a543d1d7150e2aba944c67d21d22c9288ece8b22394a1e85c82fb07c2491c0e3853b953e2b245348b51059a09441fb80c50a762cda942c603174149a61668ac8a46f1f243d981729b2f365c0744a8785a20b345434f0987da104a77cc0b91a053516900827c85f70bec511486383fe0d6a3f2c117246d0bee43181c724ce3c248eb8ac9081202ec1f483d1038e2a7c12887e51d1625dc4b9818b06162cdc4048a6905ea06542e3926907560ecc74991851e2602f406482fb21ee46048cb819d0b2e2cfc5f980f7094a479c19a8eb11a8a3be40238ee69e133c24592522180da057a3f2c3d70f721f940ce922104ed49a61eb83310666077407b9268836f0fbc44a87fb036e202293dc10f066549c61288276a46b0bd491a8276a4d349a40ce522181ee4882932c0491f013d9612883d703161e343e3888c90c7218c5114d059ed600247c04863a4ca071c54f8ac9059a218c6828c4585e624de3c2812b1ba5218e04e83d703160c2c17d871f232d0bee1fb8251059a1ee43df87a90f4a1fbc40487a70fd6206415382a103a603a413e82770d561aa402a860d005a07ac3e8882120020bec622893710c5341605e926525062b240628a690b8e3a4c1d583b520a61c7c68281d5001e3c7c1974d058e3e02f40e38a9f1592031453485c71d260f941dd9053032a0b3404e83d71eca49c468287a91032104c5924f658b8e49ec21b8f8e9a0b1c7c05c85af1d5a49e4682829f0eca33ec7b28d08a50702ec59252819efe49ea93fc4b31c5949f61fb86a7054d49d61ff8e92a4db16a4262526594463c260e38ac924ca49b47cd8251013a2d441fb86a71e120a9c3f791ac9e133c2493a4d1996a202e434e8b3f0d02346293dc5c724f23fa2784c3ff1e1149e638e8719232149de2e38fe8a4cb499493a41c98b8a056c0e4526587fe499293acac9038e0fdc7cd90d91446499c5348b51018a457474591aca4e7171c74d4f09817a3c22938c3d72286285a8d6c3d70f721f948a190f718c242cc27b8b490b2e2cfc33e91ad166549be0ff82a0a4db0b541668a9ca4d719a437c4c3398662cda934d20104ed30ce3e387cb0f1a1fcc6194f9b838e2a7a04ac591012a12ac7cd5267953e0274511526587b21dfc2125263871e421a930c7bb0821497e27e842b8b7610aa92ec25905be0a2a3d8c7b102f5494e2d09252828b051482952598a0e153292bc5a107a2494e07e81a0a4a33a3459b524d9e923b8a742c3df03ee3a12924c01100460492923c3ff0849490e32286bca4531c8c09692288b0b161491fc0a5012d48ee35b82c0996b) (ReplayFast.packedGroup 6 0x20643d48c611aca2cfa417c0bb113a371209fcfeb0706438c07c813f15920e0c334882f028e100c05d897712e61be4346869323321d7c1ae8563060a1c82417c82f0176227657989cf06da2c92417cdc5054b0b44592413f88060cec87189cd028e2b2487189cd02d204ac0da8b231b3a2d443538e5b038202f426c8e5500c213dc39782a50fe622746d58463105e04fa591cac705aa2c8a4e6c12b017624dc6f18ac7139a0b545574feb959202ec57990e307ee03e4176812b0706288c164840307aa2c940e48fea939b27345785197874e0bd495e428d83de02bc146511b8bc61af2871d0e301f13afe1ff8ebea1c70bac1ff90cb87b63d7285cc13525710e8e181835c83930fdc3f7889516a242dc16a86a70392056c05e83a303fe0a9285bcb511b562d32859cc61033a0c7c59f809903ba4902814d1ab1ecb158c2ad8b429d9710bc8144ebd826205da584c36716113a3e1f685bd0eee3a3c20980bd102e3a2c44a81bb22e6434409687230d463af24e6cb2306da2732733cecb033935061fe90b69a330fec682c37b084518fe31f85fe861f0c5c1878d4104ed0aa61e982a886a742cc900911a82930fdc1f98aa881f305249338a23153e29a407c8d05164a0d4c5649267153e2c9416b82e719fa0fac05d8af30cd23464585836722d2371440b83991d162a544e74d1984160e0c125803d23490d4e53482d701760d4c5794d05953e288c9338d0507fa0bc45348ff716161dfc68c80d7152a399c4e783af07263aba68cc0bb15e60f5c86587c69a0b2a7c05d8af314d22b248eb835387ea09441eb8b371eca1f1c3d487e7033a094e189827681f3052453480f904a62c941f58a9f16a20b6c51183d724ce04ac3c285bd0826308c68c8c251d1e205c40c80bd1d1622543d481bb22e643448cb812d0e461a8c5f98b4d02762c2c1058ebc84a72a7c5a882db14d2499c56482f3018a33f46828d2681f305245348a2324ce2a7c5a891ad15920b941fe83d701762bcc7fb8b0b01f23b7c9478b4d0f72465c0ce80fb0aa6273a07cca9f05b646b45648ff7161602ec57982f707f216f417283fd07ae062c4ba89710ee60e5485c842307620ecc87187c70f921ea43c687ff0f2a31848cb90f7033a094c59f856f01f204045f98b4d02761cb429e83532053018c8149038a1c746ac91e4ff787f216f417283fd04160dec7fb90e30f9a1dcc44f8423075a0ebc1ad9255057d46b606291ad1d16035a912c2f10ee63d7a88cc66d0495438e200820b05ca0dec7fb87cd113e45cc86887230d46438a7fbc37b05ca0fe42de80d7037602f409682a385463b3a3f8ca4106ce292233cc2f1057b1dfc7af42a3877a45ba0a4c2a324ce288c54f82bd0291167e2cf87bc857b2c941eb818b01762bcc1f682bd16160bdc1b38679102e2024127825115920b9c1a042bd964a100c1f682d707ae062c4bb897301762bcc3348383256e104c8b4877306da273c0a387f115920b9c8b7820b22320ef4181922505791fc605d8af304a21fc43f392bb0f191fc6128814708061fc40e080bd054e0a8435181ff0dde386433e8ff682932a7c1518a2324ce052295bc3d701762bcc40c90cb8f52465c0ce80fb0ac6273a0a4cb51164a0b5c1eb80bb15e604ac1f691d9102e206444a87a921ee06742b680fb213a273c56491f702922c2a811c0452045223e181916e8cf30f9c8b442b5856a19e23fcc7b90f7a20243fc90ca8d870dec21442a39446499c05d82a31616223c3bf8b510d863b7456450b995e6273c1b48dc48d872bcc1ea818b0d862a7a447c3952172223c95b8ac8911f2a7c05d8af307aa062c361c2510d8645dc5a6881387de1a9c2dc88128d870fbc54f825115e60bdc1ea818b139e03ec3e0819c85470e5405d8af314460f5454f9267257e1dcc3bf8b5105b60a8c56482e504163a1c44787230e861ce44e78245169a03ec0ee85b9033a1ee43df88950fd61da4361827aa57f0e5454f92b71592475c15190b9a1722d42154c7b90f7e20243f592ba8547094405d8af307aa062c1ff86a7235a0fdc44a87ef10120a8c17a81ff1d020aa41ad4e8784160b941ff8e86a57b0d6c0ff82a2a5770e9c1868276911f051c44752b987e61cb444d9056a56f0b9421452b58e0e1d7a38bc2150579150618287170a810aae1558fb8a5673a2c44a9049077a3b921d1c35f1fde0aa63918b4d0b721dc2152c2a907460a9288ac15721a50526095905702922d32411d11510454ac635b86f4a22b445420652af87aa168408181a0a55b0f9c2084ee587f23b928d5c3f123554aae3d481a0a5531ef43fc831ea11f04ec2dd8351211e06ea757c2e907fa108a190c40d1d5e0c82953c3fd05c2108a05ac01d001e02d2952c047008a0cba950c0dd19911c5654a89cc8e2303f465745d58e2a175438851a3879e09e25bdcb7b066d391e8a28e47016d4576199804b066145160098009016d1cde2de83f90375071e1fc913a81af0fe48ae40bb81ae3b7405d8379254102ee06b92a108020bf49528b250176273c53483eb038e2a7c16b897712e6451440b91d904160d6c39b873302560b9c3348bf5048a07d48f691a2a28b16f459283eb1d163ccc0dd914516994a869528b250176273c53483eb038e2a7c16b83cf16160dac950840ca54b0e2c06b83fd07b20b942105145825a4512951c4112543)))) (q (q (q (ReplayFast.packedGroup 6 0x7be0f787d69ad302ac08881aa9a9311d4397435187ce0d4259bc01b002a0352578cf49003e03524e4c319062e35a24d9c2f707e2423a447c3931a91204e2d681111dc9050e0a1888e881f103c82b430f84a2204a154c5c523e106960c582a9061e069249bc3e323b5208e1ff8d8c82930fcc0a447f187ee2cda29dc4012565072691b81ba80ff396c0e4853b081202ec03f8af105ba1fc416f89368fe3102409583ed02ce104c40b8edd0fe244ec585407f8a76102403f8b5105ba24da03fc53b081204ac72d81c905920b7c1cd8817112a2d447348823052a01fc0c985ad1bc60e6411d822f047a33646db8df9184a370c3178609180a2084435865708ea01ec24089b31be2415c2528543139139a61568223044e39ac3638e689dcb02b40d64ec7879a0f3c53c4e8f8606275272dc0bb15e614ec0e48b5105ba082c1e68e8f16133b74534489d82b641a20e4c1c90a7622741cc8e5b017615ce2b98af295e32c245784e5b881204ac6f1489d8a76102405d889d16a22b2429d840902562b1c1cd8817112a42dc27b855916653876928840c839314ec05d8af3081204ac1c18ac707da0f342098817249e100c0e48ac8991714142ca4c39a28a411a0a2cf7f028a00925a3c50701ea0f042ca4b238c8e3cb229dc53b13fa2c9257dc7710e46465a527c25107a61e32510c3dd1871285e34a91b093fb0bc47af49b3936601ec57d49d5870645ba4c3c00b003604a2446c0ab036514ee03f888d0a762c92473c40104160fe42de916f24520d6a45ccec70ce6446a29dc3951a9201fc1ee8d410a75218e3e387cb0f1a1fcc17a886305411bf637e8720911b2c941ee83ff072a1092411c69d1bfe1cae59f8a9f0d022d42080c1ef02011c561b391c0874f0e0c1ad435186ce208a1a7c1f104890c8600e801701a90c261d382f51f360a820dbc36906a104fe1f7904a820302bc14440f98ee6417203fc0f9027e0c84591807f05be02ec080836507060e640db83090e5627d2184c0bb15e60b7c12c83d516160fcc5928411102e20643d48a17111a29a404c8c8b147506de49b81b7144228120dbc30907f202ec0db83d5164a2c2c16e84111d1a1c52080c0f9027e0c84591807f0176293c5798a2301f2239c08081dd069e2c942b983ed07aa104440b88191d161ea49578b0b205229a21a7c0bb15e602ec44e834f0e57275450289fd130e0fe41e692a2869f02ec44e83d516160fcc5928411102e206444a87a9168e415c45c80fb0aa22722080c0f911ce0b7c33480bb048a07fc5798a230d7e2c942b983ed07aa03e41328dc51bb2369c2088609102e20643fd87a916160bdc1a7872b0ca621b477788511c3a04040ce4e5587f24a8a473c2df0cd244d410584011c261bc41228fe70d62239c0f885ff2332299e182835a949f01fc16f80bb0f0a24dc6f181b706121bc4585836716491bc616f820b080238aa184ca4f05ba299a0dbcad905ba2bc203fc07f02560e6472a407f8176396c095807f075a2bcc51181b705be19a405e8ee50d460ae4125855b030645bc5858a6921922d3203fc12b1cb602ec5798977144601fc0dbc6b705be09647678b0b0cd21dcc37886950ab6158c0db87b91d1629a48d58b4c80ff0b7c33491350ee6096405d8ee505760ae4122824b03e201fc8a491830ec21c0c1e4830506113b9616f8669139a1dcc70986f116161a547ab8b2506ce2cfc04f8cfe9cb704ac72ac6690d6e1dcc16f80bb1c261bc434a8af31446273c5858a170f723a2c54a8a689c9b15e48134e1385be082c2008ec29b3b0fb48da45098a121c1244dc3f302921cb409a889a96871d145a14b478fee0bdc44e831e96871d3c382486590ca090a591cedd027d1c0e3b0830707910c2618487030ebd28ee74588951dc90c8609f832101f1285e1ea8c61167d22e69578b48911b0f540ce80fb139d1da6351876891030da418f432187fa0f6c16f8f5c854b0fec85141b787aa4abc50b41498b724a5209fcac901762bcc0a4813f01f2288c51d83cd054a0b440db82ed0cd231845348b3f166e1a5474586f9102e1dcc20942a58f723a2c44641b7881204ac7264149827e03e45648b2502920e541758fa31c9905261ca82eb240904fe564813f0292438c5a181b70f0a288c33480f905da1dcc16880bb07a2104c40c82a515e61ea49579244854b1afc6e48af30ee60f4420988190f5222749578dc50ea21d1c6e78dd10c0a1bec3158653110221b20e7c2f706ce0c820dbcb43027e052487180f9036e073c176866914460b4405d82a515e515ce1b38b0a854b0f440a48b0b06ce103440c87a918c22c8c59f41cf85a2052405d8a2315e604ac1e8841310321ea440b8895255e158c2ad82a4836f0b4407c80bb036e0bb457983cd14462c2c4e7889d05ee03ec20688190f521fdc85941b785a204ac49b82d10ae6205c07c8265144602ec1e88af3184202ec44e8de30476088c117823d19b2370c6db8df9039e0154317802d0c123c943e88eef104221b4800865705ee06dc03d88090e4e22e47094b43a1c62c92591c6950df10a965a38dab168504fe7f590e3027e0a94564482f86da498483642a58f0a0fdc152882e939b07bc041824c905f1dcc1c180bb105e27345118af3164a0f542098817103222543d4876f255e16e47b249cd8cd203e405d86a314462bcc59283d50826) (ReplayFast.packedGroup 6 0xad420384db22c6362c35080d500de092a203d1fd1cf10ad61c780930dca135437086dd0192033c15a840709b7136c27d824c89b7136437086dd093e11243a2874f086a4a4480c857b23ca400c8c84407a1f2473421a874f23ad0ad61c7809309b61b9435b86e10dba172415a85af080e092c6a591071d3615aa203c4d9093e15a43a2874f080d0ad61c78093056a1b9437083e123a615fc58c8d4b0495025626a85a924da113c7c09018812702541c780930dce1bac8c4409381261c7c6c080949413161c2c884dc812b024c38f8095071e1dcc833929114121bac6c99067017a14842af8a3694130e3c049871f20ce2c3a19fc3d91e9504862ce8a0c812b0e3c04985c70e3e02548a783df14120cc419a81db02420cfa504c3df019e03240ea81f71efe478493d409581261c7c1c790672522033c06480d30b8e06548a78a09094a16a478e901909ba1b9c3758fc307760ecc04a8a549413024c833877f01a61dcc2908a090abe024a04ac5c71e26033c069819505fa441c04a90d309b92c660ca91ae8127024c1768b1896b738ec14084c89633024c1c7866923110ade8fd841485670f440d1411783b20a2a084c59b0b322c62049c093056e0e4415986eb0212129427d8b5b0ab61d3c19a9291022e132480c84591ec6178c8754b5b87c216b487d90ec8213024c15b82b30dda042405e87731f3628da084c3910b8e03248a7900302121d3c3f2829303112c3e9488e78956b16644b24a559db6092a15bc09314aa129415986eb0dda0e3c55a82e7056d13ee71d91cd23aa132215bd163166e002c15b806f1ed6035426486a108b2049492542b7849213ec15b4ab5894a171c06980cf229e137480182fb056e3b6c8838eba856f3a441248f811c761322159c09314aa129455a838f0cd21bcc33e86910d1608248cb824b049a01bc15981f31c762c3c7b184dd1ac6161c7b58f81056e0f8475a918c961f10dc3258ebb244e17fa55aca55094a171c26e838f0cd2465c125824d0c9607cc6134a5581262912526c057201d291627a91b093cf19f410449df879e0fb4165841293b3279c4ef82d113b1279e16b82cd13cd282627a84ef156a28245874a3789ea13bc8e48a548a47192c88b41098b8e453c08444fb9c76473226bcef108a61e2c30f833489a7185422c40938cd6024c17683cb83da0e3c12640938cd61dcc66482f10dd60b9c0498f63093e10d41c785690ab21d143a784d30796101e2698f8120323eac22d83350492178c0928f1f00de3b8c17f8523166d0f2e7b182c9017a0f841e5918d0362023c7b391d7094a033c03784dd080e09246ee85870b620c9c89c824f09ae13ec33dc599163d13ee8e48a37148a1cb452644d787da135c2b8859914c22a5c5608b03079e30ca26bd1c91e2e0f3c51a44d383e6013419a43cb85fa0cc410d835f00da3bf2131ce8d23b1024e66482e70dd60bc4164866b0ee6117421b84d309ae01c42358469071e15a424587450e9e0f2c76d8e91049207540fa80931f0213242e480930b5e3e048d280bd23922d6c7aa826314a63dfc28485ff0ec619ec1db91e684c7451488e4093a3ae024c06491e3080e098a1e5c74f0e8a0e3c164877305fa3bf40eb821b23d60cc419a862523c60eac1e583e101ee17fc1ae91a5168604b427d911d0b6a172c42b885910821ea429c81a1140544762da90b787da3c5a77ec35b06be100c77e4cc98cd61bcc1c7824d1992127c7d584c11cf13326335838f049a07cc125806f0efe1bcc33e82090ee610dc23485690e9e33247c08e78984f135c21b806f01a63dfc61381511db5332605e91d7011e032406586a11f36332488e8a389e1f013c85b4a378b6a3c3c83883f707e628da131c2630bfd47c62da8f0e9cf339e46644f5585fe3d528edc751066d3d561e083011ea9475e1f091e106660cc40ea91faa39b16b426251c987f244a2801c1d5200537766ec8ddb1bba36ec9428dd6a32f07548cb51c79de20cd28dfc2d705a223c288ec5b7225209fc1fa85cb155a268488e88569f8716a45f98ee71c6211cc22785031f8545362f5914ca25b178c896411d8b6e04740dc51bd81be446a290c59d0b36284a005c00b0012035228cc5210a3146d62778b0ea36313bc59551ad87be471a8d2c59d0b32286a8cbc1d704852e066d382751bb52d6e5ad80e31701456630d8452a293186c8df514587a20f3c4f2513b9a52036467f4cf399e6036406e8caa99e733cc0718caca2374a8469350e38b6e04740dd50c980be18f2084c11702123dfa85bc3df009201348e44a398bea28e273cc0e501ce32aa664d1cd199128265048e79151942ce23985ef0a15428e036806f23dd423e2cd8a5ea0970f3c47d503789ea2caa814c29b052e36f251cca2b059a28e23b5c6950ed5289e2778a928beb0b5c1688a2684c70f840c985f504c6472a813d1590379405e1fa91289fd718d443d4fb987d2476451a4ab589ea13bc55a4f9b8b36166459d427f8b6e0fac13f4f65802646f20dfc5bb027606fa7aed1810f7647621a9c0a30d020d4a3fcc18b02061fe49574f57824e353a796c10325524aba682c2f7149d2c161ee8d04931b263458247ad805e1eb2772c5ab03612bc61908af10bfd39ae0329017011139a61c1820b1f723b3a72dcf5303fa18742624a63966e48824c6ca6313191f5e00d8303206d)) (q (ReplayFast.packedGroup 6 0x2f825d9d01f1e8e2f6a5d5c62f1c2e3ebc63d901f1e8e31c2002c21f046208d480e8bd51a3621b476a80050c4e18bc5d59012800b087c1188235203a2f544108761000a2ec47e9900106762ecc5da8bed8c8e152c39d4bb59e4e2084717900106761d845da873b0c823d1c6484bb58a62119c6034bb3a03a2084717823517662e9c63b84d90a5631c25d9d01d104238bc7938f4d176a329426c8f4719292ec610f8bee97570f041dd821f046a407c1ad84370ec61d840ea90170bfe311c3108c531a1e2efc2a38bec800b001480f821f1755001610f80051757301c0318bee800b087c11a800517de2fec1a28c1e800b10dc10f8235046240745ea88210ec61d840ea9025206640d47e982991766190c80b85ff1756187400284b3176140d621b87630ec207545d1829b18a2190c80b85ff188e187400284b3189d40ce10180df1745409610f823507820eec1ad8e9c97ab20841dd83c1188231643198bd5204a0d6c63583451e9a3e1402d8c5f174a3a76249854703063a72812cf27203e3d1c62f501d8462087c11c886b203a318c620862f1a3e31a432b86071f62317280ec86b0472346c60650178ec61d840ea84350c4617fa5d7c29709b22eba553cc4d068a0f141dd8643057e326c14c8493154d404e316862f18913f0e6468c8108f62dba7a5c6070c0a32127a4c26f1e493d1602d829716e93c463bc90aa9d5f1dfc1c58eae9e1f181c23c8f889e130f740d54efd86361c4a5bac62f16e93bd607e859f24a53b962d28f989d230f6c17784269d0f17041ff8f129ccb04bc78d8369188938d62528ef49bbb01940444d6380a601f26a6d1f91ced33ce3ba8b3299930f747724b2989ea13bc59445d59e8a1752154c3ff055132b609783f121c50c961ef83bd064930ce8368fdd1e65309e17b90b897530b648ec41f983f2138258cc3f723e11f961bd8e868d430e3c904438183261a820dfc3f1037d050e1c08142871b0e343f24b0f87ba491a08fc3e1023d278e01b8ba887870f54889428f8786082433e83b1051d274e01d8e348e07197c81a46ed87ae45d22d8c07521a5160e0cb87028a5f16d478885ca8a47151c23644fb886e075c291433d8b3a235a15ac3d7034504661d5835c812b15a42ad847281270e4419e40918ee61724049809513a60b2437286eb09c239343bf82b50e9e1d6c3a28091094a3fa480c90b1230e16c4945848b0ad63aec8338b0f066a0a0419380b3003605841af81190b9613d40904119823221843cc91451e11046629790ff1515024604989d30dca160c2e486eb09c20ad43a2874f23ca1d6c21b8e4d0dda2c641f090670362463487489e3021613ec2b5846b0232122c05b809123c617fc0fa86249633024c4e986eb0e9e2c6215ac09313a61b9472684e10dda1bac3ad85630ad2156c75d8c27056a42c2613c9d30dca024c3a78e4d0dd63a8c58ccd81017233ca587c52724d9295630f845a9407149419949f9818a405a4e9c093021d1b861f58f328b5f01cc7bd452f93f2280c76f89d28a13031490344fb886e461c238901288db01d423943278026002405943018c9617fa17fc5b70f723a2c06f81bc856b38ec12441f9a30e11ca0fbc4c12291043e88d91bd01ce32b204ac0930b8e043c1ef852f0dba1adc35986af0dca045c0fb82b50eb61d3c3a285630aa2353404a81f92066137c8f284390bfd0ad60fb852f0dca043c1ef86dd022e1b842e380930b921d6c15a8f8f2066137c26b84390e9e1d1420391e523210ad637283df0dba045c21b92791a9a0c040fc82ff2322489c2b541f78abe14bc37286e10dba043c2e380930eb61d3c3a2856903ee3e3c15a41f79a9a07dc0fc83df022e10dc236830123220c9c2848125004a3d3c052828e86030f7c08b8d4d066607e418042ff8302414a08cc4e12462122c203825c812b025427d811906660ed417f85ae946f338423c8ce28de7398c23d8e648a5f043c176838f021e024c2e3852f2311101e38e84068a5f448c1ef865d0cc21d0c3a686e709c6045c2c591e504b9136e7878454880f07e4312425d8bfe097490c411985fa100c88a91ee821f171c0498407023214bc37086b30d5e1b9438f85510eb61d143798f8f203a40cc8f284db021e469c7a446f38aa2171c8268075038514be04984e10eb6101c2a8871f0126171c7f4811909f614bc27145af8fd20702297c58b0afa136a27dc10f00ea414a26dd1c70a5d13562f184728233157c203410f8232043c79e9052880f171c04984d50dba138c7f484ab0eb61d3c34f861d080d13562e380930b920e3c26a86e50dda138c2c584db0e8a1d3c8f28edd0b8e138c25684e12246025480182491d2207d4842920d0ad5136e2e384e30956162c89192310e8a1d3c8f284db03aa07d42ff44db8b8e101a26ac38f0b8e024c334824d03e613543a78e9320a60ed41d5833303023c7a26ac38f0cd2469c12585c7012617243a784d509b615ac9138fa70de6409435986af2499136e1c78669049a07cc8d3824b0b8e024c37984db094a3e3c24591cc89b71acc2e3809308b6127c23682191d25135684483b51d25101e74983cb876a0eac19843018602464204acedb1f4e3aea049c0930dca025437083ca856b127c3a78fab1a99045e0ea8116812b024c37286dd056a419c04a80b91cf10ad61c780930dca135435b86e10dba) (ReplayFast.packedGroup 6 0x92c10090170c4e312419c8c9506de21b443a90170c823244337868509623bc42af8faa86df405c313860306723254320892719210ce64398fde8403405c35f81fd0402312464780550c061b046488641192a217c23a8e3b0a4e14945e2885d1925080680b8623086a1d8c2c883c70b0e15fc0ea8b230c86080465286c11bf9080680b86430d8e327c628860300aa217c23a8e3b175614945e4885d194502165e3885d1941000e002876107760f041ac82010466000c5b48c4318e62f5c317808518f60dbc25c8c6f1a2a119c19c8c7088cf18bc02a886b10e2208479387a11f0a119c09a863c8973405c3208c770b0e075421a857f0ec616441e38623164631c41198c7309721d0463c44b98c0a2e821b7c487090231bc6388647202d0216002800316d2310c02a8bd7040208cc63983b307823ebc3f088210f4221ac042836f08ea121c2408c6f18e22eac7a98a031c750dbe8988c79221a2f040158e36810b0804119800318e6310c5eb8faf104221ac317800516d20a0c63a84891f75009e01486030971000e1008233000602140138c4d17ba01547ef816f0fc21e841b78c81005e121403e436f846631340b7836f1ea60c2c3ed436f84660a040718b92804f0804001808507820eec1ac802706de07f431c8bd3189e0d1c0b786030d8221544da8475090e311c2b18e3a8c730dbc31580851fbe2084435892703fa30421b7c0850d7e0bb41b784890cb10dbe435886f10e2208440387a11fbe2f4c029834702de0dbc31e830b1ea6311a013c0030c560804042872304660f041dd83590c72009c176887b17a63144029816f0dca1b7c62784890c0619543af8871221a1e845df802b00f921ee31c80550912225a013c63903fa21ec3018bdf004e313a43dc48910ab215402a885e90ab2f4c1a3816f15fa15a44da46398d7e07f431c873d8d9a313a31cc6bf03fa009c3668bde83fb1d8c31c402780aa3d34410886b0fc21e84315816f0fb60c2c244885f00fa038c7dd8601004e07f4141828117290216119800516de2d8c5ac862f010a21ec36a8b730c862db442a85350e7921ee7d7882110d6017c3178005112e194c23a86070c0a2dac5bb87df8a4a38ea36ac7630d7e1b045b8863985064a62042c005202e2dac24180848007080411983c107760d640028761000618e419c8b788c731d8431c8c550673191c19c463980aa18e43138647193a2f94319816f0fc220843d0886b0c7a321c43d84751c76149c2928bb08c7b121c7b9463980aa10dc3b1876103aa405c2ff86010c721b5419c863d17c91b563b086d48c731d8431c86d58672327231cc761090e321c19cc5450e75000e100823307820eec1ac80050ec218e480b800312461b547e1873b202614c419c8481090e31fa19cc0050e7a2db2001ccdb0672000c5b78b631a8e2daa001c3390006248219cc76117ba2f945ed8bd920261cec29884671f6a3c3a001c34302de000c42986331919000e3b087df0fc20ce43d0800300fa14c4017873b190d24866268bd31892311c0b78607205518e60028cdb040208cc3138639189a2d8c5e98c4918aa12043208c5112421e844388d1f0e82314a490c16f0902038c03e8b8700560a045df910d18a6181441646398c4e001466d8201046618e43208c9d16f22f9464a84810c6605bc3f088210f4221ac43dc0e300fa347c5cd802b194e0a048868bcc8c73189c0028cdb040208cc1e083bb06b2193431c834316b22f745ed8481202a248239ec475000a2dbc5ac847910f62dac5ab86c58a4e38ea31cc6272002208443587df100e178c11980050ec61b144908639052a0b7c173869b0e7a2a9c5b78b7316e2249e301912a8e7b189c002873d16de3eec5b8473d8bc6189c0b78893124e0dba362c627000a32346488f370d8a347c64b873d192518e63139001104221ac3f087a10fbe201c2f18233000a248431c86bf05da2524553847d16dd2a9e002816f09020dbc7e1830b1ea52526002865916de05bc1b7807d124f0c2c01381fc92432d645ee8be109021b1468f8be70e7a2f8a31cc63908ea417a31ccaab0c722dcc64d848115fd18e63538b0c84030014125865f03aa0f041dd8359000a092c30b87490ec61d841d985870b1a405c2ff84370a9a1d4c3ab866d0846080436a89230c7231c462f8921192d18e6493847b17b231bc64285350c71249e5b48b59068a14d4493492396f2325423d8c868dab2d8c624847b188d08062c3858d086e15341e083bb06b2248c4a4872d18f631541a18be4800b087c1188235000a08045538b9d08ea407c36a8e3b1f62149c23e8c7118922ebc5ed46d5a0262ecc23c8bd9188e31bc62e8633104221ac3a2874119123d2c36a86529767404c6388c5f18922f6c63f86330c0e208443586530daa1d1464b4bb1979a3f246534baf99263f245e24b9d954e080400282350462087c5ce4bab8c461e4a5cecbf517f6307c5e88bef09061b5c3158633180220847d8886b183218143294aa7800a11d4020902e840308e46064005846a08c410f823907760f0480e8821000a31cc6268c6304022f745ce8c8d203e124c64e835b154e148a5cec0050472407410f852b1899080602f8853068638bc6468201175e326a002d01d1e4e208411a8231043e2f540028bb11fa618bc5d58bd7173a2ecc5f283451f0a080c5ed829909b2))) (q (q (ReplayFast.packedGroup 6 0xdc602983708883182432a4371805a05bc03e435787ba42d2110c4b5207d08063068f4883fb182471241f580aa2dd20f9c6071a1e1c4c76a85db1a25017602e8ffe8057015c7ff402780ae00ac0b8807c800b161c2c884e6800700140018221004e0d5c325901703e6120c2428b6e83e72dac2448c80810b014c0b7863c804f07f404280030436075401386210602039c62f402783fa000c10d822103aa07d401383570c960c0480b860103e61b3432a886d1daa0cb41004357810a301a196c02f0f5d009e042800303aa009c3118301180d009e0fe80030436009c30e80e718c9009e19681f503fa0214001821b0ec607541808c5f192631fc36b8d1f005e05fc4368b911daa3c8c2588027191d0c063b18761086e0c02196c085000608843b1876103aa323464c84370c960d5a0fac1fd010a000c10d82210ec61d840ea8627202e07d41968c8d193210dc1abc61d0bfd0cb60018221043607f4313901703ea18ac07380850006086c3b18591078e161c2bf81d518be31ac63284370c3a2c8a0fac1f50da21b3463141f583ea08060738c5c83eb174c01784b308823b54436865903e7039c6314085800a02145ae40e18a920d5a042c0850006088460640858006086c3b187610902038421a86231e82021432c86d70d8e319a070c4810006087410d8201065a31646378c7903ea07cc0f68f0f005e21b476a8fc50962038406d8b8d1ece2e9a196c057201e0cb20fac6210ec21c842868f0f1d9207d2196c201190a0cb40b4817102de2f0c5ec85291dd90cb61008c850006086c62e84810c5a015c232883310621e8c438807d01c621a40158b8f19062f0c1968c3086af1d8432483570e750806240862d00ae08021b7c86d0cb1000e00181fd800a2d720fac607090e3bea013c2870d3d000e001822f01ce2fd2001c02700063032014c55f0251009e32f81d50c2e009c0fa8bfb0ec61d841dd83c1202e17fc0148c490e920d6c64a8345125900a6014847b227900a60148749190d00a60148c4683eb000c5fd800503aa2dbc30b865f0ec61d842ff81f50e922de20facb6300530eec1e08723068a0d6c49640278ec61d8421b863e80072fec00180050c9e092c014802716c62dac31786071c2a2db40fa800100b62d540fe86530daa13645b941fd8c5e21b476a800503fa190c5b986d5000a05fc7918b5309620ce602382811ecd07f621b87630ec207542ff861d0f5e2dc20fac0051c2a2db4317876103ea21ac4108f4d20022de419d8bec83eb001470a8b6d00ea181c317854703ea2de442f865308ea1b548268b7283eb1a1c448402780520014327824b004e015c80784810c5a02140fa8658810b120402b9014804f00a4002864f04962fec00181d5004e311c02a80851fbe208443584890c5e225c0facfbb0d7e07f4641408598fe1d8464380850a96191c44886010e7611d419d8206804f0014327824b0c0e121c0138ed510da196480d86bf03fa1cf2013c00317f6009c1b784870c0e3bec28683390f4221c432b901b0bb6314c0fa8efd177d0ce60018bfb004e0dbc24383710672116c6298d0f177d116e24386070ec20154103863d067605c45f68bc486e3181c2438efb0a1a000c5fd802706de03bc0fa8055040e18f419d8169180e151c3f441f581de012c3b18591078e161c2bf81d51892315421b8891164615a40fa812886df121c30383bb07821c8c315835b0cae21b44358ed510423f7c6248c5300ea343c5df854701de06040b24027890e181c01787630ec218841b7862b0cae21b443588711daa20843d08efb08823f7c28684b10e4207cc0f6832d0d3e2efc6278171004e01f45c380511ece2e8a1b7c621090e181c3b185910ec20f1c2c3857f03aa0dbc21b85ff1646189c32b886d10e23b543d08efb06721434196872086df1d0464a433998aa2f3402a81710c7902163b18591078e161c2bf8c8718fe10dc591406386e20bca014c08500c6120402b862317f61d84014836f18a61494390874f065a315c19c8bbe86df405c31382019ee2347a014c063010a405c002864f04962fec10086410e820ecc1e0836f16f63d4c140802908b605c40718b7e88b712047e74029805200ac5bf436fa02e189c311804f0a4e116c240852b10d6347c65186c701c6456c5cc84c11941080604280630902015c80b862717f608041b78ca70cee347a1b7c6230ec21494390874f065a32a45e683398da600ac0b88fa90cb108062408fec80c70214002864f04962fec5b180630402149471d84750e821d3c5bc8b7d0da6225a100c063202e00141d983c116ee18141008e3b0a1a149c5ab8b7b06363d4c176833916f23d3437d8886867319045b986d515e90806031847510be2de45d0864116e5021680b8623086a0014327824b17f61d8c2c883c70b0e0eec2bf83c103aa02145b18b6d1646190c1ad8b7916e60d1436a800507660f045d5848b16ae38ec2928b7716f60c6c7a982ed159d021680b80050c9e092c1008085191e0a0c89684c101c62e42042c20117f60014327824b0b0e188c0ea84350afe1d8c2c883c716460ecc1e08bab091638ec2928b7b1ea60a0c62780851bf90806002864f0496188c02784350ec616441e383b30b0e15fc1e081d50cfa08045918bab091638ec22b852516f63d4c17682eb050245f43c2875e8403180c5fd80050c9e) (ReplayFast.packedGroup 6 0x200a4bbc367255925064a08bfa92df30343ab8c2492bb0dac72a494186323062496c00318b230b418c8c68923b000c48e8c2f187e0c6c5de491d97960c6418e8bc090eb000c43a8c2d171209d463246e78dce1a6a487c16d134e262c09d89ac853f0a7c02d8b74862b0c54527881891ff000c3048605187d23be0018beb182a30347ac8b8290eb000c4778875187523be137826d1729235e36e88b89187000c1e28591076615fc2639146912f000c5f548878eb6309243ac2711709217e01f806702fa0222265c0110b4e16fc06484cb07760ecc789884f1d2a1052265c011094a169c0c985bf0b2a132c0568f7f0fb703c4758871787561052265c5a70326132c2638c7d1fe50bfe1f583d10b3a068c3d482ff243d19be1b6885e8c03132c63e8ee6898b0044200825905fa3a9c7528199051e4a9401290a30e2d10e61de83af065d10de0088bad22950cf60068f9c80470ddc7064011802215a443a401f85ae476200cc2fd2091004600f80110032221c4bb4019804610dc2df8f6300221dcc2e84011802218044bb4011803e25041f685b5002223fc16b83cf1e2e13d42628ab480230cf416482dd05a210e43ed890f0046384c4618857112a21843cc892d07da0064008836b20ae10444b7897d079a19a448e838f2312156404444398cde235a19ec33d0cde243c46b88c30872207c40a87dba0c2225c3ed4439804639cc709892c867b10e43ed8897067910e683088571d161fc421c88ee88cf16748308f1508cd19be00f894112ba1674591866e92bb167457e83d111860fb4417891d0e3e0fb42da83d10b3a418487f8f1710b223fc16e87a912fa31846c0869512b9196e32d885896a70f341b6841096530de48244b23908e418214dc27f1f260a6c2974afd803e2502233c3d108cd2bc62bf85870ba125963b9907e92af02f44b2401f92ae007c4be49578c02255a567c3db05d63afa2f4c3fb0bd10dce1b98f00954f16d484e4a3787fa0b847614a219b82380414f8d36936b0f6c7624965a052440215ec3ff1d21007e00f82ef057910e601184370872171c26e494f85e234622fbc0f7034117c61eb92528bd30dcc402443585ca21ba15cc3f91e6504762db90fe803f21d42b48023086e17c427080bd0872402c43a907d0c0225dc00c801f01aa0ae4174843511de25bc08e88c2886b008c3b986670ded0476098811d0b32157c4b242b98be217dc2f48439086a0ae401184371ec5237633486f690eb253c30084f512ed17ee1fe82e9084117c6300897711ba10dc01184e1087213742e3860112ee17dc2f885e90bf621d457882e90cce008c2fb85e921e1185e1e289b48c03008c30042b18efa1742011c02312ee0ac43be85bf004625dc30b86d58b4e174230bc02312ee1b542d282b10c2e1b747cc46d5944228dc01189770aba492421a88d712ba230c4b286d5129d28860118a20946f008c2b38976944315944bb4a038efe0d5a4a2c37d1d811b4e3bf8e908047008c36948dd89de13d44a246d389de2572262c55f129d067e8e086e082bf0f643694023887210d401184c502be165c0cf482785de0f6c75f419f85621a8c35b865f121d057e21a8023099210e48e682b10022007c3b980b3110e0bbc78c84f5129d008e46e8827033e0ac436f86dd0d2a008c00c801f11ae221c1ee88ff11de346483f86b702be24b446180d5121e04bc06282cd1a41237641382b111ba227c3e688ef0fe21adc48748dd8b6a0ac435190d10ede0fdc35b88dc904f067c15886df0dba235c5108827110f1de44a04827886a10e4158867d0d2a067c46b85ad098e026436e86df144223fc35b890f1282152e1f682d72511067e15886db033e152c4a7419f8b3a066c2b4855f11862594924819e8dab03f436a461d87d62ea215dc3e908250ae634d84c4856325f430e85f10bee1af444385e9086e10e44ab85bf0b4a185c26f867d05760ae415882091d5a1a6c4138a0311dd209e0018437086a317c6168c5d104e3102501c6d91c55255e27c89768c3b18742b2894f09d613dc4ab49b580060a2a30ec9770fb618742f885f70d7a221c35188ef07f214ba4a4d01b1e72080a493c5670111248e1ee8ec486a70f5c1a9492180060f141d982e10515225e21c84350b5a02c42634887886e10e42e380d309bd21ee170863e90eb13e4277895690df0f74210486987d60f44754466f8cde39da42fc6e11d1a447a42ec0c51a39215627c8b288f63494c07e87b0907f3c5420847db8b3625723ddc0ff1cc91cf609a8ef48e271d042ac816106bd1bfe201814710091bce9578515907e145236ac43d1aa51b4636886f319c91b4e1b98d428d0b0f6434246d1946e12042438e608d8311ec66846878f760682342c2fd06e60cca340c3ff218519be4b280fd1185197e1fb852e8c9316d478846478d02340a320c2e11d990e261ff86fe867f0e2419f463f87fa3cd231cc579082918ae31489268c434014289461d92fa1dd44bb419f81fa10d46a984371aaa11d435f8667033e127c6ab87bd00f218b430387b302ea19440308f70833f03f421c843524a6067c1eb80991db223fa30bc5a5221118062df914e8bb716fc2ca454b886e10d42a58de508fa379a2a5c477090637b2273c3d91d5d12e63de883d0a25109e1ec842688cf0fb42084465a0162bc2222c50f0889116e01a848319e9)) (q (ReplayFast.packedGroup 6 0x9d647888f908ea17e42f981d703aa0cec33686bd0d4e37ec6d88dbd1be618343178b6f0cad09c61b2809903b2076c0ea80a1013a2e545cb8b99122a09c4498827517d60f2445984c901c612646634931813207640ed8c11079222cc26480e30932334a138c00f002e0224138827501c6334a138c1d501c6331a136c2711b5e09b46e5427184ea09c46d2491597d209d460748cb801e00842d688889167232c45983e107ba24541b6893097332e541b28b9701b2075c0ed835b0bf217ac5cc869b001e005c04483650bf217cc2f581d70bfa075435f866b226a0b9c36f86eb0d3e2e745cd8da31a4618bc232817f091e36a25cec5f90be617ac2fe8d2f203e11925cdc475013602643048b9d10da3bbc0f58e2910060c2c5cd4b9d8caa2d7c3148e02973717e42f5800f004217f434f836102521c846ad4b9986ca02642fc85eb1cf21a6c3749002972f0364201840106420fec0eb800f002e07546918d2504ea09b46988d2705e62e5c36f90031a5e34cc044860922c22e84695848f1a592e5604e8b9511a52e5e1fd840106420bcc3748d30972b02841b2809903ae076c0ea89590b5a2e540d8824907561d241d34b9583ae076c2d6905b036205f41d5835897270fec1ee8eb8836f0bdc0db49b386ce26ca5c8c20b1e010b0e161910b112d2e3e2e184691f1d2e3617e837706652e261f582d123ea14225c3c13121c52e1635184e0870f0ff4172838696f70f742d3904516f610525c1c5c7110f3a4c8c2888696ff16cc3f44435872a10d25bec01b002a2ad25bdce8716b245ea5bcc5b70a112dde04e8d4522092dd61e8809d24460ad25b5c36d16d52dce3bc8b5296c71de45b140cb84b2029406590ce96e305ec3da841096df21b44358eef10423c94000900096db17047fa80111e252dae1f58b69988a06ea28ac51503412d8e1f691f08de7168408186f2868f04c492f4343868e0d0c71f4b619b360d146ca490f862e243a5aec60700aa408431e4b59811e011400845ff9d260eac0d845ef80ca3fc22f6c5ed06f20bf42f785e30bfd2d5e12c8ec307560a2a045c0370caa022c43680ff1b1d26b60b589ac8ce719cc32181f296ab34dc06e8cd6882f03a420b81a28fd316642e544cb8efa2372263c5bd1645112e22580ad098d03ce0c984a50b7e16942b285550ace001426585951fea3e3c82980f308061fa2591c3f91d16225406b876f017a1a8c8bf4afd89fa16cc29c43c187820ecc001832f0e4100460088e948553004415442b780220ada55ac01123ad2a3600891ac84bb004412e4a77802247824c5c01123f525f6008928c828b00440a2429380220a4a4b7c011246525060088ffc925b004494946b980221ae217dc01105f52476008919091ff004486348ef80223a82461c0111efd225e00891e8911700448f645938022164a443c011227d21d6008916a8e07004489b4619802242b22ffc0112339161e00891828aff00448cc44b78022444222bc011222d0436008810c86030044381428580223d3a0f9c0110bfd009600880248313121493f41838c5e0154304802d030640040c4807d06d2383c80d41898c1238e20c1c62f0c1240420c0c2851ecd0386317844080ef010c035848f08e63cbc5f98456805703bc0c085470fd201d47bd84031e7e00ac1bc8f008057149c0c08d3c800b221c0028c250e9e000c1e083b306620eec3a2835b17de2fac5fd8c1f12820d145684005805625bc327888700060934015830103e63094443896f00ee193c1e383bb00d203840c18189096e071400240e180d200ac18081f3184a221c4b7864f01c2062482384b791de2fd20c4c3bb0b0e01a40f98c25110e25bc03b8591078e137c0e2801100060f1401583b3184a1d8c0f992430dba0a2c3b08f410602221c2bf901910ea2a340c48b8281c301dc0018763078a16441d9858701c2490c36e828b09be222c43a8a8e8313000c1d983c1096a12dc30c8c7518760cc4650831914ed0386034807703ae000c070888b03122e246168c5f006618247c4886d1dde07ac3a7892c831303840c486c90cb221b444b8eef11160ecc2bf8f59171a200c5bf803f134e2e3c0d88fd4911700f470f41898006324461e8c770c123e244368eef1f66200c5cb8bc9007a262a070c0e1182a1b2432c8c0710d63c9c4458b9e81c3000c6168c6718be2e9430491c31f1100ae112888711860c04612896f00ee1d3c48e818901c200aa0c4c00307820ecc197818917a226ac5ae816b177500ae001802b18e230d46498c95178a25f4898402b91fe000c7c4886d10d63bbc793802b16c22da44018b5691873094443800307660f0411288c314131d3c19848c3984a221c4b781f311861d3c03b8003180e2fac60089411b59230e03b83bb0782013429384590bc6230c77f801501de3b8c3a2835c9187000c0b48c0717d6302c5ae4301984a221c4b7807708fa301a0f9c1f3184a221c4b78077141107ce4b788870416309403b8d4b0b22161c26f40958086115203bc64f0e9e0f0475d85450776192c291835d1db601dc0eb830115fa186c3278003012a155455a824d1fe2022448e803d11861afc5dd8c191802120c0f94afd8006189404a8555156a09340218088956b0b941738784935b00b46b149a781de05f401f8bfe931700441e383bb011e3a540e246198c3e1864641497d9de6) (q (ReplayFast.packedGroup 6 0x168c0d0470d8d4e47fa018c55500611bee0ec81db182630541e446f389fa1bca308d22f12b109b61ba8b908063003c00b850f04da0d942b3803107be25ac45f88fb0b720dac49486110e461bec3bb89790cd2400c2b280888df70fb4070876d05924a0a136c5670a1e17cc2fe86fb0e760de4287803107be23ec469850f00620f7c007801d013a09b237dc50f0042005c3088165125225ac45f872d23410ad60c58817103220243d48269056918460eb83790a3a0d7a0fdc8171d1622540fd44958d6e2d5a19ac39903d103863ee85eb001e005c0ea80e102d20e6489a91970cd219b423284950616024c22c86111fe20cd2308c1d703aa1d3439f8e411c42394472f8e53068a184c01d87aa892b1f740708399226a19a423284948bab1d346e943a78eb61d5c89a43598e9a1d4489a4275863a17544f140e181c20e3c13a40e186b2143407083a705ae23ea1d3c27503ae003c00b81d51ba6373c6d287470eb218446e882471b921bec044870d08ea3d448a8435981c20d643ad8021001e04a40ea8e0712310d6607085f90bd644d4334869b0fba143c3a487850fba07546db8dd31bc637fc13783a681c31f743aa91350e9a19a439f8dd31bc620bc1ac80e091b716dc78d48d985961032465c3d124c2495a0fdc0d703f64342459c45d025a14e2455c5b50edd229e04e819c914b2e3c285486787d23c5a432c1d703b2422a232c46512720b6c47b40e181c221921d3c1d703b6075447b88a510ce0db41d383cb11e5219e47b88a506d623d2432c911123e0db4455482f905e23c448182d9120d20be41788f705a623e2417c2cb059e24e21a1c82f06862d846cc4343869a0d0c71e482f9c9e0d0c6cd47dd872a10a489a866912f21e04336897309e6252a3cbc0fb117d1d0e2418e228e2707640ed83db022e279c1e446e787b6003c0ec81d5003a0bbc8b681168a3b075c00b802103b605843cb81648a1f15942f5800f0ace157422c8021025217f439080170112252c287807b117d143e0ea8ccd195e3e5466a850f122d12762fc85eb1cf60f8c34c8116892b075c0ea80291ba637146dc8da50e9a1d0c6e7912f1ba1119616b82dd11f10d660eb81db20610c563bb897884eb075c007801703aa219489a42718e5a06da103c07b02f507a6334913483971e348ab41a787aa20ba070c0e106d20d9c45740e1914e0dac4894031801e00840ed81d506620cbc38f8124805317e42f581d7001e005c0ed81d5003a0cec0708383034e1c1c0f4802900620d640e58331156a0cd41ec80b302fa33e467d80890c2211d4103869b1a0623ec1378cfd047e0bcc68082950c5e2522103c4750c221afc3358d010cb2081c43680011b1d072e0148918806300a40f48079034e1c1c1c180e103aa0fec20184010796244c46f8271120223cc16b8d970fe100a60f481a7070603840ea830b0062021c0e5802903ae003c01081db0a9e04a424a83ab06b615241ac402983aa03841c181a7039607a4018801d001e02dc05985ad010e17e42f985eb03ae005c01085fd03b61264249849d216244d4014849507561a6c1ac82e70dbe119479e4029801e021c18580210051072e67c831919fd00c60f4800f205e0e0c0eb81db03d2003c00b80891c32069c2f981cb03aa3df41908275062a031405f88f11fde11cc48280310632077c6dd8d751bae04e4765403183aa00c218ac1d50706069c0eb81db1efa0c841ac83fb07ca07a446c88e111b63fbc18a831900610c566d38bf7062a45a213acd290632348a136c0b319fd07a61c181d503ae090c12481db0cd209b4179840103d109b60eb81db07f607a63a4835a834f0e0c0eb81d503d20fec20081a70486092433482f2834f09b41c18275034d1256007801d0166361c05b427583ae003c3a0902f06bd09b61c181a703d20fec201840103ae005c010826d010e1c4a136c1d703aa090c124866b05e507a60d381d70706076c3a0835a834f0e0c070800f03b2005c0ed81d5003a341c60b8ddf183236cc05981e9156a09d46e7826d0792069c6ad831711e60b5c489426d83ae36fc2018401064209b469a4275803a003c1c1801701c2341c0598ab5183207a40eb8dbf03aa36cc6ef8c1703b2076c19d849505e609d433484031c32400c6fa83c9011218bc0d38475110a356a24ac1d51b66306460b81d903b610041e481a71ab60c5c48c427583ae36fc0ea8db306420bcc69a86bf0cd2016c6fa86090c5e219c329427191be0314480426da37e0a5c48141e983262e4a070c1e901c206d4190827101320e0c89d40e191d606542e38e9b01c20274138809904ea09b4469427583aa45341c18b8084db12942d6905b119606c41d9851d1dcd07a607082711dba09b40f488ea84db0754172837b0dce09b20f4c93d079e0b5c1f5840d102e3a2c1f581db0b7a06ec09689d481c30e0c13881e911e2038420188d90642031469440e183d2075c1388dbb03aa369c2fc85eb03b60cec1ad8359092a1f44777882110da3e146eb889101c21a6c13a40e188ea1afc33580e11bb112560198f2510a218446ec873f1bbd07a60ea82711b4e075c6dd85f90bd6076c19d8295080245bc1ad84950fba3bbc0f488b31bb512567c282031bae18bc07188911bb2125466548b38d36075c0ec82e7226a1b6c15f46e78bf217ac17291350dce10a2138c27111f5) (ReplayFast.packedGroup 6 0x9ae02484c11ecd07f66fb826b03fa37ba135ccd71bee122426c82728467335c0198dc11bee00dc0ee82c90d9e08043ec8eef0f4221b42448441135a18a46be8e0106aa352a03bcdf704ea3bbc43680771bfa1b3c119826b1bdd08ce6fe8df709b208ca03bc0331b82182460e8c1f0c3638946f7864b00ed09d67d98851040234241328dfd09823e92139ce010c521b24220426b8c1218b432942338c563802036cbf31d75018e0368dd100c6241a036c06d00c607d606e8d3680db08fc66b406380c601940378cd71b8201b46da80e703c9018e0318db50466374411c810483cb08cc6e8406380c637040dbc2271ba208b4082c0e719ad01b60198dd1047e335c0168615001201b46be84971fae3f1c22c8d5d1c0a14340b580ed0209018e0198dd1030e37dc11f8cd7047a3784031847508fe37bc74f84d91fae151c2988e011aba3fac6be4063830e37dc0198dd1047e335c11e8de1036e00b402a807d0f3a1e6c7778e291c0a018c6ae852d091a07d2031c1871bee00cc6e8823d1bc208fc66b802d00aa06dc03e879f100e1e74777831703ca07ac13285d30c1a224c6fe82950dd2018a0fac52b1bdd06de0b88fd71ab9061e0198dd1097a3424024808f1f7a37f436681b719ae061c23a823b1f6240bc2f782751bc1061e03280331ba2012431786090caa21b44358eef104214ac6f7848f011208ec6f088031c2e061a0dbc4bd1a1200cc6e8808f1f7a37f436680490c5e182405e8c1b183a307c02a802d0912060c8ad81f51bc221b44358871052a3bbc41087a110a207ac800807d04ca09cc13582f707de3d9c406878d101612ec25f87ff10322e840db840d1bde04b409a8071038a10642458543162512f625e80e319ad12f60328499008600cc6e8823b1bc23ec48178ff104eb38146be8fc91ab9061e6ae817d1af900ce13a8de901ce335c0198def183e30742728043091e01ac16481dd03fe061a13ac0df1a6e184c01d80e719ae00cc6f78c1d183e0394684803d04ea08048b88dfd04ca0b6c7b384b1098612f431d8e010c6a1d0c6fb8543207918ee06f8d37006613646f7427581be34dc0198def0fa2208413a840b89b2380213ac0df1a6e039c66b80331bde18d414c8e2f0406017c19d8e9d1af9090e26c8d368067077420580330eba0b240ff8242806700cc13a84771bd1126e714891084eb00cc23a840b0086185422c850d1f623f5c70282751ab900ce073803319ad102e6fb840b08fa37da205c6091ee900ce019902d1bed090633b8e24806740ec69b80331a1200f429587d1104a274c6f4849b1fca37f4120860d040209bc6f0803703ce357418c852d1c0900ce6b78e01044237a424d863b1b2200cc16482011c6637f470286db0e9a0904205463b8c76244c6fb86d91c121d342958e050fa238ca489c6d71c1524463a98e04920f037c69b49058c521b1c241904f10da3b5430387431c5a00040178db519ae08c410f8dd110fe3702480cd5d134e21b247ccb591ab9102e6f08dd11c1210a42058b1491ef1ccc182835c8a03140471a48f585c63ada0b2c00d00120592479c779137523c61e188471f591d661e88f16839f0f340e746e788021d62340c3790dcd0f063b083c0889716b4225443587fa10d2337c3cd0cdd11161ec8680807300e422248df86d2309a445c775154d21961ed92a6907f00345be437387f60dca02ec47d00b9163e1db858e8c2f0ecc30b47f98d1e46da3ebc3d70ff106961eb81a4874346148f3430987420c223d5c1970fad0c3e1e9830e839f0f9c0e74759a2162502389cf651c8d1b9e200892c89b7456426d42b787c20ada12ec91d04b91a6e1df8f5485070a0c5ad4351879a0d422c9c3790b251a661fd8b048c7f0bc483d458f878a222a08ac115126d0d5e1f5801e8683153c0028bf28643096450b4297907e172a05ac69b016a0d5c1ed82c9022e07640ea82890b1e02c42fc85eb0d32242c0eb82c906820ffc19082970dba255c3ac42979b860a5c69c458f92161b9c16a897886af02d449e82d112150d06164867d04123ae40eb8bef184a0a6436e86fa816b02d449e82950d3617e42f581d703b207541648a370e260f6c31f8921000a0a2423a835706821a621abc7131242075c51b86e70dba0d5a1a0c4b1098213640eb81d506822d94614858f188d0d0661a858f18fd02d634d82c9068202d424ac2dd12f102d60eb81d5016a1a5424a40b583aa076405a8289075621921a0c1d703b2075416483e3022e0a240588341079a1eac35089188f5717e42f5869886830b240ec81d507c60a2405881170bf217ac34c82c906821eac1b281e88f57075c0fd4341859207641a088ea83f707ec88f469b85921f743d5422b84561a6c46f83151c05237e11583ff07fa242c4758321018a34ca34dc69b08361f7234dc3ab0d361e12417c03112791a6e287838f03aa076c504422b8756076c0ea869b04561e14287875b14111a6e2fc85f31eb508ae1158315862a24f2157c38f0a1d08ae2fc85f3055e07546db83ab0bf217cc2f5800f03b2005c34d82650512045c34c84c1096237ac2c78475090a11dc66c822b1be11a6e0ea8db71ba617e42f5869b0fba37fc13787ab81c223da3accd330532349238ac3eb0e2a46aa06cc3d107d616dc20980d923e51c4e1fe82e10e251d461e88d4c8e8f024405d473f87a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c6f7805d1a6e36147d282871b6900ee0158de90076016a016c02b1bd2009c6fb860700be00b432b865903fa1b5c6e8402d80c637bc02f802b1bd200b466b802f004e37dc43688711daa1e847e284b100ee34243d780dd1bfa34dc26c8e010c521b1c0298057805637a40138df70c0e015c19c81810c7a36d4022808b1ab901de0138df7005637a44368ed50069018e0158de9005a335c0138a4d1bed017e0168cd7004e37dc0158de900c6017c5268dee80c700ac6f4802d19ae00bc0138df70f3a1e8476a88711f8a00d43d78659096234246fe86bf0dae03ac6e8405f9bc200ac6f4802d19ae009c6fb860701ba021469b8d7d09b2380431486c708b634240168cd7004e37dc0158de90a8e148c75d85f31b822d645ae81711ab9015e02a80de809f009c0fe8df6805b009c6fb804f1bde18b40168dc1005637a410f82291b6a378402b8f0f110a240202bcd7d00c2009c6fb802b201e37a2027c0371ba200b46e08ebb004e37dc60e8c1f043e08a46da8de1009e342436b80571c0213442a1836f005637a401d80271bee181c76a8eef0886200c0f5850d1aba0c2c0c281a9024d015e0138df70dae00ac6f486291b0a241a027c02b044237a201bc13d005b00b46da82311ba200dc6f7804b804e37dc0158de90c0e090201bc02d1b6a08c46e8804b006e34da025c02b1bd2009c0408df6806f00b46da82311ba2009c6fb862f005637a430384d91c0221fc7fd829900be21ac6be882104060cec74e402d804e37dc01b886d005900de0158de90076009c6fb8ed51dde3f1442884b104ca00dc025869d1bf9012e0138df7005637a401d9124806f009c6fb802b1bd200ec76a80370f5e37f201bc6bf006637440138df70c5e00ac6f486070dbe38048b0829f1a12361469b402d8056360c6f44027804e335c0db80371b81009e0138de1005a08dc6da402d836e37040138de1006608f46e84027836e370402a802b1bd200bc01680270fc21e84418807d02de35f47838062804f013c6da8077004e37bc0278db5036e370426c8e01224e0792013c04f1b6a07540db8dc100aa00ac6f4802f10a640e47c28d7d052a0cec02b88330f46009c03e8d5d02d2012c07780db1186298a06dc04f1b6a01de69b80db03c9015e0db8076809f06dc6e08055005637a401687ad1aba013c3ce8ed500ad018e7a38dee80af00ac6f48e2d096206dc6e080331ba2038c0c48d091bfa01140c081f4809f00ac6f4802d005e0dc46be8f071bde06dc6e08d91093500b601584851bd1009e23d8026805700b466b802b1bee013c1168dc0809f00ac6fb802d19ae00de11f82391ba200cc6da402b805600b424c8cd6805b00dc0168fd71bed00b60278dc100f200b40378b54809f01e402b804f1b69015e02b822f00a5015e317802b08ea00dc6f08057030637446da80e31a120a048868e051a3e21ac79384751e8e122c6f740578c9e01e4164824b005a01bc06d8d36805b00b4029c0e71ba100b60eb8037183a00b47008645055a037469b80e31a122d640e282191ed500b60168def00ae00dc293882d01c6180c68481f71bf900b6245802b806e01342968e0500a600ac66b80631b6a00b47148eef10da03b484b8dfd09121b3432c40ed8a4e00da031c6c5006d016e10f8db4805700ac01b852d1c0a014c302804d0a4e08943c58e3b212e37442588db51bfa1b3c137831903ce1f54777887710da1a242ec8652805700dc2968e0500a618146e085271c7636d401590c9030635f466b817d00c500ae01b85271c7636d46e080530a5a381402d8cd7090200b46f78e2900561f446be88210c65018e02684590bd603bc03380630049016e01b8185009a08cc0444053806e014c3628db480a7378401b852d1c0a1814026805300b6370411182291ba2335c01685270f16425c2588dfd04021b3c13787d51dde21dc43686890bb21952031c04d0f160e0478f405b9bc200cc6e8823b009d014e02d8dc10066374411d805280b708a4029c48919ad013e0c38b54806f014c6f7804f00b635f407682731bc200dc6e880631bee35741028e051f6e3f2409e8cd6840b013c0298def04e637840318df71aba3ec42928cd71c76120401387d31b69013e0298def04e637840318df71aba11d424c8cd700ae013a02dc05b01db018c6fb86090c0a36d43ef8e0480b709cc6f080631bee35740298def1f6e335c021902e80a7014c1398de1006e37440318df71aba307460f848b01da36d410d8e3b1b82149428f85171c0a18147e48d7d0a46190c7188e01144234dc02d82050d8e21ca076c48b04e6378401b8dd100c637dc6ae80ed19ae010c7d88e05205e35f47e4813d844a3702076c2731bc2018c6fb80ed1b8209d40c140ed84e637846ae80631bee200c3ec87a11e7e35f4244837080a709cc6f080371ba2018c6fb8d5d0c5a18bc3148def1b823804245821b1e7e3aec11282ad1b6a35f42988cd71db6200c029816b01da0cec09e4273806e374406f82731b6a0d5466b80631bee061c0fa4355806e08ec6e8427580c612246fb4273806e08bc6e8423380d611f46f741fd8c5e037e1118dc0809f20ac0134037820a00dc6da804f00c637dc6ae84991f62381411a821f205e37846e08fc91af901de7a38dc0806f037c69b80631bee357401b8077046637f40fe886d1dde3ecc4288d0904ca) (ReplayFast.packedGroup 6 0x251c1018221119108c62b38555118225b40fdc5bb03f508a62ae8228845f041c075422d8aca13a44a6422b87a20db47bb906c845323544b182211181088e09a8350844310b421985a101fa12e492b421b81ee03fc8c6891a84330bf4740420583ce210c29c42038b821b52100c433085e1cb429e41bb831a10cc21885770f9e06ea0fdc6e10f921e540fd41fd898e205a0fdc433085e04c429c41f784160e0c2008e6905560b1a0fac2ed03e2198c12641cb87da09441e781ca83e709641d68303051623d4023802083d7100410582bf03f60ef41b288e683d340dc59f41e7886210cc40841e5880243920edc0711d3d07662e080ed1e25075e1fd82e522de439c10583bd0e461da415f41d58b8e12942d6808503aa0eec1d98f13002210520eac1930fb616520dbc72d16c506a62df9008805700ac0d48983020626f20d4c0fb01fe282a015c9ef135603f456e400f801e00aa0c4c00f1705061e0078b588307003c3394181801e2db20bfc00f0bd90516007888681e7003c079413d801e2dea092c00f0989004600780108247003c1544117801e0ada086c00f04b90416007898a81db003c4be40eb801e0512074c00f05250386007896e81bf003c34040db801e1ae2066c00f05f5031e007891c816b003c47f408b801e23ba042c00f11850206007889680fb003c2c94077801e21d202fc00f0c310176007858680b7003c2bf4057801e12da027c00f08ad00b6007810c8053003c1804025801e07ca010c00f004900760d581ad0756005e2bc8f12801f01dc010805700ba017c01485c9005a00740eb800f03b2005c0ea804f01c2016c0f486690d7e0f8c1448365048e045c04c8da51b72374c6e4839b00f2022436e8609103a11d46e687a7053e03a203bc0291279018e1fb8e9680bf00a42e4802d003a075c05a826508ca017c166923b1205017e01485c9005a018a02ec02112e600740eb81db03aa143c15783e106621d4c122404f8052007424e804f01c1015e0108057003a1274014831501c224f202bc029003a07a41578399071e0e0c016893d125223ac48c88bf00630f344ae4029803a1f72010c01d0fba234c02e893d005200c400e800f0042015c03b81231232017c00e87971a9d01de1e8801d03b20754031841310321ea403b8e830d2a184203bc01d01c1018e00e805f816a0994070405780ba24f400e805f00c6374c02b897880c700740ed835924c6038202fc05d127a00c400e800f0042048c48c83a7003a374c6af805701f622ea02ec82f005900c602e80311279017600e839903d2013c49e801d03ae07541cc824503b6038424a8da51b8a17546e790870632246202dc01d066900a602d802907da00743ee83f3123d016e02d83ed1279016e00e83e52195015e16c80b480ab3c6c7468e728063143c870803080a7094493e4051879a1c52027c973127a1dec4bc402d805a25ca025c67d0ddd00be44a8e8b0b7a00bc0dd401d80960bc400e404b80960074164893d12e6013c3b986eb07da16d427784f512b2252c25291b912c2166478b83d1209639ec469404f927a012c4b9801d0ef213d44a5866709de256416481d703aa30846e18db71bf2182480d886d10d60b9c1768ed51e4e242c47d8029209638b47a383e923b209444948deb1be2205c2238469108220244b0896b06922bf2025c04b006242a400e404b8ace012c47088af001e005c01085650aaa0224497893502c201ec65a404b8096169c019801c8097159c46388af001e005c0108565011224bc2ae807b024a1c44499401d92f200742fc85f30bd617f40ed83150096013c47581951dba242c35e86a7182a380c1158a8d0a1e1e12027c04b003a0c5472182df1215012e00e8315127a075c17988fb20963b74475861d0b7a00a440b89291d1622540e3895d0e6e42ac45f834d073236ea00ec04b12e60bac172804f0eea10741ee801c8097012c1ee82e5009f17e42f9890b0d7a1a9c11586fa8097234c025877305ca0bac48588fb06a63b944ac404b8f020bac00ec8d3001e007447d80b300770274685403588761652019c5c1056100be84a9172805b1de449e402b819a031c012897d1d1d009e33482e7049601041224001804e37dc0158de9090600ac6f480271bee000466b802f00763744016879d0f423b544388fc5065a00d45af84b11bfa34246868e08805b012c6f0802700560004016849f007637446f48cd71bee181c06e80851a6e35f402780551b82075c019821b1c0236d431489050d8e12d432a8d0910da2d6477788031ab9013e013802d0056000424f8cd7009637846f48df7010a35f42a3802f01ba34dc03e80e302d205c4684851d11f1012e013802b000200ec6e88de919ae00bc6fb804f009621b44388ed50f423f141968035096237f468484f100ae2d52025c027005600ec6e8804f1bd234546fb403b8002041201bc6391e2500ce0288242800300046fe80371ba200ec6e080331b6a01040ea80271bee18bc0158de90dae05fc02580811a1237bc69b808f18620a1c0358fa51f02130c15b4001804e37dc01d8dc10c5e00dc6e8802b1bd2181c36786551e8a21b44358d371daa14ac6f787af000221fc205403b804e37dc016803b0c5a124c6f7403b806e37440138df70dae00ec016802b1bd2009c6fb86070caa388c43584b11e4e12cc0bf8dfd1a12)) (q (ReplayFast.packedGroup 6 0x3b0c10781ed00be4972216c59d07da1de42da83d1084f0b4478b441988322d32066d1dd0199102e3bf840a883319e41ac441189de487459e440b85de109a1d9c59d143d0cb61968b4c874f0dac8e2432d94ca0cb41b8835916421de44e583b315360e9c4ae86f1160d0ece590877907d6272c1e782d712ba476458388171d16225406b90d1017a1a8c87a43a787a2287c1a9ce7b06a50e9617f80e501b10dc62da8a6516422b143bc8b8906960f441e78a1f15360d363b58352865b2d341968a65069a0d621aac89522e61c8c7458737025a0d7c10a9049060607521a6c9cb14060d343bf905c869b287c54d91050f723a2c54a8ff7160d0cb61a682f114ca0dc42da8ac50fe21f1c74587e710ae0cb427787e9167a2d1473d8ed3094a419c54d809915de0b3412883d304fa13d433e91b916610cb61b883dd0ee610a41b2835506590dc617889cb14ca287c562859d0fe21f1c3d4906d214e2bba1b7c6951e310d6627c8b4e86ab0f74177863f076e285c1a9c4ef16790d361a4834b94ca2b147218b4e86931dd45a7433587f206343f880c504a241c43918862865b1dcc4e58a65153634645838163025e0cb46a08ac4865b0b341ca8d98863317a42d7837283b3169c8228415008a023e20181d9011e3fd20f9c05f03e5005e8af8ea3219a044c2bd80a501d2005c1da80f501d50c561fd837b10dd0c063c08ee485f70fb41698e7f21390b1e05380e8857f076c37742b78cce3a7a158c3f9031a3a2c44a834b10110ab617e837511cd0aae12c84011d4e38ac8e58617042e017a14fc7230bd1090e3c09072840b0bbc0f3c77f1a31048e0f385b5040a048c2ce84330862062c69f423f8e3e1a12102c1e70486258c1028773024610cc218910f0eea08fc4bd87c70f860a7c1cb910511fa0af443288ed16f2243214fc23f0f86048c0c584310866079c2ce85b5106a23041e1891b07b20e2c38f84e7121a0fdc85088fd07ae09440d091950751090e0f3877512f60814091823f0f864abc48d84e7121a0e2c1ec84330862443c3e38773248e1fc4476423f8246079c2ce818b086610c42da857684671cd439880248443097c076421b86fe3e8a100c3ff0b8a0aac1c441fb88e2075605380ad004106ee235804e828b03240ea412383f625b446a820107ba079c2da812311da06340a2895b0b5a105407b82330aa2258a0a2c3f9056223040f385b50b360a7c0dd8773025e0882091c42d085e17141ff8123028a0e2478980f712c6061c1198ed317fa0ab460142018562079c2da88d5127e23043bc821b12b6166c11f8243040223b448d836506d60864495421b8ef216d410d8963055f064c1a0421b8b5a086c15742b183f6156c4b642af885a10cc2cc86210fd1048e2e2842d085e0e241ff8f09011e3c4c09180490a8e3792156c48b0f150aae0c38f128553457c042429f886610c40c685b71a7d0a4e28381530216410a0fdc29303f50a661ff808a8527079c27a856912990a262028081038108ce2168433086216641194287870a082c01741fb83f6230211fc4330862063469f4201886610c42e5820110ae0e7c41b41fb83ce07ec11f8131026a04b414388e5124a100c6c64281850238d2143c4f50abe2532121c3cd06da08062198431052e0e9469f41fb847e07ec12188d50ee6258c11090670402246a121c1fb040b079c3bc893e83f708fc0f388d503f608144b188ed048624fa140c5030109081611f896303ce16cc21784330a722354424879907da2d4c833891a83f710bc21985b30a7221243db87cf031a07ec102859711aa06e449f906501ee03740ba402d805a3f62139c78500fd08062dc83f30e5a04d4100836905ee4242121c3dd07fe06220a2c3dd07fe05120f3c1e712e908fe0f3897504861434298823e848716642dc850d0a62177c21684330bba175c21784310486081441c85130a2203fc0b6816b1a7e1dd43878f5110da09cc14084750ca2122c24c849719d90a060f3856a84eb01ac26a8f2e84e7079c2b585dd0bae11d4328842d085e09cc730875d1cd909ce249849119d108fe0f3842d085e300c11f8bfc84df1dfc222425d8ef2104211fc48b0ad508f6081851284432354860892a83cf08843c081e70b2e3e620f3c2210f0215944a68f990b4e169412e855503ce16e4275895283cf088411f8555085a10cc218884b107a144c11e812d1d0e079c46788c50ace04c445141e7847e10cc2168431109620f428887070a2603dc11080fd020609bc0f3872d0ace22a434288ac84df15542b388b6847b08fc2aa823d119e159c07e88b684bb062c27588cc848710cc21885b9106d079e219842f03cd08fe2ae8962847b16e41024239894e0092110c221127d0816219842f040908b68598594845301ec5b84221845a08a411c877d0ace157445a8951044242f4466423984521df477242298452159c2aa823c845308e41168565045213dc4a142298472159c11480f30aca157427b823f128d08a63b98203045109062df906901a645fc7c786bb0a4508e62b3822d12aa22f412088e90aba08e4772877301e509062aa81fb12cd08fe46482211161079e0f38fd0847b23044b681fb11d908e611c88d0845b159c2ae822c84631154229800909a908b6116823112f508ce7088512846308c43be8232847322f4110895e8467159427588e31162) (ReplayFast.packedGroup 6 0x32b41c9807d09ea2bfa1c9c4f51571048e1fc852f0d4647c4391827f018a02f4871812d201a2694238853f0196041453b812286a739ec7cd85b70ab2172c4308799069e0fe45b984f515c10d3e27789c4821315442ad80e11cf6042482888571d161cdc5bc8ab3137604bc3788af881c3156c070833f9cf60a262778a5e84f70f3414440e184f6154488380e122be0d3c76e837081c309ec1a9833f0aa2441c070837193622bac2da87e910c21e6455282d106b339cc56843538aa20d3e73d82ff9f360f341f685b509de2714144c36d052d09ee17f85511cf60f8c13d80ab22be06ac56a8ad7135200fc026855915a601ec8ef427b85fe39ec2a880e106a62b5a070c5c5052609ec070834f05110d4e2e28ad51352156422a8ad300f610f46668089205e01940e1434f876e4614142433f8b8a10147498f1302a6020217fc551220e39ec7cd905110b61ecc4dd8b1f15f203fc1b482070ab22c5a17cc5990b36296a158c77514d50aa63ba89d0851310b402b427b85260aa2130c2eb20f1095600a80090251094e5bc80c51b2d078e02e86f483c3499485841df86da03ec13041db881a073e3da8206831f063c17c81ca82971f9c1e683e904a2094c52741418156008209bc1df03c20d3a06cc3791c1901660ed805901b204dc54d82cd158a0b6c2328b4e826f076c06c8059136a0b2456282d5169e0e4c2498ff91699036602c82c916420b741688b4f158a12445a68b210ef201641688ac505ae2a6c76e8a6506a6036450f40e98cd20e644e640e58592420206cc0e505fd00de202825907c60df401b8289010203a42c28e92806f0504083803680b3076c2b380d903b62d3402c8359026e119454d8a1f220a1ee474587a507ae062c562825107ee2de41d48a6524e62c1c17b826f15dd04de02c81db07ba0d6419f805903b60d645a680d915362b141fb809b14ca063427780c516f22cf43e387cb1b1616b476987f315de4194527810705ee07540a58b0681370ffc3bf90ba80b32d3406c8a9b03b62c841ac877907da476440c87a9220a13bc50f8b3d06e22d343bc83ed23b2205c745841114ca035c05e85b5112a1dbc35184ef167a138494f80bf1cea0164096829510321ea48828a1f215618c43f386bf079e25a41aa8b07026e1c9c15881cf04aa1ab443c845b0886026c0f1827b0cfa0b9c958435588020e1401788f706aa13ec84c41cf969a1de41f691d9102e3a2c06b80bd0b6a22543b786a309de2cf427080bf1cea016440c87a9220a287c2d690ab0c621f9c35f83cf12d204dc39382b104aa1ab443c845b0886026c0f1827b0cfa182c85881cf15de1d1c2b1808704e90dc6163837081b3076c2b381db06b203641ed833f0929068e1ea81a2892b0d6406c82ef169a076c249cac5104e29942db8b7907ea1f3444f896505de13bc3b78b3d0d461dfc91640d986b22d345908493185629943bc84ef167a069c50f80d905fd124e5908ac507d22d342498b3d1cf6287c2ce83d10ef216d478b449389de2d321acc35916991236200801888eb179c7f0437d87c635a20a5c3fb06fa052c18440f583aa3b4a041c3dd072e491c1ff92730b8e022c749811101064744784857d008e1d5c2ba40eb814a15ec07580e901e911961749080888f0f6c19fc3970bf50b86170833e882f203c232434f888e11921a5c2ed069d0b1e2e388130b5a051482982c70bfd080e7ee910483fb15e48e841db805a12340fe82c904062d3c0ed8b2105ae2a6c34a877d24d5076e1018b4f06962b14164878303b50d2e1018b4f05920b441668b2115361e0c34a926a84070b7416d82d516422a6c23a8ac483fb00b4246820309262c8420b8b4f069629940fe877305ce076a0fec3ed03fa104c8ec83d11536069c50f441789262c8401689cb040612341a58a6507d61ddc2de8055160e2c8c40b91d90de22a6a1a5cedd040508ae05984308407080c2468ee50059080e016877d0ee60d2c562849507d212344e5802d0932126c24e8203143e0f442e085a5094a125c2ae8565168a2cc42d0807b04561ec420b8aef06ca0dac05e869b160e45fc7c784af209912763bb8b4e893712645628495139600b41f48203143e0f4420988190f52495c2ae8b4489331254562848d005a1df4252877307d2272c5a780f3143e0f4420988190f52495c5a282fb0ada0acc04c8f1d09ee2cc224bc099013a406434a8a9a892b2c84249c02d06021232248c6b7099512360168b3d09d61594598447b81721a7432344758f024172234c7611e09048e07a8020800f048c00344658246213222dc1231051115e09185e0888f048c3c7444382461e22220c25b01d907661f181d883b7076c35b81a909221bda0edc5bf03b510ce28b8e34886345f484b8ee8840b0f6c10241db8d6e4a7c37b81db035109f612882cd04f910be38c871d018d10661758314865b3f2c3c58ff286430f840ec402d805a2d320c4c3e30311069e1718320816302c4920402d834e1064196802d06b110b6256923e869b02c41b0402d805a2c82107c2d107d209448c99168805b00b42088ac4805b0fb43bc85b505a2171c1a68a9b23b2205c40f8895102a1dbc27787e90d462cf45a28fe9019e03240a280ad0059069e20c832d1642287c1ac859d139606543bc83ed16ea069c54d8aef07be10b4562840504b20b8c44191cb00ba))) (q (q (ReplayFast.packedGroup 6 0xbf484d915d0662484c908832900b60882306c55f1605182e4ef8a828c1304d452546078b66172a220c3c314490e6e0ae8a5286eb0db416b839a85470bf41ba81ed065e48d484342218882463a007c38305ce082c013800f1d9e0884151460589f22c9a0c4c4030311180e1ff85d985d61762205c3ff081517fe39690a48bfb0324076450787fe141a2fdc2ff00b117e68338b1e8aef1c1c877425f87f22e1a0aec3f5170d055603e83c70aed046e39c840103260f841bc817f05fa489c06c815d1fb600940aa80df0fda046c010833104be0ca22f9c3eb074d17be1f68b74877b0f442ce85b707d6172c14b83bd21c517b61f583cf074d17ae27c8b408bc31dd45a044e58f5213922efc2e71895075e1bd81d68bbb267c8c089888bb30e5443745d78ef22a2a2eac2e70d6a4a5a2e9c7751619164e17286c28b0f082c124458588023d0a2bfc20b20aa3b3a0f9c00303e515f63bc877514a115e63bc8a528aef0de409245758eea28922a4c5b70f75150e87e83c28a7b1dd4565452b85e23464580452787ba42fa28fc18b0f8243da28ec3fb04a20b341fb818d0fe203143e588630fe60f4c1508ae703fe0dca28bcb2f255e2b82288c3f71a0900ee05c803a8a1f1fa442385f08a1b0ffc31f450787ba18fa1dec16d0cb50a1640f881520c1025e1428096876f065c5a342fb8eee0bea117c111045d0c1618283b6848b3efc122436f85da0dba194c329077903a617680e889230b9c2484053859e014a280c7610a0100ce2d2803284e30fcc13844678ef2119a095c28d025503861e680e0891f00ac02c4275891e09d2136c40104d905fe200817e8073183c01c42b587ae0ad2138c13504e10b0e20282c28a070f5c5bb412587be049227dc59d07a20a6a274c3d1142513161b584c489cb16dc79544db8b3616644e044d581fa1d42266c2cb1339132e53a8aab079e2eda262c3d12559130e02b8f12876f0edc55882db14d90ede16a82cd15110b7e74983b705be17fa182c2dd05a20b5c53942459ef2060a020c24504960104044428f9b4e3d4c6ea41f384b207ca104c209060a0a3a21cc041007e10e474244378d4e197a0f9c21503e610dc1e443058cfa45920f9c305042e07ca260c21510f512f62bc8fc0848f07c412344938b863c4c0a98084805700ac261434b8b9233cc59a40618eea2d2a015c0610eb63b0424980610efe156c2ac834b098221541ed875b08420f941db83b5054a15443ab874f0ee6421c0158e6b0202022403585c31f1d00ae09391a5049a092c71d8edb090229644df802b21c635440b78cae8927124c030877f05de12f421444c389823d7c03044c185d60182249ce7b0925057610a815d1fdd12fe2c8907d0009025e0108123012d12f61ca8060869701841ff82eb07b61d6c21043258cc60d2a070c3d5140d0186192806101c211e62778b1a80c31a5403083338ee6121a112c3eb05a20892146c77905190c960708061051b1dd45934225a3822de2070c77900c30384192828d00c20386070855904490c961468695244e12f438e8d80844b13e427a8b14829f0bf439c840106f2053c402833322ba3c7a084c57b2351024634a848680c31afc91385510ab6156419281090c4e1acc39a865d08de19340488deb1bf237c430384790ca23ed403040918e9e1d6c048821f044a01a48f58e85011112f62e1810d096f031c2379008890f0bb4935432588a6187c26d4291984a308c5f940e18aa20a4419280e1051a489c25b888305c6017424383a5051112de19280e109370e9419bc4f914d50a4614884b6864b12f461584bd05230fb414680e107a20bfc34a855905221ea440c841305a20e4a148c59d07be17241598e77013203dc2648e3b0522466c192833709363a6225ecedd096d12e6336918a896f0fb407083d1096e104c16e82d1159512de40c87a901c2156c2599257096b13e44e844b389f22d2a243c10d0cba3592070c55901c2118e27a8a0c85770b4415d442d8b3a281a1b8c44f015e1322146c551051a1564070855b024e121c6af428d8aa2156c146429d89ea2cba146c46301c246942e18757051a0bfc2da85cb10ae3a2c44a829d14a60fb429786a306a70bb46b242ff8ab22912146c7450ab2038409384630b860bfc34a83531f1e402c06780c90dca0a3402b925900410d4e2e1854708de11c478981c3076a03241b890db085a008217fd10708c630ac17f8352894f3a2c44a829d81ae0a7486843a982b20ea2243c4f500551206240848708f21b02243cded090e333a240cde51bce1204666449d83e218921d4c085075110b621680af09b213243fc84510049126e02191ba8933065c94344658fc64002231c559093101862988f2908c618dc030846487530ea40548020893313d427c8b34892f02ac0d5449587c61052249c4f909de2d02232c0010a9235fa12ec1ed05da3a0a0e3c3ed10ae21840e3879904b908661bc821888870bf41b1442d8d2e1a3c01243a987520082208c3ed16e5101e25384cc877b000c75a42918f0a0a441de91db087102ae05280aa87530a1425440ab8156015a1b8c50516850d4e27a91b485bf15f404b41ef84b20b7c0f742ff85fe0dc20f7c3e303dd053e0a7802282830f344bb4123814a0502084c05f021a198420340e18aa20424070855b1cf6064c7cd835322be156413f80c50246) (ReplayFast.packedGroup 6 0xb2c93844a991162c3482b8a1c84b7096c25445158b3a27da281cb8f0c6a4852264d25b056512862778a0e835f16743bc85ee812f094428140938ac6469200bc097035e2a943bc84a1002e123c1ef839113da16741e883ed03da024c56084fd23e214543968aaa89431de453a82d707da476440c87a9220a13bc4f68d8b157906be04b81af091e128426445078e661502264c77905a20fa428384c913ed141e2d981fa89431de425043338d2a0cca250c097035e005c24783910ac60b442d983e9234a2c640fd87230e5a1bfc4ff41af835e1de42508097099313bc1638ae6894310247cb82bb10321ea44fb910514f506be04b83910ab6016425084c907c206bc7cd8a2709ff1de42da82d107d20f3c78b44c98ef2451415d881709de225482b86490e461bfc58044a18ef20e446c591450576205c44a90570c921c8c37f8a8307221bfc15d88190f52362c88289fe873f16d417d839d879e267a058c55100b1025e27c80b113a21de42e489b1134a0fa416885b5073a100c1bc82fd043200b426489c70b3213f40fd91f11e2e2624391839f079e3c041ae8d3f133e054403984a11d12021404b44c9a0ce1c7c4c482210b3a2dd44cf439d936e0d3c0959057113e228440a879916fe277c4e3899f0e3e1a546c0412b80b21564090c4f5137d02c605884090b92048409580b10242172457a8acb04320fa4168802d0b6607ec512811f07c22d2c2cc87e91e2e21641e7883b05462a820fdc59d0eb104863bc84e902422a941f485b503f60e7442b8861112a1e643b782bb0d46059c3348352873b129427a8b7f1f5a2b8457589f706c246e41a680990cfa152c53d41fb89ea1322090c4e90b92086401681210996215c2018379112a19243918f0107da16cc3b786a30432171c25284dd03f63aec27e839c899713d45bf8ab9073b157c560412186f2048442b8861112a1fbc3cc82bb073a132a267c6951811132e16883e90b66100c3b786490d461c8c78081ff06b30a8405e927682430fa41bc840309ea181c5bf8fad0ade171c25281fb102e0aec4ef8121023e1dac54b4121a28a048450d8695237107ee2d9889510821dbc32486a30e4613744598804816302c40fd431789ea16d43b787e90d46485459641fb881217242748b0d159604ac16883e71ce6205c44a84f5166a16d4286876f00b21a8c90a40b18ef207ec55284e915560c5c4308799099639cc26282c913da07b4058431789ea2ae42da850d0fd201642a78ac083f71de418b4183810a07ec7f48f8f0d22060a18bc2d109d20c5c26788610f320d62267c4e9062e13d426485b30c0e15bc2838ad0899301642ac8ae0862f0b4418b84c910c21e6473982bb13be0f4454181ed05da02c44ff44c98b66181c5bf84f50ade141c3068afe862f0b440ca8059091e171418b88610f3239cc305431789ea16d43f483170ab22cba18bc54f09fe001471a41fb8b5a17142528085203207ec26f42c59ace0c5c18d8e1b058a39620cfc3eb033d09a674686e084cf099c1348d1687df0bdc1f78a4f099d128e05e830884731324781844d0471052630888450291001e25180068c2316e430941358b7209c439681350c21103e1fc8e8b112a035c39b80bd025a43d492a840e8a2b168417e8d3b066203dc38385148c5b18b401246358d4618d20a5c7a90296067231cc7f51f0d15fe12889df22a6468a207c4010afd08f627e823c83e30fb420741d38cca07c412641bf8f8e06fa0e8c1d103a6202231bc2d500c518d605e8f86899b18d426689b88c6b0b4c1678994857b1dfc15e44c38b8a130a319c9b70e5a272a317c37b21bd18b6200820b0706016c53342ab87be0aaa314c9cf138a159427589be8c4f1cb44d94625817a2e12051c5a301460694376458385960d9c17b81ca8587160c161461580e609222ffc55500b117ee4c785eb93963b7c4db459f86d214ae2cf906c8a3b14744f880ff141d147607d80fd15c514362da83f30e5a141c2b791f089d313bc2f584e903d23e6a283d057026a17fa0f4c4ef0b92157c0f444e98a0e1de43b984e909de0bfc58d8b3d0a1a09bc273838b14be18b455e813107f2081408f8a9316761474391925e8a1b0f7428684ef15ce0bfc59e83dd14be0ae43e487ff04e214aa283c50709d213bc17f85fb07c2185459e860716c62164430872d10761e64580811f1676003c1518a9313be2af230ac4ef05fe189459e45fb89de17ec30388610f321044573450789d213bc17f8b3d0c0e215c44a905704be185457b8507148d18562938b1a89d3148430a87790c2a13bc17f8a13167a13a430388610f322edc42c87a920da495c3138b0115ce18a454989df001e2af2314c2210e3e2cea313c3bd14bd185629086270c2a13bc3148b1b0ee61112314c6270bf618542778b1b09de284c3b985c915ce0f541e187b90f7e1fec3f582711602081454981e9013a199c178800f0df22af433e827c8c4f1854277862704de2c6a313c5fb0c0e21643d484ef142641b457346158a4213bc52f86290bf6189c3b984ef16361854316c77305721f34580889f02921a8c17888dc8c5313bc52f85fb09de284c1fc8c3315cd189e2fd84ef0a42189612f8a5e8c430db41e6840c8c330f3c1f488d88b3f03ec2cf461587b241ca309c1350e5a3aaa308c8011d55183e35b86e684430f7c0ca840306f2)) (q (ReplayFast.packedGroup 6 0x1b82167c15d059d0e762be839d20ce0a342f0439d873a133630589ba873b13342be83f513760e7483389c6873b16cc2cc839d1e2d17861fa8f331d16215c40b815d16fe19ec4ef8a968afb15f416790670a1d0b3e167860710c21e647dc8a528b5f03dc1fa85b30a620574098856f16d210ac1b28723100a16bc780429fa1c604b44e58cad23e20a7c5834117822e0162153c5e11b1615d208bc55b054e045a326c5b7234a172c42c87a9195a2c0c54185f113fd0a9e17782a705de005c2a8864c8c9712942e1864a8c9b16dc28487cb0fe61f1c3d480c507ea489c2ac84f505fe00ac4df84a50b862cbc54785f10c8a283435185ad0c97402462d846f0c8f013c80c4645859a3e1a153c02b05fe0fd42db86470a1203143e287cb04a20b343f982a70d461912323c55113f2390c2bb4645a42a18fe27a834a89e713cc535463d8cba1b8c3748e270049045e08b80170cf20cda31dc6f50dee19740274437886e29aa08bc11700b117f627489c2822f0bfc08b8058853702641b04117822e1de42814285809e1bba08bc2ef050a17f408b848f05350e064cf83bd13c90a6e8a28551234a0fd414d411785de0a141fa85510ab2156c2e185ad0702045c2388f8f017a44a42cc829c8bfb0a142fe842d0b8616dc2e5860d894e215a2fec2ef07ea154433d855b0b8616b48948381022e02f486b4285802e15e400b8a650aa2005c1778a53091e132c28782848bf316744eb45f78b3210da2bbc599169513564c784d513ad143e2cc8a608997277c51a448b951626ec58f850f140d0b3e16782d3059628ca167ca51059e28aa177caa50443088417790dd062f13e456542ef802e0bbc18b8a3c85df0bbc1108113126e10a62778abc85df08842b182ee862f09bc55983a513d90bbe00b8a3d156629d41e782d70ef20fac0668f90854716742cc89e884432a944d28221002e0a8c29e8a3d062e2b1415c87c70f921ea43ca87730716122c4f68429220a0bbc53a448b8ee60f64245894f1555122e1c583d90c222b041b1cf6d076a18fa18bc4f50ab22ae2151c9a5002e088451e85b707160a8c42b87e909962b042a88ac485473a2c46d8aab07f60062110c22104df1de45594221934a005c11084e91cf628f42db84e920ce03342e5826f10c21e641f5801f14e909be06683f904be2ab429792692251088651e8ab3077a27b20a4c3d70bed03362cc8ac0805b13e455f4017802e00b40668aa502922aca066c02d154a0334137802d0c1a269429e833107b20d8c015848f062e216441d89ed0b3a143455582210e3e0a8c560436393da167482888590f52441453a431789f227ac7d68ac284df00b4066826f154903360168017156500b601680cd062e13d42b48362885f27dc87f8a7a884713e457a402d862e0334016838d8eea2bd2016c0cd002e2b6c18b8613066200b40668317071900b62e4855f0ab24694016860710ae22544458af4871b13d41b1c4f915bd0cc62e383dd109e051493a432987fe21ba18bc017019a2b6c1ca8017019a436456d429990b22dfa066c0cd0292033400b84f5037715a458b414987fe435414c874f071903360dd8017019a1dcc22280170376033447980170376033450384e9051a0c5c833876b094a171c02c90f90b5a0f840ca8b1f08461a6c35186af085e052457c840306f2426c41f8331016a021419481571f1e3444826848b1dcd0c5e87c831705190a4e9378362819b03344dd80cd09d2281c87c8293062e01641fb84e90a1a2be408f867b0a5e1a8c211d0f9028a49da149c0cd140e13a42d690f90b921e14211802d00560a4c2a882f3060a19ec63683f7032a14bc35184a5010a424a211d0f90a1a108c2cc8af9023e2c7a211c3f709f22c642978b0d0e461a8c1bc918f0bfa49da205c08524ed0ce62cc85f8862f489c14981838b8a060a066c3d9071603344c4831708160ffc43783d90b8e49d478991850192041478483391a761d9a066c3ff09d203341ec83ff0c7e0802205c3ff01990c5e0d882fe840313e451241b18b5a419410081b08377005c18b81bb09d20d3a04bc2cd012d06ee211877308160f5c1289105013a0b3404b87b90f7e19f442087eb04ee077413789bb0b9206ec01685038ab20afe27a8b16837714c415f8b1f09ea184458b8af90cce06ec1bc86ef233e1d7c39980c688171dcc048840a8377199c38c842f201606ec377442387ee1dcc2e4828d07160ffc1ec8423059215dc247802d0f8a44143dc84f50fde140c1a54577851a0f643b983ff0716108c164877507ee16742bb83d704a2441404e851f0f7e1ef417a87eb107a09dc0ee8331065e1c1c38f80f721de2d2a2bbc28d0ee609843e242bf8b8e0654226855f24ee0afc805440b84de175a18bc017062e13a425a85b521fe102a18bc63b062e18d431e83f70b6a167402c852f1632172c353872d10b2274441d8b4b15422c3407e8577044118f631a83f70b3a01642978b190d4e1cb45508b0d0e3e088218bc195068200ac27c8aa107ee441427c87b90f52225442c83168c77005c31e864507ee171c2ce852f0d463fa480480cf0c760d4e15b8352881726ec205899e8c8b01642d990fe8c7b005c01586350c7709bc54546358b6a43fa309c4e91361183627489a4889b1acc2528501018e013c226926c8c171dec4e8454b85960b4c5504541879e) (q (ReplayFast.packedGroup 6 0x18472585c90f0a486c2e4830b00c201747258785049e047406c85310262058c6bf411d849e0e7c06cc48f00bb036408e805d09d20c2c03084e711e5036602e80d9029e047c12784e9131e0de417e830b00c2100482487b90bba27120a7c05d09d20bfc08dc24f0bf5036602e84e909b60c2c030805d05fe093c2da84e90b96215c44a898f07f2438c8b9812d0e4603642f5405d823a0c2c03084e700ba23cc08e805d049e0c2c03084e70236419c130814e8237017408e811b0616018412784e7029f16d42e58857131e0e044c7899f137626dc1e781c720c1046e2cc89c6820b1de458f405d823a041402e87790616018412784e720ce362407b87730af2046c58f8b210cf60fe4169411ba44e046c3bc85b709ce1dcc57c83f1025e236c5b487c906ca1ecc0ba82e70cd201e431d86f90496469c381405d823a0c2c03084e7020a0174085c55f09ea12a202ec1050ef20c2c030811d020a042c02e84e7029e04c48d285b70ee6037c2eb8b1f01fa17c43dc87bd10821ecc41e83391d55053e185806109ce2c8202ec4e70bae1de43b984e701be489c58f85f10f723a2c46d8af906f205fc02e8739009e053c3af83af0cc218f40f1410b849e0474185806109ce15e4082c10b04da122c1858061077a419c08282ad05210416185806104da042c1de8d8907d616dc2e58b6304fe438c4308723017a04b43cc929d020a08541ab84cc877b0ef48a2895d055a27fa085c26d091610b4833867b195a042a216c48b085a09b41fc848b0616018465691f121c61c8c09680d915f1042e6c4810b21f20fe4185806121c644a48f8812d017a1c8c94e802115f208562008215088509b612784c520ce143c2da824f09160c2c03085cb10c21e645298a3516c60f3c3918bb704d91316245824f14a6275c2fc85b5049e0c2c03085cb10c21e645b184c50e4609b61368a4a8917047418584e700c10e9e940817a823b047427489d1023a13a427689c4829313a44c7411d82920a340a4811d0ee60f8418590c500c10a462db85990cf62a5c2f68b02829312d40a4829100b213e412f8577053f157c27a8b34852304740a4830b00c2154408d82910b322c0c09791ff0d460a7690a829c852332b41674149849e0cda08ec30b00c204743b983190519047608e89d1023a05241488a25077a2c9a148c24f14d508fe2af89be823b047414f829102920fe411f83a7140e133c50f43a78b3a0ef412f8b20853f0524148824f14ca275c51a8a530b660b641f681fa85230a442db8149061601841fc829f140e27948a283a70c3a27fc40b838188020bf4594429f852216dc0a483bd0aa2122a148c149049e294c51a82d90b920fb43c284d5052229820a4c149023b267c127898f023a262211fca9b13ca16745c34149847e052418580611fee0a7c2ce84c907650a7e1fc8b87053d08fe0a4830b00c208fc39c826c847f15443264149849e15ac27d8a350b6a17e453289d70c0e0e0442c823f0f5205222b5c24f09f60e7c53244fb8aa216d412783818bf2172c42c87a90701133e3708e8d0c3913365418cad133d132e25291b8897b0d0402c44a98ef22c5a06fc779140d01760bf871d0e32037c2c7804f00ba389a215c59d0b36261220fd2ab10b10f660e08f131f0242621e0d099009212f21b9cfdb01bd0d8e42c87a910ae22542ce90f720ae2a0a18cc3d92189093e1858edd00c3093c33c8061096909862ce898880c3005c12782ef022e0c6491282b1018a0fd479987cb0fe61dcc13087c50c8a1d941fa834700c2157c31f4319822e093c1ec85b30a620bbc00b84e90716107c1fa81311e6605743e4856f0f2a10ac29c872308ba0d8c1fd82fd0b5e17a41b9823f0d0a1fb403991a50782058418c8b370f5613821b1c3f502ba3ccc3e6889f0b32167421b84a906c6132628689fe895314c483384a8886f3b7c581441f849e005c17783d9083e42fc264811f0bf210da264c50f086d0c6617e838b24220fec1ec8193126e484c02d8318883f005c1cf811686c70e2c1ec8362873f1434525438193ae29842f88a34859f13e458642639afe35d420f8d72849f098c3bc8263049e045c17782cf07020fa476f89b7023e13ec4c44381938e16644fc42cf849e005c4c742639376093e00b82ef022e098c1278779059d0b4e79987c90f661f1c41d8380859f0b3c15fc55f057d0b3e52983f5049e0b3c58f8f330f921ecc3e3883b068e281c391867b0ee603f416942cf89d239ec52982cf049d0e061a383398e460b4e29885c91d7a43bc1b287070ebe199c2b542cf87ea3ccc3e587f3163e2a2c1a383f5018a1d94322424f89d216cc16783e905a604c40ae8f330ade1f2c3e48e8b0fe61e5440b853913be0ce483383810d2a097412782d109ea031402a839b8e5e0a8219cc15d0bc2133c8d242d3859e13a419c90670bf2181c42c88610f521e6416986950992275a19cc2cf09d2143c303885910c21ea43cc82d31cf6298492b89d685a7132c167ca5302ba0ce42164263822e0bbc00b8263059e13344dd839b05a627421cec66d04990b4e1f485b305a607ec4c4439b899a419c4e885f7138d0b3e146839b059e0e741de8200873b16cc53583e905a607ec4eb439b859e10b41cd42cf9cf613a2131c11705de005c13189bb073e2742131c39d051a0b3c2ce85f9085a27942a583f504c6) (ReplayFast.packedGroup 6 0x171c06041b189d210aa0c7c3dd036104e61778aa281b305a406c40618616018208bc30b022d044e054825a821f0c2c11041038596063a060c1950501021e16581ca80fb0a6c0d140078ac6044c00384f91541008e1ea807c800f008c86e80c1000e008c0438b4b1c8610d456040c1800e018c5304087800e018c53085b721fe286a003c569000d01f62cc8103010d001e01190dd0ab6043c011859900c6006402c85b5037606f44fc8007086a2ae2003c023072e166403e89f916fe215c745818d112a13f421e843f086a2b2c48480d70e6e434469f80bf018204e43528006837b018c2798a588377290c4fc843505dd043e0878113a1ba008a087c063021e0f4c10085990206021c19b410f8ab6006402c85b321fe27da043c5b7083e172a017cad11dbe2bba011c55b005e021c011859b005e018c00c8a5315b62c845bf88571d1646ac57c838500fa10f40dd407d96fe216441d84fd003201f4289831b063a0a3a043c563163d008e0178023163500be0178023144d01b62da810e805f156c2b1805900c6008c017835709de207c40a8b7f167500be2da82f905ae0f3c85b4023805e008c281402f804613d41568059010e008c017806300da2dfc58f406d8d7e16d4258885710b23a2c44a8a53031a142406b873722e6434405e80bf0d4618c408d806d055e225486886a31d161cdc09680d7017a0fe45598113094e0d54270406d8cf62044299806c823719c4356880f10f901b69078058805f1814011c56300c600bc011806d0b6e04742e5406d84da28c2011c02f00c6215c7458a3516f20fac430879910ae00640b38a75223e104c0e383650592008a017c11f02360d5c40b806d1d1646ac1f58087032613d42b08aff070a00ba036c11b06ae207c40a8b7f102e3a2c8d585b707d60f3c5c48ac1050e2c0a017c0050b6e3a2c44a802f037a22ac0368624823707ac03184f5023629820f5c2d7079e166488e410f87da0a5a049c49903a9021e03180870126043c529859d017a2a2c0f587c701ad07ae3d490f6821f281c049c10f074a024a087c063146a0ce4049c087017a006419a85b707d606f474587cd102e227c1ab89db079a050420989dd0592276486886a303d5021e0438a8b0b6a43fc503808780c6024c1d28087067213bc517408781260e9403184a5049e0ce415982c90bea3c8408786b70baa0c9c04381f885670fb41d2801914520f442ce8751082613d40818819145a28c43d482b2867316742f7424f80c6126a049c9e50126093c19a42b385360aca19ac06313ad0b669578b1e858b0b1472442ad8ac22c5a0f8d21d002d018e2b18062810700640b3886680c70ab476e80630106047c16c82ad1dba2b0400b801924e60cd45428a7f02ce0b440f843359f3613fc58f42d980c60ab476e811f24e6005c16c84f909de2d0404d8b1a85b316d42cc801907da059c13f8f1705ae2a0a156c2c700c50a4616881fa840716d42ce829080c7018c1018635152d0a461f681af084e29ba031c20313c2018c8bb8a0109420fb400f8817112a22ac351921509ea282a031c2030b6a278400c89f3142a0a4450083ff1dba27a412882cd0b8e49cc74989fb017a415c03188990d4e144450c82f117e10a461018a1513c200644f984a107da0b5c13f801f13f6205c0a38385112a1fbc32488ab0e461a8c1af81ff23ee27a4128835884070a442da8203255e1ea442c87e8852349cc14882ad22ee281a156c5990b6a172c42b889500b2415c4ff42918b6a3b7400b83ed0b320f3420489d91e2d09fe82b8e7d028109b62cc906083e30d9c0f8425d9e260f041ec42039dba005a00cc25d04060c2c00c801700ba423c6c585f884bb09b418580190442097410181170b66005c2e588610f32277c529426d84060c2c00c801700ba437419b425d84060c2c00c80171469080e02e825d242e080a12ec05d0126080e185801913f208820a7c203236504ee166833482272c8409d8af8803301742b18edd00ba00640a781130a1e156c2da85cb10ae225410aca4b20ae29920f1c50f20a1053e00c805d242e00640f1805d21ba044c0a78059042a0974127c3cf05ae3e4a10ac01900ba053c02c811304da053c10a41e380ba0064127814f02263a8c2cb827f0522078c5a74291879e0174751859705b23e4a13fca9b15060174751859707d604ec87141e3879e0fac8718f930276078a136c11d07d6438c09d8a828227044c1f0819305fa10041b98b8c84bb16dc2e588571d1646ac57c424f829e01641c3824f16fe13e458e424f90ae3a2c8d582ad15f1085602c83871dbe0ab453e41e385b22c3208ec599152d008e29d8a828033006408e85b7234a172c42b8e8b00ba078c1fc91f10e6e1c8c096802313ba04ec08f41e3823a16dc8d285cb10ae01741c8814f00b212342db83630b95006608e85b7234a172c430879906ae43fc42b8e8b00ba0e440a78059140e46ac1fe801913fd053e2ad805c823b3b744eb805d023a43fc2d9811f8ab6016208ecedd1469046e2b08a5881f3415c581407d8b322dfc27e900680bb01f406c805d0616018407c88f280fb017418580610b92392c08d807d02aa308c17187848237036402e802b02350366274805d0616018412c811d01b20a3406c877300ba0c2c82e806081b313a402e830b00c2096406c811d8d2a097206cc05d0616))))) (q (q (q (ReplayFast.packedGroup 6 0x205c40c881f112a1ea440a876f09ea2dfc351807d24ee4024067835280fb008c00b8b4b022a2cd42ce807c8293067c252808b000e123c01185c7002e06543028695140e03ac58f844d237205220cfc08b07ee16d4011801708f20f3416885211e2d066695789c682f71a5422684cb02930dc493b813b800a0302075c08b01d5043e011810f020e0cc41a7410f821e008c08383f70b6a005c045814900b204ec1e682bb102e22543b7815d8d46485409041498046041c0a4814f89ea08fa0a4c023020e005c045813b079a0aec40f881516fe271a09dc1071375043e0118107069d03ae07592ae81ab008c041c08b159e001a030c08b13ae23c45324023804628f408780610106008c04589d7131e290c47880590ab20352087c08b000e00ac24780830046043c2b183f70b66022c4eb81e310ae225410a82050522294a041c0830046157c06ac4f514b1020e01180d50292020c02c80230a1e16b408783f70116064c29786a3033d020e087802301aa022c04183dd131e14343bf894f1495020e01180d5027616d40458a390a1e020c529413b9cf6052206ac02301160cfc00340238276053c01182ef011627b44d2859d02b9008e0a780230b6e022c1fa8b7909de1f3444f876f0d4605ec02c81c706821294907906b033201c406a417b81162de474588571f5a008c09d84f50abe28320aec4e50785053e2b180228277008c09d855f072504ee0c98023011604ec1fa80230b6e022c0a78b79018a1f2c3e487f30f2a13d476f855f02f60574098856f0a722a3c1668251073505ee04584f5000e26fa0a7c0231cf607a209dc05902370d0417f4023823604ec56082ef004627b209dc11b234a05ea08dc10f023604ec56084b10d7e02fc02c85b701161fa42e1860c8277043c1fc811b0b6e022c5bc87cd113e1dbc35180f100c204ec0a7829d00b1067e25285c3097e322c325414f81160314838872307f203145bc818d01162bac4e384370ed6089454b8b1f07a60b34128833882772de474588570b6e022c3f4411b85fe016408d86bf158213bc05f411b81163e6c4fc410f89f2043c5354117879a0aea087c11b00ba043c08b84f90ac6022c5bc8e8b10ae069208dc13b062d02fe1fc85b7031a022c2cc84fd23e244a42978d3f0e5202fc08d413b829e022c721817b0b3a15dc09d8059055e289209dc14f0116390c0bd859d0aee04542db8edf09ea2c342118a25166a27441a6819f06fe2a841fd83d30275045608a8a24834b2dfc5a5417b811627e20bac193097904560458115000d053e214808b09de390c5a0414787d629ec4d88269003d04d604583a513ed044606c8ada8047022c011410b89f20a7a083c08b0026001a078c08b1cf6001a075c7a90531025e07881288117022c02e84f5012e09b2045c09701160a0204bc097244a1dcc0758445056103ae04b92250716017407584f506960bac25c40eb812e48943b987c50632025c912805d0116045c177814f09de0a9a04bd225071a022e04b828d0116025c3b982a909d203ac1ca8b0f056216dc08387c5126e0ab407b8e650ba5041e04b80eb0ee60e5458782b107ba350429e8b790f921ecc3e587f307ea031404582a909d216b4185826504a20b3417c82a10d4607fc27a834b094a4854336844b0692396c098824900f2094c160817481d7025c04582a90ee615d407582b1020e14f41728d41075e167404b906901a604b4767859f0ba5041e04b85750ee6022c15480eb05620ffc7b087c5013a0e541e187bd0f661ee43f780fb07aa16740c58251059a0fdc09f81a50a3e174c295817b025a037418440eb8116025c154857507861ee4745877316f2236c29e85930ba5022e04b84f50ad20d2a009c08b020e08bc08280130245022e1be808b076a0f8c0d580eb082904162e38111020e08bc04282de812f489404b877309ea12a433382e72455025e082922511e6025c19984e8820b48941aa4097a44a025c13740df86ce0a5a04bd2250bae1de406f809703264894185877311e613a42d683f70216041433d80ff094a051c2bc85c704b61a2c34884f50952199c2ac8059026a2be402d86fd07061d7a12dd22511e613a425285ad0ee6482c80c91cd015a029c27a84a90ab2112402c80c7026a2be420180ed070623da0a3c8f3020a13a4166877305f213d416986a30952485402c40df8ef2489423c8097244a037c163857881bf0b349128773031a2de417c87c70d461d9412d920b00ee000204bd2250bae489406f8251059a0f4c912814707ee1de42ce90f7013a025c28f87b90f7e069433e8e8b0fd62de413b831311e615e414784e90b8e100c1c1825d1d2633fc0c38d50828f48942eb922501be094416683d307ee1de4912859d21ee147c3dc82f71d161fbc5bc857915f20e6420181470946440a1aac4f504d90ce61fd837f10c50cd62af8a5885f32de406283f50c710ace1ca8d7480cf019c0b042ad85d61a62112c3cd06da089214dc2e31d850a5e1e6929a851f23cc57c85d701be038417b825103161f041e1428795f22c7c2a489ba82330eb408c42818ef22b6a136c5690951067e0988acb164e2bd4136836d079a03dc0cf89370a9509b65938b6b15e9096e559851115f1093e4e3809906c226fa110cedd131d04961bb812483970b2c2bf41c785fe17f20dec3d51e5906ee1f5840c8183) (ReplayFast.packedGroup 6 0xd9435182c903c900be0458017128a001a015c03b007200dc06c8a43006e05a4017802b002e13a4041803901b2022c0d381930682051c02c402f8056020c01c803701b213a40c9801701162b6c1ee82e90682079c017402b802e00dc2748083034e00e406c808b010e00ac51f81eb145100ae01b80d900722bac00b803709d2020c35f84ef052a022c05f802a810f00dc01c80d91486020c01b84e9002e022c06083dd010e00aa060c039022200da041c039006e03642114039802e00dc27480cd09ea00e406083348073005c01b84e90106487401c40cda43a020e08580828073022c01b85b50072104440f88150fd203045304083811600dc2da80390822207c40a8082805700ac02c40c18182022c01b80390cde05d427440c1811600e401b836d079a447c40b88950b6e42ac3918d9d0d460fac40f88150fd2409c05e85f3002e07dc581402b83261adc0154087802e0ba435f84ef052a022c05f81e7086d00e601c82bf002e00dc274860502d2021c143921d14a5021e00b86050b6a022c58f87e910ae0b9c207800f14a500e621a8016806f00dc02e89b1010e0f3401c85b5006e022c4db827f06ce01646ce815d05fd021e01b89bb0182280c00b40398072021c1f680c10d7e16d401b8017052a022c4cf801f102e22543b784ef0d46271427a89bf243a129483e898f00b202fc4e38037029d00e600b8039018300dc25a4087806e26ec00b82211fee005a01dcedd002d00de01d80f1002e022c00380370511018e3518e12807703c401d802301163b7c2778b008077022c00380170072005c011829509f2158c27780bf167100e61f1819301961adc1718259080211a414d821703e6017c145402d85c60aaa015c5c3241e034408b40238116123c00340178056008c00b8195011600e401684e9007601641a082a30b6a150c031403b805a00e4083402d805600b406a89a4805b00ec01c802d0046171c01581950116033c0bd802b0851018e01c802b13d900ee0158023011600ec2478063134900ee01c80230056005c4f680eb158100e601680230b8e0654045803b09d216b401c844d0a02030201cc023019a00ea016c0230056065404585b5010e13a401c802d0682038427c8ac281c3008c043803900560382016c02b0046005c01688590f520f0c4f6402d8056022c3f4802c820f00ac01180e1802e022c47889ec8073021c27484a509de008c2e3802b002e065404585c90662038408a805911be1e14083830505e631b4219851b0a32394c6b58e5d00720c6c18e88251ca23884410821d046e08d47208e57180a337a083c0230056062455540e18046021c066c4e9066216d401580170116033455983ed04f5021e01589a5004600ac070848f0ac6021a070c08b00c613e44d14087807613e404340cf8116018c4c8897f035e2682043c02b0046005c55f80eb13d500ee0158023020e2692015c02b09d2008c00b81950116171c01d8331010e033c28085a90682113402c8fe9201223c4087804f08d6118a067c03b0056021c01184e9066246942e383f70b6a005c04585cb0a5e2c6442c86a30e461ea441d8fe920120f0c06780e100b2485423140e1a34a022c46f89ff0a62286c07f90ef0efe0adc1bf92b4810f022c015808709d2008c01d83310b6a172c2ce8200810f00ac274802300760cc400b885710b222543d4888b088100ee01185c7005613a41fb85b5002e0654045803b023a14042d4834100b223c4100844d20163fa4070810f0cfa1a5402789d913ca11ac5038f17141a0db40e5857104520c4c043411d805600ec2da8023002e022c8d280e1023613d43f4860700b2123c09582030ab2282a08dc85910c21ea43cc83c30822281a01dc0230b8e00ac2748195011616b401d850102361134060411b821600ee045802b0b6a00ec3f484f509d20fdc011801702360474303805902421a8c45588a10f321044095c559162104862e38195201611c408b411d805613a4011811b0ed6022c2da803b0fd213d425285c707ee005c2b8811d0cf62cbc12883d3059a277c2c1836d0896205c5818d9d010e22543f784030d460bd43b68fe908161c8c05e81510525046e04585b50076020e3f484b2807700ac27485ad0046171c1fb85b5002e0654045885710c222543cc876f08221a8c0418501007603067f49009021e013c2358005018202b42278ee6821f42c4265844f0275020e2da83f70116215c44a876f0d46008c01584e90b8e0654041876b1fd2033c08b810f00b1045e80485ad094a12fc24c846f0b2a07542828646821f16d41fb808b10ae22543b786a3005613a401185c7201211747f480bd002e21843cc84110d521aac3b68859107621043f788df0e4a19ec49d8b1f151603fc57e90ef04a20b34099870b0542119422b408390ae22540118017005621843cc84110077222c593402b8106008c01583ff021e065404585c7022e1dfc0958115023613bc01d8501089a402c7f48071056e0a14235812080771dfc369803b132d04ae0418023002e046c09580eb138d046e041810f1311045e04184b4822b022c08d40838046020c015407d83322622015c02b00fa04540458023002e045c40c87a9021e26242ce81a3255e13d4127411589de00ac4e2407d937600ae087808b000e00ac24780230b8e0fdc2da8017033e05241e682fb022e)) (q (ReplayFast.packedGroup 6 0x16940f0917c827b178c8b3412385e20b9456540f593da027453a40c185aa0b3406040118c060ffc0088389092603d401ec03f007a3c2207ac0f5072a0ca207ac011027a063c8bb800705e2050434e855919a601ec01c401180b2004c07a88231eca180c09183dd0662171c38980110355048e07a805900260ffc1ee8165109e418c0fe8f1281eb0ffc6c68059002605440ab8f3d00b2004c0a8815701ea001c09e815d1e12048c7d2837f0a4e050434e8ddb19a605c46ac415d87fe0f741bf84250efe10640c3815702a203d409e869d0282340c0718cd3007e0212008c3ff24ea00447894155880603b46c6414f85ee03ec440414985a20f440c5809d029600720a3c73f0239001e00386288287001c4c64141800e1caa09dc007239d04d60038ed68257001c4cd4125800e25c208fc00714e104760038b3e8237001c5114117800e2aa208ac007159904460038b0a821f001c5a4410b800e2a62083c007169904160038a5681f3001c52e40f1800e2922075c00714f103a60038ae481c3001c4d740d9800e2ba206ac00715b1034600389ce819f001c54040cd800e2a42060c007153902fe0038a048177001c50840b1800e27d2057c007157502a60038aae8137001c55b408b87ae229a043c7610ec6009203fd083111e26d4567807f00f902060038ac880ff001c3b98ac9000e390c534407d800e2d42036c00715da290476f8acc80c3001c534405d800e2a7a02dc007150d01460038ec6809748e430c40478026047a01dc00704e500e60038b32806f001c563402f800e0314564402d800e15ca009c01321c2005a009c567000e2bcc0168923002500b60038013004609cc0138b0b0c4e2c22013c38505ce050c10580270c1d004e2b380130057005c00ec00715e5005e00380ba8027159c0038ac90ace005c1638007002e00ac0098a9f167e02849398b0b06ce1cb41cc802d020a2e2c00e812d07dd00b6003840904e619a41cc927316160d9c0168fa51ece011c024856904922ccc76d86d0805b0b44829812d06a100ae0038b2501362d4427882c7167d005e01590a9000e2b2400b90a90055005e003801707d200ac1e68a6905a206342dd80c5171246cc02887730f8e1f2c7458b0b0fce1fcc40b840d06ca19a40168a9f04a2293c322830d0d46012c13c402d800e0bb407486690ed62cfc243868d0d26016c3af85630ad229545a48b33087a371a015c0070056159c564402b802e0f342b3800714d216ec003807f0ee62e2200bc007002e00ac0169077159100b600b802b20ee001c1ee8a69018a06348418a9f0efe41045858511037d00ae015802d1dca005c3c0802d800e00ac73d85b916a229a45648a9f00fe031435382510ee618da015c567000e0cac59f4023800e2c9200cc00700fd005e00385671649001e00b8edd0116001c00c805d002e0b84011802b0b3a00bc171802d006e294c0db8a4a806f022c003801902aa005a016c00700ba008c0458019002e0b8476f802d074a2be2016c2e3005a0f1c092402f866e022c003805d005e008c76f82ce805f005c04580070032096402e82e107be17243c28c23184a1612015c02b005e275c04580070032005c171805d004600ac76f80370d2a185c09289fe806f022c003805d00463b7c00c801705c600ac104802d13fd00be01589d70116001c00c805d002e0b8401585c900463b7c3c2921b13fd001e2da8007005e00ac045842e800f00ac01780370072005c28a848f000e022c4d8861304be143434a8a4315a224840364037806e001c01c802f011600ec03084e900fa0e940d781f1145101f60178ada80c326a40d78992800f00e400b808b000e111c0458007007700e4017802b002e2b6c09a8c2b148500e60178422806f00bc01589f6805f022c01d802f0ac616d401b859d0b9621643d483c30b6a022c2ce85cb10ae22544db90ff20ae123c4cf4037807600bc2b1802b011626244ff850d016100be01b802f0072167404585b50b9621643d483c306fe005c87f8ec1133d00e601b802b002e00e4007820080733fdc4eb402f805e00de00b808b0b6a01f401c859d00c20fb42338b6303f600dc29740618b3a16d404585cb10b21ea41e189ba807301f4015803b002e022c0308081007213e41308a2509ea283490e854f13ae19bc1d940818056281a03ec5630075018e358862c80c300ac27481b10072260201dc02b0116469403085b50b96215c42c88950f52018c01d92af01f1018e015806113fe286c01591a5011616d42e588610f32050442b889520ae008c031848f07e647c417b885b0f6621643fb87a9002e01f44f280ff06d20f4c1d38207063e01e450681dd05ca0e541ce40638056046c4c040618056469404585b50b9621643d48061078601f401591a50116005c003802f00c6022c01591a50b6a172c42c87a905b2018603080590056469401c8017140e3fdc44e89d680c300ac8d2803900c2286a036c195080209641ed8641079202bc05483030102130401040618a6201b401591a5011616d42e588590f52215c42088951d16005c27e807d140e0ae4030808383ae42bc3f2406d8056469400b808b000e01b4031c3ed00c614ba036c08b000e00ac00b8945140d00ee2478023011616742e588590f520f0c95790ff133100e61f683cd0b6a005c0458b6300da14bc78b80378e46) (ReplayFast.packedGroup 6 0x1ff435182c905a20b5c3d4808100ba10142ef8fe704b204d401f811d245e046a055c02900c1029601880a50ee604440308017003a237c04940a593fa01f2049c029020d00c603e803113fa0216018807d02220fc40978023002e0dac00e83cd152a1f1c74587a9102e45a40dd805d05a20204042811d245e046c1f1809301ee03fc20a85ab021d024e2de8e64810b16f40d3836f023600e407d807b039100c604281110ee6008c00b8031003902163bf807c80c7062c1e6809d0295017e07d809d1a9e408c67e40518b4a12942ed4041804600ec01380d1002e00741b6840104160e0c1738dc505ae01747098fe7064a018a013c027007500fe20283e303de0b0c02f402d8142027405d40299dba156c2ac80b30022005c2e28051000e00a404285ab0072010401f84d90386156c2ac8085002e02cc0088051000e16ac01c804107c600b424b403f81660f8c2bd803f005a171424b86af0a9a1d2c39c8233064a11840fa4085807e00a4359855b00a2001c2ac802d0166004400b85c5032a154401c804107c6024c0d98455015602d404280a50b2a1414063805f0cc21272052c6af0b161344085854d09021d2c119904700d20c92042c0b3005a0f8c0d980ab0b8a02142c584d10e821532042c0b5016600b41f181b3014a024c2e28499010a008423884de816b02cc01683e303660eec2c880b48053156c02880070ab200b40598011002e171405b80290b1a0eec2c880391dd602d42a88040816b00b405985c5012602ac1db80b4816f005c00e8051016616ac008855b000e156401c80b700ae0db4040810f05a203fc0e78620816f02cc008802280af0fb41fb80a88083008c1f68040805300b405980d301b200a40d64041803a008c02d836d008203fc087402980a206542e28595095a015c024855b0ab230e4059802d0e2e12ac74984151c620eb401c80290901015e01680b3016e015c0d983ad0756436c05a40d9805a125405940d38b1614fc835409387c62232028c03f016617140ca84a50b5a024c3b980d90b2a014428280d32415036605985ad094a00fc01685c50b1a1d8477580a7015a015c1db818280a300fc35986af016616b425285c5032a12640288594812700fc05985ad094a15642e28195000a048424c85950d5e1acc028c505009e00940848182807f044c059402d8166004401d802d06ca156401f840507ca0eec2ad80170aa2095407b80b30022014400380390126016c0204093807e100c00b855b005a040420280e91db611bc2a882550ab23f341da810d0a0a1cc406c40518b8a065425285ad01261802020c02300a2076a016c101007e101420180e91db6156c00b855104aa15647e68249008202cc08982ed221a0f9407b80110a8a1d7c3b986e50242001c011803900a200b41144113802200ea080c0b300220402074c0b3002203a401d410b8e921532074c6690ab6005c2a88559007e0eac05985c50216070c074884f028903a612a8fcd0f1603a2085c15310be3bfc074c481007100fe2ac80e9009a00fc05980110b8a3c4c2a3803909020406334803a81d3156c00b8551130e130a06cc7550e09034e34884b7009d02ce08d80b3023a036408582eb01a503861a08f5681a7005c08580d9003a156c06880fb01a612941ed85c5032a038408083c51dee3d5a070c3ff0b8a3c4c0a983a881a7042c06c83db0592038483480d304b2054c0ac811302020082070c0d907fe042c04082d50da601f206ccedd01b2066401140d98ab6005c06c8099003a034401183ed02f503662ad9107021602cc00b80d90032047434a80d10046364c01683ed031903662ad91071dba02cc00b81950ee604fc07480e10272045406a834107d20dac46580d8827f02cc08e83d50ee63b742ad8195068203440878023010203ec0c7410b8216027402e410b80ba02cc08e810b0d7e00643b981950682043c8a187b90fde13dc01c8b8f017a034c02980808217156c06883d7002e067c09f801915ea1dcc07d819d0f5220641ba810a827f005c90e801d01020b3490e83d7031603ec0ce87b90f521fbc40c81a307fe020412883f7101204fc0888fa702b60dec25141a3a20e044406f8022833f02cc08e413b813e02844f240b3816613c403e40b3802e00742ad84b1000e04ec08d818b07aa318404f87b9033e02e488381110046017417b836901660fcc1788809072a099a0cfc13b057a008a09dc55b0962001c76e91070276046c04f817b03330b44040410988a204220c7c5a1031d043608682ed048d063e34382ba831b0f4420688190f52495c087417b87a2077a0bac36705ee06f42d087d7056a037a095c3dd0485042e03e8781164d03ae07683a30041033e075812b0216237c067415d919600e40a7c55d165d048e2b3803881eb1e0422240b381f6399c0a7408785ca0204043817b02460bac17882e5147a0c0400880f4810f05ec09182eb05e20b9404384f11579021e0da80871da241642df84a51dca316c3b986a311ae3de483791cd017a1e4c7d040878b4a06d42df84a502ea45f40ae916321620c9c62d8fa100923de47df86430166021c00d8595031a11cc77b8458831b132c4524175894a16fc4f681b5117205d462d80bd01ae1f1c27b87a91572450c78e8ac081eb03d423d8abc82eb12942df817482f70bac1728a7482eb3e8412284e282bb))) (q (q (ReplayFast.packedGroup 6 0x5c04191691032016c3b98031032a00740408063023600942e38077089a1bba041c01d06da0342012c669070616ac283875f0e3614942948025075a0c0c0d980ad03aa029c0ab8082804b100c257835b06ba084c0a88025009e07542034083a1e6034a02ac03b0062100c02a86950b8e3c2c78980c906e203b202ac023008200ec00380310806171c615818900ae046c07d802b1e26051c1b6812d0f7a1ea43d9881902e6039c31040418ac600c601880410075011e2dc83ed1cfe42aa020d273005200c40728059021e004403e811b00560f542dc809b24a613f43dc8895108236ac0418080806303f4007c017003a008c01880d1021e0db40208039001e0e0c023805705a2024c168836d079a103440d87b310321fdc40b87ef01fe100c0818251005201640bb812d0266070405e820f06121aac3548323063e20243848191018d011e007808080631afc0188017021e00741c2812900ae005c023811b0316029401385a1255e1ee43de87a91082074441e88190cd2008c209840d0ee6156c02c84fd010216e441b86f30e0e1c2c38483110ad21d7c4048723011a095c29b805501b2105a094d1f70083005c0948061021e007408d86bf255e1ee474587f10062010404041298046011c030802f01a1048e3ad8e451b3214d43a28e4e81f703ec08d41218b4a3cea00fc0f7003e2d0208fcccd01e6334208bccb301d232c208acd5701ae32ba089c11301ea03cc672411399c2035c731410d81ea379a04fc0f51b410256229861f02d201ec04a8fcb0c4614740938cab1f2a027c4fb40df821a379c06f8dec821b03cc0748de481f703ec015410b80f605e207ec2f1043502ae76081168037034400e810f0222046c1b483d50e7a494c08387b91d162a54055400d8036003411540e5816a0342029cf09199204a201bc06b1f41009e01b802700fa0b6c029403781ca009e01380370d7e00c401182d101f9009e013802305ba00c2060c20b0181004e0098058810b092c1268ebb1c760212054cedd010100de01b807d05aa02a2060c07d01820b6c08f41098026155c02c41058c8611b2080c8950fde2bec40440558b46015411e40fd804e020200fc4eb003d03de27b801e81eb121400f40f38906007a075c47f003d03a623e801e81bf11dc00f40d988be007a06bc489003d0356008806081a7100c07540cd86160b12063c1cd026d02fe89081c481770cf47c6409b813601f205cc25907b60ff41e440b780221554095816280f701ec00f40b58602001a059c09109b21bda04ec61b1e61026e3b986bf0031024624f80858902007a02ac43d003d014e03f805c80731afc018401f80aa00e40428053003e283407a855d0a2d02160428ae100a6007c5068039255e053a042c08514b22cbc029801f141a048c4df85f1151e024457f8039152a1f243ca86110aaa2cc2048c0390f020bac0af40858aba00e2029c09100a62b8401c87b91d16021415c80f514b1014e3dc8e8b0166014c04882b91661024609189be80a7048c4df8a59012200e40598059166a1e048bd80bd0f721fec3f7827115fe41cc1ed8edd151e014c55c4091812218bc01c409180722bfc2ae8123137e0da400f8a0d07aa2cbc39e808581662cc200fc01f00aa0044082808500fa00643b98e43086a026a042c67900a9007e02a8301003d01a609e84750e75007e0348039003e02d48548b1480d300e483b80b51669015658b801f803e3a2c40b801f0f961fcc3e387a9010a296402a8a8f07da00e41ab809115720314322855d0eca01a45978a0d008e26fc2aa834700b1007e0428a59003e2cd401c87f109222ae2042c03900aa2a3c1f680b722d2021457f836b0ace26fa042c01f166a01545478039016e021450680690f7e1fac3dc87ef112a02740c583ed22d20d943be82d71d66100c83a800f137e2ae4310827d04a22b8433e8809043201642dc920b0d462bea042c055151e0fb48b482d70072011c4df862106d6021457040b78072007c59a877d00aa2a3c40c87a900d242f450640698072450c0a74055803e00e402a8b3515c20bb40f6838f0cd21a8412680690872249a02ac0390ace0f341f6805514b226fc1b6809115720b4470e4091803e2cd4248803880ab007c1f680550ee62cd44df80b7141a0244595809f02f60b446158ab8816f42f401c4055807226fc02a8a0d03b22bfc13f85fe80ab0fb41b6815c803f02d400f8a0d016e20643d48817112a01541e88777000a00e42df84a514b206541208ab905f636ac2b6805903423bdc2ad8b2f01fa26fa05bc3d10eee0fb475440558eee015440b886880ab1ddc2638038803f02d43bb83ed0072011c16e89bf016e296402a8e4315fe2ae426386f1102e007c54740b780721ddc07940b589e22caa059c555007102161908afe805f00bc20486bf010900be0cc802b07d6188440b8e8b005e035a042c041010902c6062806080ab16f402a40a5814a03541e880b0814b0f341ea80be806301f401880d121ba005c00e81110046011c08d80a501020b4406f88190f524abc05940a5802e008c023811b02220f9c052801d185601740ba80b38ac6043a052c017003a044403086790046189c2ad810681273714176805c807f02e467e802d827600b40664031814a00c4088802300c2005c00e809305ee0dac03e872d11be09c444d82230ee6) (ReplayFast.packedGroup 6 0x1ee020801e806b012425d845922aa179c01a407981ae045a02fc05f19e203ac738405b80b6035c04f407785fa3aec2d891ee80e3035c086406f99a203a4667406d99c603a46724069a09a1bda031c0230051018601190b080bf03a406b8cee80bb37640798dd480b732ec0798cbe80af44b434f867503f1002e090800a801b0034005405180a2002a02ac32d0015014e047800a809f10c4005404b8352002a023cfa1001500ce019800a808b060400540419dca002a01fd045001500f67f9800a80773ba400540398b9a002a01bc55d001500c62aa800a805f16fc005402d8efa002a015c5c1001500a62e8800a804f173c00540258b4e002a011c5a5001500862b3800a803b007407a80f319e1007673780d719d5006e8be800a8033165428d8096800b002c002877315e1005e846800a80273e640054011a17a002a007c5650017002c33c800b0022003c068800b00c200bc011400f8016158c0074011804a00e2005c01101a200ec00c800b0026106c04380571b1a0182009c03b0032002c1cb8013054a1d1408c4013803a00ec1cb80190ab615a43ab8563010a00642ad80590e9e15a4005803b072e009c015818502220d0c10f8ebb1b4a2724091400b80760e5c03f80270056005c34e81410036046c009800b19ba00f40be80cc803700ec03f81410d3a066c0168ef8802f04b401d802b0616026c03e801b02360084014870d0aa60164015818b007601fc00b807c8053154c02c802901520182014c03b0136020476f8ff702210086015830b0076006c08d812d0032026c01483ab075e107401080a90102018451d87b9255e043a010c11b007601fc018806122ee008402c4029807604b41cb80291d7e10841fe808100c200c604d870d00f900a6015830b0076006c08d812d00fe026c03e80870ab60164010870d00c100860c5802b00fa06d400bc017061e017200ec7450031006e1ee91790061005e00b8060802300ec008802b0036016404d806111be005e01281108023005c00880fb003601640b4807d013606d4098801d009600a200ec02106fe0fec0b480110236007403e40299ae602ec6a740218036016404d8edf0221004600b801b00b205a403e809b0022008401b814302c600a46b982db05aa033c15983651dbe02aa014c01b002200dc02c809b0056237c078401b8052018401d801b0e7205a402080fb002e01f404d83fb06fe00fc02280470097390c0434047a2820382022c3fb059210841d683db01820d6a01fc11b02d201f401f801d8592007201fc045010e10841ed803e808b06d403e809b052a13c40234041807600de0108314803700ec00b8169006e154400d403780fa026c721843501010086164800b00b63b4404c804b00b2008402080868043008402d8013016a012c82c8ed100160044027812b00b2058c01b86090f02331201bc2eb008a00da027c2f100b6004c010804b05d602d402c8ed100160f74008877320e602dc1ca8a4b009e3b9461c404f8c1232e4029804f240601a466086cb14d5014e3a4822719860d1465b404f8c1232fa025c55500b500de61c8ddd006e0222020c0c51b2e46ca010c56500b5004e2b3805a8017012c027801301ca0164008800b02620182005c05f0022013c009800b067a015419d80210096039403d82e50082005c031806d186e47f4029406d9ef6061c67380751a4a352469640639e1233247b7400b80aa0fec19d804b009e004c008800b00bf0c5402ac0e70022012c02780130042015402dc2f1010e035402bc09b1c8601f202ac01702c6050c072807b00ae0154036405780f21dcc04d866b0df203740718d2119ee09ac059405582c6050c072826306d20442010c67900960044030804b00fa026c027801301ca01642dd8131004202f40dc87cd113e415c84e90d10d46044470980808043013c00980e500f60e5403c82eb073a000c88c81d3032601541fe8ee10196008405c40558096013c00980e500b204c400885d907f6058c42e8080809f012c2ad8559009d014e17881410d3a0104698404f80f60342025c04b021202d2025c56500f5011e07c8e43015d0086010830701b500860f7820d00410106058808680633b4c61b884f014e03bc7b78021029a004a005c017010e0354062829505e201f468e8b370016014c05f806f00e203dc6b88d491af10096012803124e619e4008837f01ca046c201807d003b005c00e842107b6017416d805e806300c40128551020e004408d82f1010e026c03e927301ca36ac07d88990f52022c175805c804b01540118edd004a01741658080804b3b7402b8041004a001c0118055007600c42a8812500ba0204083811d079e16e402784131eba011c40b811b0e521c9444a90670ede19a41c1801d0d5202841b6804b0d06116c436862b1bb1013e01d80310aa2041c2dc805500ba3b74040825100460f3c012811d00ae01042018773009e419c3348383010600748b480a10206205c40c804b112a1f9c33e867f0a82427c0808771041e064439487250186031a027c05d04a2047408d80a30055009601d921d00460154020803b00621544201805700b2005c02d81670cd20094209881910361ecc031811b0abe0074068804706da1c8c085812d0706141c1af835d04260844181804f03aa08e2031c05d02920202012c03b00aa017402b80230082)) (q (ReplayFast.packedGroup 5 0x3c0188001000e024475d8005004600dc124824b00060a0c004802f00761294030800d064e2d9c11640098326003c0188001000e024475d824900060084002803b00c201446188009003a0d7c3194009806200dc3a0883f0e01001e003806b000a019402340078042003c82380050046000477340058002003c01080070012001400a800b002e01ac7f8805d02da354c0b680f31fe2355a00bc11302de047a002c00f0032001400b4019801e00247838031020a148c0138019225a1bbc00f40198012003c29185e31f3e00dc4488f07004e1d7c39080311d7607b4124800f0062002408280211e0e009c29185e31f3e00dc448875f0e42393474e817f00ee100c7354017801e002401b8f9f087600848998e31002e003c01080311ac240ba00bc00f00123c1c29185e30062041403a8ebb0496007c01686ef05da015a00ac00b002a003c0798d7a802b00046bb4011801e037a004c001001e002406f400b8cd2003c00f40098cd2007a000c037004200c4007802900020044005802b002a002471d80170092010c0b2803d00fa3c4c01984050096006c7c18248802f00dc0108031001e000400580050012116422a8033009e008c01584bb074210147bc804a802300ac0028e3b009a14b43c58459212e179c0088f691fc500460118f3b008a0eac1e5803f024d002e000802b002a00240078021006e002c0268010802b003c01b875700c63c32008c00b0086012401584031e26461403f8e3b00fa092412685870426129426e87870035002e84b845502aa014c0054001806e003c000803d08b2179c02a8005005200c401080110e8a00e402c80150112013c004800f006e00f4269805f1d3200840188029000a015422c85e700b220fc00a8025097600d400c801700da04643194059807a0094444850b1fc500460088000807b0124026803c800300043348001005a0084007803700b2010c026804100f90166000802d00f10006010803100b2003c00480371c7601ec3ab87450072000419e8163205e11642c382490bca490c0398f8a8003000403385351bda007c06b8ccf00863774023407b801e01ea03cc00f006e010422a40679af203a46bd4029805200843c8800f006e38ec018819502c60ec41df832f179e2ee45f4890f17f100a60cb8195001e00dc71d8031004200a419e806702c2134c30a40298b120ee42c083bf06ba1d140144009806200dc0078ebb04ea38ec0048e9f0491002600780371c7600c413a8ebb0012134c124406d80f201b40b5817101d6367a036c07900da05b465f80e9197901fe012800500aa00d401e4079822e01e40758d6c80fb001c26b80950229) (q (ReplayFast.packedGroup 2 0x43ae801100070014000875b0eba003c01b8009000601bc07580d71bd9000e01b800f0062000c11840098476027437c400780e2047a002c00f003e000e01180010eb6004a000c00500021d5c0204001800a00040078031004200dc00380911d76000c02d80170011000e8998f9f0876092400180508013) (ReplayFast.packedGroup 0 0xa00c4007800300021d743ad8009000e08ec03580688013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31270 : (runProg 6 (evenMask 217) (s31270,get4 s31270 0) p31270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h8 h16 h40 h62 h63 h80 h84 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z5141,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R (R Z7484 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z177 84),Z3843,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1133,Z5449,Z1133,Z1133⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,Z2750⟩,⟨⟨Z476,Z4370,Z476,Z476⟩,⟨(R u93 Z1287 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u108 Z595 108),Z4910,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1447 84),(R (R Z6042 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),Z7307,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),Z5183,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1653 u80 80),(R (R Z6345 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2557 113),Z7511,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3886,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1169,(R (R Z5504 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,(R Z2786 u126 126)⟩,⟨⟨Z505,Z4472,Z505,Z505⟩,⟨Z1329,(R (R Z5741 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u108 Z2174 108),Z7056,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z694 u16 16),Z4968,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),Z6114,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z7356,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1035 84),Z5242,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1735,Z6404,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z7577,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4115 u62 62) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1197,(R (R Z5570 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1969,Z6774,Z1969,Z1969⟩,Z2841⟩,⟨⟨Z539,(R (R Z4548 u62 62) u126 126),Z539,Z539⟩,⟨Z1364,(R (R Z5812 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u108 Z2219 108),Z7085,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R Z771 u80 80),Z5022,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z6192,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),Z6470,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2665 124),Z7688,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z365 8),Z4210,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1229,(R (R Z5615 u62 62) u126 126),Z1229,Z1229⟩,⟨(R (R u103 Z2026 103) u104 104),Z6829,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2871⟩,⟨⟨Z560,(R (R Z4666 u62 62) u126 126),Z560,Z560⟩,⟨Z1411,Z5976,Z1411,Z1411⟩,⟨(R u108 Z2283 108),Z7202,(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z901,Z5095,Z901,Z901⟩,⟨(R u93 Z1532 93),Z6280,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z5148,Z962,Z962⟩,⟨Z1606,(R (R Z6325 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z7488 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1142,Z5460,Z1142,Z1142⟩,⟨(R u40 Z1837 40),Z6568,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2757⟩,⟨⟨Z488,(R (R Z4413 u62 62) u126 126),Z488,Z488⟩,⟨Z1304,Z5698,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2956⟩,⟨⟨(R Z612 u80 80),(R (R Z4919 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z6056,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z7311,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1023 84),Z5209,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1657 u80 80),Z6352,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2576 49),Z7517,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z4071,Z283,Z283⟩,⟨Z1173,Z5527,Z1173,Z1173⟩,⟨(R u109 Z1906 109),Z6712,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z2802 63)⟩,⟨⟨Z509,(R (R Z4506 u62 62) u126 126),Z509,Z509⟩,⟨Z1350,Z5757,Z1350,Z1350⟩,⟨(R u108 Z2178 108),(R (R Z7071 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3016 63)⟩,⟨⟨Z715,Z4980,Z715,Z715⟩,⟨(R (R u29 Z1483 29) u61 61),Z6130,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2360 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1039 84),Z5253,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1750,Z6416,Z1750,Z1750⟩,⟨(R u113 Z2616 113),Z7638,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4151,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1201,(R (R Z5579 u62 62) u126 126),Z1201,Z1201⟩,⟨(R Z1973 u104 104),(R (R Z6781 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2847⟩,⟨⟨Z545,Z4568,Z545,Z545⟩,⟨Z1374,(R (R Z5845 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u108 Z2225 108),Z7092,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z776,Z5042,Z776,Z776⟩,⟨(R u93 Z1499 93),Z6220,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z7428 u16 16) u80 80),Z2435,Z2435⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R (R Z5305 u62 62) u126 126),Z1101,Z1101⟩,⟨(R u103 Z1796 103),Z6484,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7722,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4239,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1236,Z5633,Z1236,Z1236⟩,⟨(R u40 Z2042 40),Z6842,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2879⟩,⟨⟨Z565,(R (R Z4685 u62 62) u126 126),Z565,Z565⟩,⟨Z1416,Z5988,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7235,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨(R Z906 u20 20),Z5108,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5160,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1629 u16 16),(R (R Z6332 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2531 49),Z7495,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,Z5476,Z1146,Z1146⟩,⟨(R u108 Z1852 108),Z6588,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2772⟩,⟨⟨Z496,Z4422,Z496,Z496⟩,⟨Z1311,Z5710,Z1311,Z1311⟩,⟨(R Z2157 u44 44),Z6949,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4952,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1455 124),Z6068,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),Z7317,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1027 84),Z5215,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z7529,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,⟨Z1184,Z5538,Z1184,Z1184⟩,⟨Z1924,Z6755,Z1924,Z1924⟩,Z2817⟩,⟨⟨Z519,Z4518,Z519,Z519⟩,⟨Z1355,(R (R Z5777 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2189,(R (R Z7077 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z4989 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z6152,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R (R Z7407 u16 16) u80 80),Z2382,Z2382⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5264,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1757,Z6436,Z1757,Z1757⟩,⟨(R Z2649 u60 60),Z7642,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4175,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u8 Z1209 8),(R (R Z5596 u62 62) u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2015 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u40 Z2856 40)⟩,⟨⟨Z550,Z4595,Z550,Z550⟩,⟨Z1383,(R (R Z5864 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7191 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5052 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7432 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,Z5426,Z1111,Z1111⟩,⟨(R u103 Z1809 103),Z6500,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2693 49),Z7785,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1245 84),Z5643,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6872,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,Z2888⟩,⟨⟨Z579,(R (R Z4701 u62 62) u126 126),Z579,Z579⟩,⟨(R (R Z1439 u20 20) u60 60),Z6012,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u84 Z922 84),Z5118,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1565 29),(R (R Z6301 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5174,Z988,Z988⟩,⟨Z1637,(R (R Z6340 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u113 Z2553 113),Z7506,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1155,Z5494,Z1155,Z1155⟩,⟨(R u108 Z1859 108),Z6656,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2781 u126 126)⟩,⟨⟨Z501,(R (R Z4462 u62 62) u126 126),Z501,Z501⟩,⟨Z1322,Z5718,Z1322,Z1322⟩,⟨(R u108 Z2165 108),Z7030,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4959,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6092,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2330 45),Z7332,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),Z5224,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6380,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z7553,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4103,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1193,(R (R Z5549 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1943,Z6768,Z1943,Z1943⟩,(R u103 Z2829 103)⟩,⟨⟨Z525,Z4538,Z525,Z525⟩,⟨Z1359,Z5798,Z1359,Z1359⟩,⟨(R Z2211 u44 44),(R (R Z7081 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z746 u16 16),Z5008,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7411 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z6452,Z1762,Z1762⟩,⟨(R (R Z2653 u20 20) u60 60),Z7679,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4194,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1216,Z5603,Z1216,Z1216⟩,⟨(R u103 Z2022 103),(R (R Z6792 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u40 Z2860 40)⟩,⟨⟨Z556,(R (R Z4614 u62 62) u126 126),Z556,Z556⟩,⟨Z1407,Z5968,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7197 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5088,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z6256,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨Z1117,Z5438,Z1117,Z1117⟩,⟨Z1821,Z6524,Z1821,Z1821⟩,(R u113 Z2720 113)⟩,⟨⟨Z465,Z4354,Z465,Z465⟩,⟨(R u29 Z1260 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 (R u8 Z2050 8) 40),(R (R Z6932 u16 16) u80 80),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,(R Z2892 u104 104)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4714 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1443 124),Z6024,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u63 Z3274 63)⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6306 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z958 u20 20),Z5142,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R Z7485 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3847,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1134,(R (R Z5452 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u40 Z1830 40),Z6552,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2753⟩,⟨⟨Z478,Z4378,Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u108 Z600 108),Z4911,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6044 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2318 109),Z7308,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1020 84),(R (R Z5185 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1654,(R (R Z6346 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u113 Z2558 113),Z7512,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z4051,Z267,Z267⟩,⟨Z1170,Z5516,Z1170,Z1170⟩,⟨(R Z1894 u39 39),Z6692,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2787⟩,⟨⟨Z506,Z4476,Z506,Z506⟩,⟨Z1330,Z5743,Z1330,Z1330⟩,⟨(R u108 Z2175 108),(R (R Z7068 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z2999⟩,⟨⟨(R Z695 u16 16),Z4975,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z6120,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1036 84),(R (R Z5245 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1736,Z6408,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z7587,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4116 u62 62) u126 126),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1198,Z5573,Z1198,Z1198⟩,⟨Z1970,Z6777,Z1970,Z1970⟩,(R u40 Z2843 40)⟩,⟨⟨Z541,Z4555,Z541,Z541⟩,⟨Z1368,Z5838,Z1368,Z1368⟩,⟨(R u108 Z2220 108),Z7086,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z772 u80 80),Z5023,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z6196,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7422 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,Z5298,Z1091,Z1091⟩,⟨(R Z1787 u39 39),Z6472,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u84 Z2667 84),Z7691,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4215,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1231,Z5618,Z1231,Z1231⟩,⟨(R (R u103 Z2027 103) u104 104),Z6830,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2873⟩,⟨⟨Z561,(R (R Z4667 u62 62) u126 126),Z561,Z561⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7203,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z902,Z5097,Z902,Z902⟩,⟨(R u93 Z1534 93),Z6284,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z5150,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1624,(R (R Z6326 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u49 Z2527 49),Z7489,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,(R (R Z5462 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u108 Z1846 108),Z6578,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2763⟩,⟨⟨Z491,(R (R Z4414 u62 62) u126 126),Z491,Z491⟩,⟨Z1307,(R (R Z5700 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2133,(R (R Z6945 u16 16) u80 80),Z2133,Z2133⟩,Z2966⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4924,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1452 124),Z6057,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z7314,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1024 84),Z5211,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1658 u80 80),Z6354,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2577 49),Z7521,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z4074,Z290,Z290⟩,⟨Z1175,(R (R Z5530 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u63 Z2805 63)⟩,⟨⟨Z511,(R (R Z4507 u62 62) u126 126),Z511,Z511⟩,⟨Z1351,(R (R Z5759 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2180,(R (R Z7072 u16 16) u80 80),Z2180,Z2180⟩,(R u63 Z3017 63)⟩,⟨⟨(R Z718 u80 80),Z4981,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z6132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1040 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1751,Z6426,Z1751,Z1751⟩,⟨(R u113 Z2617 113),Z7639,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4154,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1203,(R (R Z5582 u62 62) u126 126),Z1203,Z1203⟩,⟨(R Z1974 u104 104),(R (R Z6782 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2851⟩,⟨⟨Z546,(R (R Z4582 u62 62) u126 126),Z546,Z546⟩,⟨Z1376,(R (R Z5848 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2235,Z7093,Z2235,Z2235⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z830,(R (R Z5045 u62 62) u126 126),Z830,Z830⟩,⟨Z1500,Z6224,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7429 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R (R Z5308 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u103 Z1797 103),Z6488,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u84 Z2673 84),Z7729,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z406,(R (R Z4246 u62 62) u126 126),Z406,Z406⟩,⟨(R u84 Z1238 84),(R (R Z5636 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6846,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,Z2881⟩,⟨⟨Z567,(R (R Z4686 u62 62) u126 126),Z567,Z567⟩,⟨Z1419,Z5992,Z1419,Z1419⟩,⟨(R u108 Z2290 108),Z7237,(R u108 Z2290 108),(R u108 Z2290 108)⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨(R Z907 u20 20),Z5111,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R (R Z5163 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1630 u16 16),(R (R Z6334 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2532 49),Z7501,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1147,(R (R Z5479 u62 62) u126 126),Z1147,Z1147⟩,⟨(R u108 Z1853 108),Z6592,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2773⟩,⟨⟨Z497,Z4426,Z497,Z497⟩,⟨Z1315,Z5711,Z1315,Z1315⟩,⟨(R Z2158 u44 44),Z6950,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4953,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1456 84),Z6080,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2326 109),Z7318,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1028 84),Z5218,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6366,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z7533,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4086,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1186,(R (R Z5540 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u40 Z1936 40),Z6758,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u103 Z2819 103)⟩,⟨⟨Z521,Z4526,Z521,Z521⟩,⟨Z1356,(R (R Z5781 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2205,(R (R Z7078 u16 16) u80 80),Z2205,Z2205⟩,(R u124 Z3029 124)⟩,⟨⟨Z722,Z4997,Z722,Z722⟩,⟨(R u93 Z1488 93),Z6156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1759,Z6440,Z1759,Z1759⟩,⟨(R (R Z2650 u20 20) u60 60),Z7651,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4182 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1210,Z5598,Z1210,Z1210⟩,⟨(R u103 Z2016 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u40 Z2857 40)⟩,⟨⟨Z551,Z4599,Z551,Z551⟩,⟨Z1386,Z5956,Z1386,Z1386⟩,⟨(R u108 Z2272 108),(R (R Z7192 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5062,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z6244,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z7433 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1113,Z5427,Z1113,Z1113⟩,⟨Z1815,Z6512,Z1815,Z1815⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u72 72),(R (R Z5645 u62 62) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z2047 40),(R (R Z6886 u16 16) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z586 u16 16),(R (R Z4702 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1440,Z6016,Z1440,Z1440⟩,⟨(R u45 Z2305 45),(R (R Z7295 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3264⟩,⟨⟨(R u84 Z923 84),Z5120,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6302 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1016 84),(R (R Z5176 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1641,(R (R Z6341 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u113 Z2554 113),Z7507,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3883,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1158,(R (R Z5497 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1860,Z6660,Z1860,Z1860⟩,(R Z2782 u126 126)⟩,⟨⟨Z502,(R (R Z4463 u62 62) u126 126),Z502,Z502⟩,⟨Z1323,(R (R Z5723 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u108 Z2166 108),Z7039,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u124 Z2986 124)⟩,⟨⟨Z671,Z4961,Z671,Z671⟩,⟨(R u29 Z1468 29),Z6096,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z7341,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1032 84),Z5230,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6384,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z7555,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4106,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1194,Z5554,Z1194,Z1194⟩,⟨Z1957,Z6769,Z1957,Z1957⟩,(R u103 Z2832 103)⟩,⟨⟨Z531,(R (R Z4545 u62 62) u126 126),Z531,Z531⟩,⟨Z1360,(R (R Z5800 u62 62) u126 126),Z1360,Z1360⟩,⟨(R Z2212 u44 44),Z7082,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R Z5010 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5278,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z6454,Z1763,Z1763⟩,⟨(R (R Z2654 u20 20) u60 60),Z7684,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z359 8),Z4198,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1217 8),(R (R Z5606 u62 62) u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2023 103),Z6809,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2867⟩,⟨⟨Z557,(R (R Z4615 u62 62) u126 126),Z557,Z557⟩,⟨Z1408,(R (R Z5970 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5089,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z6260,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3823,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1118,(R (R Z5441 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1822,Z6528,Z1822,Z1822⟩,Z2731⟩,⟨⟨Z471,(R (R Z4362 u62 62) u126 126),Z471,Z471⟩,⟨(R u29 Z1267 29),Z5667,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R (R Z6933 u16 16) u80 80),Z2083,Z2083⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4715 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u84 Z1444 84),Z6026,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3284⟩,⟨⟨Z929,Z5131,Z929,Z929⟩,⟨(R u93 Z1580 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z959 u20 20),Z5143,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3848,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1137,Z5457,Z1137,Z1137⟩,⟨(R u40 Z1831 40),Z6560,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z2755 u62 62)⟩,⟨⟨Z483,Z4398,Z483,Z483⟩,⟨(R u93 Z1293 93),Z5693,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2942⟩,⟨⟨(R u108 Z606 108),Z4912,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 Z1449 124),Z6048,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),Z7309,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1021 84),(R (R Z5188 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1655 u80 80),(R (R Z6348 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z7513,Z2574,Z2574⟩⟩,⟨⟨Z281,Z4062,Z281,Z281⟩,⟨Z1171,(R (R Z5519 u62 62) u126 126),Z1171,Z1171⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6696,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u63 Z2789 63)⟩,⟨⟨Z507,Z4487,Z507,Z507⟩,⟨Z1335,(R (R Z5745 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u108 Z2176 108),(R (R Z7069 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 Z3011 63)⟩,⟨⟨Z696,(R (R Z4977 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1475 29),Z6124,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1037 84),Z5247,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1737,Z6410,Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z7634,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4123,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1199,(R (R Z5575 u62 62) u126 126),Z1199,Z1199⟩,⟨(R Z1971 u104 104),Z6778,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2845⟩,⟨⟨Z543,Z4556,Z543,Z543⟩,⟨Z1369,(R (R Z5841 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z7089,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z5027 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z6200,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z5301 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1788 u39 39),Z6476,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7699,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4227,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u84 Z1232 84),Z5620,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6833,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2875⟩,⟨⟨Z562,(R (R Z4668 u62 62) u126 126),Z562,Z562⟩,⟨Z1413,Z5982,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7204,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u63 Z3216 63)⟩,⟨⟨(R Z904 u20 20),(R (R Z5100 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,Z6288,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),(R (R Z5155 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1627 u16 16),(R (R Z6328 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),Z7491,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1144,Z5464,Z1144,Z1144⟩,⟨Z1847,Z6580,Z1847,Z1847⟩,Z2764⟩,⟨⟨Z492,(R (R Z4415 u62 62) u126 126),Z492,Z492⟩,⟨Z1309,(R (R Z5703 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2136,Z6946,Z2136,Z2136⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4932,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1453 84),Z6060,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2323 109),Z7315,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1025 84),Z5212,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6356,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z7522,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z4075,Z291,Z291⟩,⟨Z1181,Z5536,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2810 u39 39)⟩,⟨⟨Z512,(R (R Z4508 u62 62) u126 126),Z512,Z512⟩,⟨Z1353,Z5770,Z1353,Z1353⟩,⟨Z2182,(R (R Z7073 u16 16) u80 80),Z2182,Z2182⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z719 u80 80),Z4985,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z6146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1041 84),Z5262,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1755,Z6428,Z1755,Z1755⟩,⟨Z2626,Z7640,Z2626,Z2626⟩⟩,⟨⟨Z343,Z4155,Z343,Z343⟩,⟨(R u8 Z1204 8),Z5593,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1975,(R (R Z6783 u16 16) u80 80),Z1975,Z1975⟩,(R u40 Z2852 40)⟩,⟨⟨Z547,(R (R Z4583 u62 62) u126 126),Z547,Z547⟩,⟨Z1380,(R (R Z5855 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2241,(R (R Z7188 u16 16) u80 80),Z2241,Z2241⟩,(R u124 Z3089 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5047,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z6228,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2467 108),(R (R Z7430 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z5420,Z1107,Z1107⟩,⟨(R u103 Z1798 103),Z6492,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7735,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4247 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1240 84),Z5638,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z2044 40),Z6850,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2884⟩,⟨⟨Z568,(R (R Z4687 u62 62) u126 126),Z568,Z568⟩,⟨Z1425,Z5996,Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z7259,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R u84 Z920 84),(R (R Z5113 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6298 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5172,Z979,Z979⟩,⟨(R Z1631 u16 16),(R (R Z6336 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2551 113),Z7502,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z5489,Z1148,Z1148⟩,⟨Z1854,Z6596,Z1854,Z1854⟩,Z2776⟩,⟨⟨Z498,Z4434,Z498,Z498⟩,⟨Z1316,Z5713,Z1316,Z1316⟩,⟨(R Z2159 u44 44),Z6953,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4955,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6084,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2328 109),Z7320,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z7535,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4087,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,Z5542,Z1190,Z1190⟩,⟨(R u40 Z1937 40),(R (R Z6764 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2820⟩,⟨⟨Z522,Z4530,Z522,Z522⟩,⟨Z1357,(R (R Z5784 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2209,(R (R Z7079 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3033 124)⟩,⟨⟨Z724,Z4998,Z724,Z724⟩,⟨(R u93 Z1489 93),Z6164,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7409 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),Z5268,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,Z6444,Z1760,Z1760⟩,⟨(R Z2651 u20 20),Z7659,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4183 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1211 8),Z5599,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 Z2019 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2858⟩,⟨⟨Z554,Z4607,Z554,Z554⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5068,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z6248,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,(R (R Z5429 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1818,Z6516,Z1818,Z1818⟩,(R u113 Z2713 113)⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1254,(R (R Z5648 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6918,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,(R Z2890 u104 104)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4703 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u84 Z1441 84),Z6018,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2308 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u84 Z924 84),Z5122,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1567 29),(R (R Z6304 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),Z5179,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1647,(R (R Z6342 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u113 Z2555 113),Z7508,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3884,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1161,Z5499,Z1161,Z1161⟩,⟨(R u108 Z1864 108),Z6668,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z2784 u126 126)⟩,⟨⟨Z503,(R (R Z4464 u62 62) u126 126),Z503,Z503⟩,⟨Z1327,Z5734,Z1327,Z1327⟩,⟨Z2171,(R (R Z7053 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z692 u16 16),Z4962,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),Z6108,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),Z7342,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1033 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1723,Z6388,Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z7567,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4107,Z300,Z300⟩,⟨Z1195,(R (R Z5557 u62 62) u126 126),Z1195,Z1195⟩,⟨Z1960,Z6770,Z1960,Z1960⟩,(R Z2835 u127 127)⟩,⟨⟨Z536,(R (R Z4546 u62 62) u126 126),Z536,Z536⟩,⟨Z1362,(R (R Z5805 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2215,Z7083,Z2215,Z2215⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z748 u16 16),Z5014,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z6180,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7419 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5280,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6456,Z1765,Z1765⟩,⟨(R u124 Z2659 124),Z7686,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4200,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u8 Z1221 8),Z5610,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6824,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2868⟩,⟨⟨Z558,(R (R Z4616 u62 62) u126 126),Z558,Z558⟩,⟨Z1409,(R (R Z5972 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z883,Z5090,Z883,Z883⟩,⟨(R u93 Z1529 93),Z6272,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3500⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3824,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1119,Z5443,Z1119,Z1119⟩,⟨(R u40 Z1824 40),Z6534,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2734⟩,⟨⟨Z472,(R (R Z4363 u62 62) u126 126),Z472,Z472⟩,⟨(R u93 Z1281 93),Z5668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z6934 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113)⟩,⟨⟨Z593,(R (R Z4716 u62 62) u126 126),Z593,Z593⟩,⟨Z1445,Z6028,Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3307 124)⟩,⟨⟨Z934,Z5133,Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),(R (R Z5146 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1604 u127 127),(R (R Z6316 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2525 49),(R (R Z7487 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3849,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1140,Z5459,Z1140,Z1140⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,(R Z2756 u62 62)⟩,⟨⟨Z486,Z4406,Z486,Z486⟩,⟨(R u93 Z1299 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946⟩,⟨⟨(R u108 Z611 108),Z4916,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u84 Z1450 84),Z6052,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),Z7310,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R u84 Z1022 84),Z5208,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1656 u80 80),Z6350,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2575,Z7516,Z2575,Z2575⟩⟩,⟨⟨Z282,Z4070,Z282,Z282⟩,⟨Z1172,Z5522,Z1172,Z1172⟩,⟨(R u109 Z1905 109),Z6704,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 Z2796 63)⟩,⟨⟨Z508,Z4492,Z508,Z508⟩,⟨Z1341,(R (R Z5748 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u108 Z2177 108),(R (R Z7070 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 Z3012 63)⟩,⟨⟨Z714,Z4979,Z714,Z714⟩,⟨(R u29 Z1477 29),Z6128,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1038 84),Z5249,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1749,Z6412,Z1749,Z1749⟩,⟨(R u113 Z2615 113),Z7637,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z4146,Z340,Z340⟩,⟨Z1200,Z5577,Z1200,Z1200⟩,⟨(R Z1972 u104 104),(R (R Z6779 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨Z544,Z4563,Z544,Z544⟩,⟨Z1370,Z5843,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z7091,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z774 u80 80),(R (R Z5040 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z6216,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7424 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,Z5303,Z1096,Z1096⟩,⟨Z1789,Z6480,Z1789,Z1789⟩,⟨(R u124 Z2671 124),Z7704,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4236,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u84 Z1234 84),(R (R Z5623 u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2029 103),Z6838,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2877⟩,⟨⟨Z563,Z4679,Z563,Z563⟩,⟨Z1414,Z5986,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2287 108) 124),Z7233,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,(R u63 Z3219 63)⟩,⟨⟨(R Z905 u20 20),Z5104,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),Z6292,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),Z5158,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1628,(R (R Z6330 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u49 Z2530 49),Z7492,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R (R Z5471 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1848,Z6584,Z1848,Z1848⟩,Z2770⟩,⟨⟨Z495,(R (R Z4416 u62 62) u126 126),Z495,Z495⟩,⟨Z1310,Z5708,Z1310,Z1310⟩,⟨Z2156,Z6947,Z2156,Z2156⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4935 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6064,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2324 109),Z7316,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1026 84),Z5213,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6360,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z7528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4078,Z292,Z292⟩,⟨Z1183,Z5537,Z1183,Z1183⟩,⟨(R u109 Z1917 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u103 Z2816 103)⟩,⟨⟨Z518,Z4514,Z518,Z518⟩,⟨Z1354,(R (R Z5772 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2187,(R (R Z7076 u16 16) u80 80),Z2187,Z2187⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z720 u80 80),Z4986,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z6148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u126 126),(R (R Z7406 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5263,Z1042,Z1042⟩,⟨Z1756,Z6432,Z1756,Z1756⟩,⟨Z2628,Z7641,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z344 103),Z4167,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1205,Z5594,Z1205,Z1205⟩,⟨(R Z1976 u104 104),(R (R Z6784 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2853⟩,⟨⟨Z548,(R (R Z4584 u62 62) u126 126),Z548,Z548⟩,⟨Z1382,(R (R Z5858 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u108 Z2270 108),(R (R Z7190 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5049 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2473 108),(R (R Z7431 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z5424,Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z6496,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),Z7757,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4248 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,(R (R Z5641 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6854,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R Z2887 u104 104)⟩,⟨⟨Z573,(R (R Z4688 u62 62) u126 126),Z573,Z573⟩,⟨(R (R Z1437 u20 20) u60 60),Z6008,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R u84 Z921 84),Z5117,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5173,Z980,Z980⟩,⟨(R Z1632 u16 16),(R (R Z6338 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2552 113),Z7503,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨Z1154,(R (R Z5492 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u108 Z1858 108),Z6600,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2779⟩,⟨⟨Z499,Z4442,Z499,Z499⟩,⟨Z1321,(R (R Z5715 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u108 Z2164 108),Z6971,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4957,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1458 124),Z6088,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2329,Z7323,Z2329,Z2329⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z5223,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6378,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z7537,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4099,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1191,Z5546,Z1191,Z1191⟩,⟨(R u40 Z1940 40),Z6766,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u103 Z2823 103)⟩,⟨⟨Z524,Z4535,Z524,Z524⟩,⟨Z1358,Z5797,Z1358,Z1358⟩,⟨(R Z2210 u44 44),(R (R Z7080 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z745 u16 16),(R (R Z5000 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z7410 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z5272,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z6448,Z1761,Z1761⟩,⟨(R (R Z2652 u20 20) u60 60),Z7677,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4184 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1215 8),Z5601,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2021 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u40 Z2859 40)⟩,⟨⟨Z555,Z4608,Z555,Z555⟩,⟨Z1406,Z5964,Z1406,Z1406⟩,⟨(R u108 Z2275 108),(R (R Z7196 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5071 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z6252,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1116,Z5433,Z1116,Z1116⟩,⟨(R u40 Z1819 40),Z6520,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2719 113)⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨(R u29 Z1255 29),Z5654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6920,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R Z2891 u104 104)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4704 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1442,Z6020,Z1442,Z1442⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7297 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u63 Z3273 63)⟩,⟨⟨Z926,(R (R Z5125 u62 62) u126 126),Z926,Z926⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6305 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1650,(R (R Z6344 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u113 Z2556 113),Z7510,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3885,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1167,(R (R Z5501 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z6676,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2785 u126 126)⟩,⟨⟨Z504,Z4470,Z504,Z504⟩,⟨Z1328,(R (R Z5736 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u108 Z2173 108),Z7054,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z693 u16 16),(R (R Z4964 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z7344,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1034 84),Z5240,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1727,Z6392,Z1727,Z1727⟩,⟨(R u113 Z2604 113),Z7576,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4114 u62 62) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1196,Z5568,Z1196,Z1196⟩,⟨Z1968,Z6773,Z1968,Z1968⟩,Z2840⟩,⟨⟨Z537,(R (R Z4547 u62 62) u126 126),Z537,Z537⟩,⟨Z1363,(R (R Z5809 u62 62) u126 126),Z1363,Z1363⟩,⟨(R u108 Z2217 108),Z7084,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z750,(R (R Z5019 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1494 93),Z6184,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,Z6460,Z1773,Z1773⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7687,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4202,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u84 Z1228 84),Z5613,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6828,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2870⟩,⟨⟨Z559,Z4659,Z559,Z559⟩,⟨Z1410,Z5974,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z7201 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,(R u124 Z3100 124)⟩,⟨⟨Z900,Z5091,Z900,Z900⟩,⟨(R u93 Z1531 93),Z6276,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3830,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1121,Z5447,Z1121,Z1121⟩,⟨(R u40 Z1825 40),Z6536,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2744⟩,⟨⟨Z475,(R (R Z4364 u62 62) u126 126),Z475,Z475⟩,⟨(R u93 Z1286 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z594,Z4907,Z594,Z594⟩,⟨(R u124 Z1446 124),Z6036,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2316 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3308 124)⟩,⟨⟨Z936,(R (R Z5136 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1582 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31270 ok31270)
